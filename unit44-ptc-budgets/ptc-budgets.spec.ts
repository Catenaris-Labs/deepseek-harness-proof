import { execFileSync } from 'node:child_process'
import { join } from "node:path"
import { Context } from '@deepseek-ai/cordis'
import { expect,it } from 'vitest'
import { mountRuntime } from '../setup.ts'

const unit = process.env.DSH_U44_DIR!
const cases = ['per-call','vm-script'].flatMap(engine => ['fits','overflow','deadline'].map(mode => ({engine,mode})))
cases.push({engine:'vm-script',mode:'tight-deadline'})
it.each(cases)('applies real $engine limits ($mode)',async ({engine,mode}) => {
  const timedOut = mode.endsWith('deadline')
  const {runtime} = await mountRuntime(new Context(),{executionMode:engine as 'per-call'|'vm-script',scriptPersistence:engine === 'vm-script',
    maxOutputBytes:mode === 'deadline' ? 256 : 64,timeoutMs:3000,maxTimeoutMs:3000})
  const stateOwner = {}
  const calls:string[] = []
  const bindings = [{global:'tools',functions:{mark:async (s:unknown) => {calls.push(String(s));return null}}}]
  const body = timedOut ? 'inspect("began"); await new Promise(() => {});'
    : mode === 'overflow' ? 'inspect("x".repeat(128));' : 'inspect("hello");'
  const prepare = (program:string,timeoutMs:number) => runtime.resolve({program,bindings,stateOwner,discardCompletion:true,timeoutMs})
  try {
    const result = await runtime.run(prepare('await tools.mark("before"); '+body+' await tools.mark("after");',timedOut ? 750 : 3000))
    if (timedOut) expect(result.error?.message).toContain('timed out')
    const fresh = await runtime.run(prepare('inspect("fresh");',3000))
    expect(fresh.error).toBeUndefined()
    const asText = (items:typeof fresh.output) => items.map(i => {
      if (i.type !== 'text') throw new Error('Expected text output'); return i.text
    }).join('')
    const trace = {text:asText(result.output),truncated:!!result.outputTruncated,calls,error:result.error?.kind ?? 'success',fresh:asText(fresh.output)}
    function judge(output:object,reason?:string) {
      const reply = execFileSync(join(unit,'lean/.lake/build/bin/unit44-judge'),{encoding:'utf8',input:JSON.stringify({id:1,input:mode,output})+'\n'})
      expect(JSON.parse(reply),JSON.stringify(output)).toMatchObject(reason ? {verdict:'reject',reason} : {verdict:'accept'})
    }
    judge(trace)
    judge({...trace,truncated:!trace.truncated},'truncation')
    judge({...trace,calls:[...calls,'again']},'execution')
    judge({...trace,fresh:''},'subsequent run')
  } finally { await runtime.release(stateOwner) }
},12000)

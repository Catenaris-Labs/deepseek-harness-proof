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
  const input = { mode, retained: engine === 'vm-script', settlesOnRevoke: false, timeoutMs: timedOut ? 750 : 3000 }
  const stateOwner = {}
  const calls:string[] = []
  const bindings = [{global:'tools',functions:{mark:async (s:unknown) => {calls.push(String(s));return null}}}]
  const body = timedOut ? 'inspect("began"); await new Promise(() => {});'
    : mode === 'overflow' ? 'inspect("x".repeat(128));' : 'inspect("hello");'
  const prepare = (program:string,timeoutMs:number) => runtime.resolve({program,bindings,stateOwner,discardCompletion:true,timeoutMs})
  try {
    const result = await runtime.run(prepare('await tools.mark("before"); '+body+' await tools.mark("after");',input.timeoutMs))
    if (timedOut) expect(result.error?.message).toContain('timed out')
    const fresh = await runtime.run(prepare('inspect("fresh");',3000))
    expect(fresh.error).toBeUndefined()
    const asText = (items:typeof fresh.output) => items.map(i => {
      if (i.type !== 'text') throw new Error('Expected text output'); return i.text
    }).join('')
    const trace = {text:asText(result.output),truncated:!!result.outputTruncated,calls,error:result.error?.kind ?? 'success',fresh:asText(fresh.output),
      terminalBytes:result.error ? Buffer.byteLength(JSON.stringify(result.error.message)) : 0}
    function judge(output:object,reason?:string) {
      const reply = execFileSync(join(unit,'../../../lean/properties/isolation/unit44-ptc-budgets/.lake/build/bin/unit44-judge'),['--configured'],{encoding:'utf8',input:JSON.stringify({id:1,input,output})+'\n'})
      expect(JSON.parse(reply),JSON.stringify(output)).toMatchObject(reason ? {verdict:'reject',reason} : {verdict:'accept'})
    }
    judge(trace)
    judge({...trace, terminalBytes:trace.terminalBytes + 1},'diagnostic charge')
    judge({...trace,truncated:!trace.truncated},'truncation')
    judge({...trace,calls:[...calls,'again']},'execution')
    judge({...trace,fresh:''},'subsequent run')
  } finally { await runtime.release(stateOwner) }
},12000)

it.each(['per-call','vm-script'] as const)('isolates a late callback from the next %s run',async mode => {
  const {runtime} = await mountRuntime(new Context(),{executionMode:mode,scriptPersistence:mode === 'vm-script',
    timeoutMs:4000,maxTimeoutMs:4000,maxOutputBytes:256})
  const ops = ['enterOld','expire','enterFresh','releaseOld','releaseFresh']
  const rows = JSON.parse(execFileSync(join(unit,'../../../lean/properties/isolation/unit44-ptc-budgets/.lake/build/bin/unit44-judge'),['--web-stages'],{
    encoding:'utf8', input:JSON.stringify({id:1,input:ops})+'\n',
  })).output
  const owner = {}
  function producer(name:string,timeoutMs:number) {
    const calls:string[] = []
    const entered = Promise.withResolvers<void>()
    const release = Promise.withResolvers<void>()
    const returned = Promise.withResolvers<void>()
    const program = `await tools.wait(null); inspect(${JSON.stringify(name)}); await tools.after(null);`
    const bindings = [{global:'tools',functions:{
      async wait() { calls.push(name+'-enter'); entered.resolve(); await release.promise; returned.resolve(); return null },
      async after() { calls.push(name+'-after'); return null },
    }}]
    return {calls,entered,release,returned,run:() => runtime.run(runtime.resolve({program,bindings,stateOwner:owner,timeoutMs,discardCompletion:true}))}
  }
  const old = producer('old',750), fresh = producer('fresh',4000)
  const checkpoint = () => {
    const row = rows.shift()
    expect([old.calls, fresh.calls]).toEqual(row.calls)
    return row.output as string[]
  }
  try {
    const first = old.run()
    await Promise.race([old.entered.promise,first.then(result => { throw Error(JSON.stringify(result)) })])
    checkpoint()
    const expired = await first
    expect(expired.error?.kind).toBe('timeout')
    const rendered = (output: typeof expired.output) => output.map(part => {
      if (part.type !== 'text') throw Error('unexpected non-text output')
      return part.text
    }).join('')
    expect(rendered(expired.output)).toEqual(checkpoint()[0])
    const second = fresh.run()
    await Promise.race([fresh.entered.promise,second.then(result => { throw Error(JSON.stringify(result)) })])
    checkpoint()
    old.release.resolve()
    await old.returned.promise
    checkpoint()
    fresh.release.resolve()
    const done = await second
    expect(done.error).toBeUndefined()
    expect([rendered(expired.output), rendered(done.output)]).toEqual(checkpoint())
    expect(rows).toHaveLength(0)
  } finally {
    old.release.resolve()
    fresh.release.resolve()
    await runtime.release(owner)
  }
},12000)

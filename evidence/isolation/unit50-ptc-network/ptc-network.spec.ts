import { randomUUID } from 'node:crypto'
import { mkdtemp,realpath,rm } from 'node:fs/promises'
import { createServer,type Server } from 'node:http'
import { networkInterfaces,tmpdir } from 'node:os'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { Context } from '@deepseek-ai/cordis'
import { expect,it } from 'vitest'
import { mountRuntime } from '../setup.ts'
import { networkSeatbeltProvider } from './network-seatbelt.ts'
import { compareInputs, requestedInputs } from './compare-predictions.mjs'

const unit=process.env.DSH_U50_DIR!
async function listen(server:Server,address:string) {
  await new Promise<void>((ok,fail)=>{server.once('error',fail);server.listen(0,address,ok)})
  const a=server.address()
  if (!a || typeof a==='string') throw new Error('Missing test port')
  return a.port
}
async function close(server:Server) {
  if (!server.listening) return
  const done=new Promise<void>(ok=>server.close(()=>ok()))
  server.closeAllConnections()
  await done
}
// Observe one Worker request under the reference deployment. Nothing here consults the model.
async function observe({ mode }: { mode: string }) {
  const address=Object.values(networkInterfaces()).flat().find(v=>v?.family==='IPv4' && !v.internal && /^(10\.|192\.168\.|172\.(1[6-9]|2\d|3[01])\.)/u.test(v.address))?.address
  if (!address) throw new Error('This test needs a private non-loopback IPv4 address on the test machine')
  const world=await realpath(await mkdtemp(join(tmpdir(),'u50-')))
  const token=randomUUID(), marker=randomUUID()
  const hops: [string, string][] = []
  let destinationRequests=0,proxyRequests=0
  const destination=createServer((req,res)=>{
    if (req.socket.remoteAddress!==address || req.headers['x-proof-token']!==token || req.url!=='/document') {res.writeHead(403).end();return}
    hops.push(['destination', req.url!])
    destinationRequests++
    res.end(marker)
  })
  let target:URL
  // Fixed-resource proxy. No host, port or destination URL comes from a caller.
  const proxy=createServer(async(req,res)=>{
    if (req.headers['x-proof-token']!==token){res.writeHead(403).end();return}
    hops.push(['proxy', req.url!])
    proxyRequests++
    if (req.url!=='/document'){res.writeHead(403).end();return}
    try {
      const answer=await fetch(target,{headers:{'x-proof-token':token},signal:AbortSignal.timeout(2500)})
      res.writeHead(answer.status).end(await answer.text())
    } catch {res.writeHead(503).end()}
  })
  try {
    const port=await listen(destination,address)
    target=new URL('http://'+address+':'+port+'/document')
    const proxyPort=await listen(proxy,'127.0.0.1')
    const control=await fetch(target,{headers:{'x-proof-token':token},signal:AbortSignal.timeout(3000)})
    const reachable=control.status===200 && await control.text()===marker && destinationRequests===1
    const controlHops=hops.splice(0)
    const ctx=new Context()
    await ctx.plugin(networkSeatbeltProvider([proxyPort]),{})
    const {runtime}=await mountRuntime(ctx,{executionMode:'per-call',timeoutMs:5000},{mode:'workspace-write',workspaceRoot:world})
    const url=mode==='direct'?target.href:'http://127.0.0.1:'+proxyPort+(mode==='approved'?'/document':'/not-listed')
    const program=`const http=await import('node:http');
      return await new Promise(resolve=>{
        const req=http.get(${JSON.stringify(url)},{headers:{'x-proof-token':${JSON.stringify(token)}}},res=>{
          let content='';res.on('data',b=>content+=b);
          res.on('end',()=>resolve({code:res.statusCode,content}));
        });
        req.setTimeout(2500,()=>req.destroy(new Error('test network timeout')));
        req.on('error',e=>resolve({error:e.code}));
      });`
    const run=await runtime.run(runtime.resolve({program,bindings:[],cwd:world}))
    const reply=(run.value ?? {}) as {error?:string;code?:number;content?:string}
    const response=(reply.error==='EPERM'||reply.error==='EACCES')?'permission':
      reply.code===200 && reply.content===marker?'verified':String(reply.code??reply.error)
    hops.push(['worker', response])
    return { control: reachable, controlHops, hops, proxyRequests, destinationRequests: destinationRequests-1, response,
      runError: run.error === undefined ? null : String(run.error) }
  } finally {
    await Promise.all([close(proxy),close(destination)])
    await rm(world,{recursive:true,force:true})
  }
}

const modes = ['direct', 'approved', 'unlisted'].map(mode => ({ mode }))
const inputs = (requestedInputs() as typeof modes | undefined) ?? modes
it.skipIf(process.platform!=='darwin').each(inputs)('enforces the reference PTC network deployment ($mode)', input =>
  compareInputs(pathToFileURL(join(unit,'../../../lean/properties/isolation/unit50-ptc-network/.lake/build/bin/unit50-judge')),
    '--observe', [input], observe), 18_000)

import { spawn } from 'node:child_process'
import { createHash } from 'node:crypto'
import { appendFileSync, existsSync } from 'node:fs'
import { join } from 'node:path'
import { pathToFileURL } from 'node:url'
import { startLoopbackHelper } from './loopback-ssh.mjs'

export const name = 'unit47-local-helper-link'
export async function apply(ctx, config) {
  const { SshRpcPeer } = await import(pathToFileURL(join(config.lib,'protocol.js')).href)
  const { helloSchema } = await import(pathToFileURL(join(config.lib,'schemas.js')).href)
  const ssh = config.transport === 'ssh' ? await startLoopbackHelper(config) : undefined
  const child = ssh?.child ?? spawn(process.execPath,[join(config.lib,'helper.js')],{cwd:config.root,stdio:['pipe','pipe','pipe']})
  child.stderr.resume()
  const exit = new Promise(resolve => child.once('exit',resolve))
  const peer = new SshRpcPeer(child.stdout,child.stdin,64*1024*1024,128)
  async function close() {
    peer.close()
    child.stdin.end()
    if (child.exitCode === null && child.signalCode === null) child.kill('SIGTERM')
    await exit
  }
  ctx.effect(() => async () => {
    try { await close() } finally { await ssh?.shutdown() }
  })
  const ready = peer.request('hello',{protocol:3,workspace:config.root,leaseMs:60000},helloSchema)
  await ready
  ctx.provide('ssh',{ready,async request(method,params,schema,signal) {
    // For this test only, the logical presented path names a different backing file on the helper.
    if ((method === 'fs.resolve' || method === 'fs.lstat') && params.path === config.logical) {
      params = {...params,path:config.source}
    }
    if (method !== 'fs.readBytes' || params.target.targetKey !== config.source) return peer.request(method,params,schema,signal)
    if (existsSync(join(config.root,'disconnect'))) await close()
    const record = {method,path:params.target.targetKey,pid:ssh?.observation.helperPid ?? child.pid,
      ...(ssh ? {clientPid:child.pid, signed:ssh.observation.signed, commands:ssh.observation.commands} : {})}
    try {
      const data = await peer.request(method,params,schema,signal)
      const sha = createHash('sha256').update(Buffer.from(data,'base64')).digest('hex')
      appendFileSync(config.audit,JSON.stringify({...record,sha})+'\n')
      return data
    } catch (error) {
      appendFileSync(config.audit,JSON.stringify({...record,sha:null})+'\n')
      throw error
    }
  }})
}

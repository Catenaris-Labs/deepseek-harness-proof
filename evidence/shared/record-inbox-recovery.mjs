// Record queue contents and durable user rows independently after each operation.
import assert from 'node:assert/strict'
import { fileURLToPath } from 'node:url'
import { SessionCommandController } from '../../upstream/packages/api/session-controller/src/commands.ts'
import { ReactLoopInbox, inboxProjectionDefinition } from '../../upstream/packages/core/agent-loop/src/inbox.ts'
import { openTurnClosers } from '../../upstream/packages/core/session/src/repair.ts'

export function journalInbox() {
  const events = []
  let state = inboxProjectionDefinition.init()
  const session = {
    inheritedEventCount: 0,
    get seq() { return events.length },
    snapshotEvents(offset) { return events.slice(offset) },
    append(type, data) {
      const event = { seq: events.length, time: 0, type, data }
      events.push(event)
      state = inboxProjectionDefinition.apply(state, event)
      return event
    },
  }
  session.append('turn/start', { turn: 1 })
  session.append('step/start', { turn: 1, step: 1 })
  return { events, session, inbox: new ReactLoopInbox(() => state, session, { emit() {} }) }
}

async function record(target, cut, restarts, retries) {
  const { events, session, inbox } = journalInbox()
  const requestId = 'rpc-' + target + '-' + cut + '-' + restarts + '-' + retries
  const agent = { id: 'session', session, steer: m => inbox.append('next-step', m),
    followup: m => inbox.append('next-turn', m) }
  const ctx = { agents: new Map([[agent.id, agent]]), attachments: { async admitPromptContent(content) { return content } },
    fileUploads: { bindPrompt() { return { commit() {}, [Symbol.dispose]() {} } } } }
  const newController = () => new SessionCommandController(ctx, { resolveAgent: async () => ({ agent }) }, '/fixture')
  let controller = newController()
  const request = { sessionId: agent.id, requestId, mode: target === 'next-step' ? 'steer' : 'queue',
    content: [{ type: 'text', text: requestId }] }
  const identity = m => ({ requestId: m.source.rpcId, messageId: m.id })
  const steps = ['submit', 'claim', 'recordUser'].slice(0, cut)
  for (let generation = 0; generation < restarts; generation++) {
    if (retries & (1 << generation)) steps.push('submit')
    steps.push('restart')
  }
  steps.push('submit')
  const snapshots = []
  const certificate = process.argv.includes('--certificate')
  let prompt
  for (const op of steps) {
    let receipt = null
    let appended = null
    if (op === 'submit') {
      const offset = events.length
      receipt = (await controller.prompt(request, { kind: 'user', rpcId: requestId })).accepted
      appended = events.length - offset
      if (!prompt) {
        const first = [...inbox.nextStep, ...inbox.nextTurn]
        assert.equal(first.length, 1)
        assert.equal(first[0].source.rpcId, requestId)
        prompt = first[0]
      }
    }
    if (op === 'claim') inbox.claim('next-turn', 1)
    if (op === 'recordUser') session.append('user/message', prompt)
    if (op === 'restart') {
      for (const e of openTurnClosers(events, { kind: 'interrupted' })) session.append(e.type, e.data)
      controller = newController()
    }
    snapshots.push({ receipt, appended,
      ...(certificate ? { stepQueue: inbox.nextStep.map(identity), turnQueue: inbox.nextTurn.map(identity) } : {}),
      queued: [...inbox.nextStep, ...inbox.nextTurn].map(identity),
      users: events.filter(e => e.type === 'user/message').map(e => identity(e.data)),
    })
  }
  return { name: requestId, input: { prompt: identity(prompt), atStep: target === 'next-step', steps }, output: { steps: snapshots } }
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  for (const target of ['next-step', 'next-turn']) {
    for (const cut of [1, 2, 3]) {
      for (const restarts of [1, 2, 3, 4]) {
        for (let retries = 0; retries < (1 << restarts); retries++) {
          const trace = await record(target, cut, restarts, retries)
          process.stdout.write(JSON.stringify(trace) + '\n')
        }
      }
    }
  }
}

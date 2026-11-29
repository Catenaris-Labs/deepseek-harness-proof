import { SessionCommandController } from '../../../upstream/packages/api/session-controller/src/commands.ts'
import { ReactLoopInbox, inboxProjectionDefinition as projection } from '../../../upstream/packages/core/agent-loop/src/inbox.ts'
import { compareInputs, words } from '../../shared/compare-predictions.mjs'

function claim({ steered, ordinary, turnBoundary }, afterClaim) {
  let state = projection.init()
  let seq = 0
  const session = { append(type, data) {
    const event = { type, data, seq: seq++ }
    state = projection.apply(state, event)
    return event
  } }
  const inbox = new ReactLoopInbox(() => state, session, { emit() {} })
  for (const id of steered) inbox.append('next-step', { id })
  for (const id of ordinary) inbox.append('next-turn', { id })
  const ids = messages => messages.map(m => m.id)
  const batches = turnBoundary.map((turn, n) => {
    const batch = ids(inbox.claim(turn ? 'next-turn' : 'next-step', n + 1))
    afterClaim?.({ batch, steered: ids(inbox.nextStep), ordinary: ids(inbox.nextTurn) })
    return batch
  })
  return [batches, [ids(inbox.nextStep), ids(inbox.nextTurn)]]
}

const inputs = []
for (let s = 0; s <= 3; s++) {
  for (let q = 0; q <= 3; q++) {
    for (const turnBoundary of words([false, true], 4)) {
      inputs.push({ steered: Array.from({ length: s }, (_, i) => 'S' + i),
        ordinary: Array.from({ length: q }, (_, i) => 'Q' + i), turnBoundary })
    }
  }
}
if (process.argv.includes('--record')) {
  for (const input of inputs) {
    const steps = []
    claim(input, snapshot => steps.push(snapshot))
    const { steered, ordinary, turnBoundary } = input
    process.stdout.write(JSON.stringify({
      input: { steered, ordinary, steps: turnBoundary }, output: { steps },
    }) + '\n')
  }
} else {
  await compareClaims()
}

async function compareClaims() {
  await compareInputs(new URL('../../../lean/properties/turns/unit14-queue-claim/.lake/build/bin/unit14-judge', import.meta.url), '--claims', inputs, claim)
  await compareInputs(new URL('../../../lean/properties/turns/unit14-queue-claim/.lake/build/bin/unit14-judge', import.meta.url), '--changes',
    words(['edit', 'remove', 'steer', 'turn', 'step'], 4), changes)
}

// Run the command controller and the consumer against the same production inbox.
// The surrounding session supplies storage and claim notifications only.
async function changes(ops) {
  let state = projection.init()
  const log = []
  const session = {
    header: { origin: "user" },
    snapshotEvents: () => log.slice(),
    append(type, data) {
      const event = { type, data, seq: log.length }
      log.push(event)
      state = projection.apply(state, event)
      return event
    },
  }
  const row = message => [message.id, message.content[0].text]
  const claimed = []
  const inbox = new ReactLoopInbox(() => state, session, { emit(name, payload) {
    if (name === 'agent/inbox/claimed') claimed.push(row(payload.message))
  } })
  const agent = { id: 'queue', status: 'running', inbox, session,
    steerQueued(id) { return inbox.steerQueued(id, false) },
    steer(message) { inbox.append('next-step', message) } }
  const controller = new SessionCommandController({ agents: new Map([[agent.id, agent]]) }, {}, '/fixture')
  for (const id of ['target', 'next-one', 'next-two']) {
    inbox.append('next-turn', { id, role: 'user', source: { kind: 'user' },
      content: [{ type: 'text', text: id === 'target' ? 'original' : id }] })
  }
  const snapshots = []
  let turn = 0
  for (const op of ops) {
    let receipt = 'claim'
    if (op === 'turn' || op === 'step') {
      if (op === 'turn') turn++
      inbox.claim(op === 'turn' ? 'next-turn' : 'next-step', turn)
    } else {
      const action = op === 'edit' ? {kind: op, content: [{type: 'text', text: 'edited'}]} : {kind: op}
      try {
        const response = await controller.updateQueue({sessionId: agent.id, itemId: 'target', action})
        receipt = response.accepted ? 'accepted' : 'not accepted'
      } catch (error) {
        if (!['session/queue-item-not-found', 'session/steer-unavailable'].includes(error.code)) throw error
        receipt = error.code
      }
    }
    snapshots.push({receipt, turn: inbox.nextTurn.map(row), step: inbox.nextStep.map(row), claimed: [...claimed]})
  }
  return snapshots
}

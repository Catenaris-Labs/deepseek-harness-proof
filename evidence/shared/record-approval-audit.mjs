// Read only durable decisions appended by the selected production repair routine.
import { openTurnClosers } from '../../upstream/packages/core/session/src/repair.ts'
for (const order of ['aabb','abab','abba','baab','baba','bbaa'])
  for (let cut = 0; cut <= 4; cut++)
    for (const a of ['allowed-once','rejected','cancelled'])
      for (const b of ['allowed-once','rejected','cancelled'])
        for (const twice of [false,true]) {
          const events = [{seq:0,time:0,type:'turn/start',data:{turn:1}}]
          const seen = new Set()
          for (const id of order.slice(0,cut)) {
            const decision = seen.has(id)
            events.push({seq:events.length,time:0,type:decision ? 'approval/decided' : 'approval/asked',
              data:decision ? {id,outcome:id === 'a' ? a : b} : {id}})
            seen.add(id)
          }
          const decisions = () => events.filter(e => e.type === 'approval/decided').map(e => [e.data.id,e.data.outcome])
          const frames = [decisions()]
          for (let i=0; i < (twice ? 2 : 1); i++) {
            events.push(...openTurnClosers(events,{kind:'interrupted'}))
            frames.push(decisions())
          }
          console.log(JSON.stringify({input:[order,cut,a,b,twice],output:frames}))
        }

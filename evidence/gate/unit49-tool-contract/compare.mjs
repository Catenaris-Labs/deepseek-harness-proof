import { execFileSync } from 'node:child_process'
import { deepStrictEqual,notDeepStrictEqual } from 'node:assert'
import { fileURLToPath } from 'node:url'
import { join } from 'node:path'

const root = fileURLToPath(new URL('../../../',import.meta.url))
function run(command,args,cwd,inputs,env = process.env) {
  const input=inputs.map((input,id)=>JSON.stringify({id,input})).join('\n')+'\n'
  const out=execFileSync(command,args,{cwd,input,env,encoding:'utf8'})
  return out.trimEnd().split('\n').map(s=>{
    const row=JSON.parse(s)
    if (row.error || !Object.hasOwn(row,'output')) throw new Error(s)
    return row
  })
}
function compare(folder,exe,selected,alternative,inputs) {
  const cwd=join(root,folder)
  const real = run(process.execPath, ['--import', join(root, 'upstream/node_modules/tsx/dist/loader.mjs'), 'probe.ts'],
    cwd, inputs, { ...process.env, TSX_TSCONFIG_PATH: join(root, 'upstream/tsconfig.json') })
  // Each compared unit keeps its probe under evidence/ and its Lean package under lean/properties/.
  const binary=join(root,folder.replace(/^evidence\//,'lean/properties/'),'.lake/build/bin',exe)
  deepStrictEqual(real,run(binary,[selected],cwd,inputs))
  notDeepStrictEqual(real,run(binary,[alternative],cwd,inputs))
  console.log(folder,inputs.length,'real traces matched',selected,'and distinguished',alternative)
}
const baseline={tool:'ghost',pre:'ask',approval:'allowed-once',hasAgent:true,guards:[],abort:'none',wrapper:'next'}
compare('evidence/gate/unit1-gate','unit1-semantics','late','strict',[baseline,{...baseline,pre:'allow'},{...baseline,approval:'rejected'},{...baseline,tool:'echo'}])
const global={op:'reg',scope:'G',name:'y'}, preset={op:'reg',scope:'A',name:'x'}
const filter={op:'restrict',scope:'A',allow:'y',deny:null}
const cases=[[global,preset],[global,preset,filter],[global,preset,filter,{op:'reg',scope:'B',name:'x'}]].map(steps=>({steps}))
compare('evidence/gate/unit2-visibility','unit2-semantics','chain','flat',cases)
compare('evidence/gate/unit2-visibility','unit2-semantics','chain','own-exempt',cases)

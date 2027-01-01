// Recreate six resolution certificates in memory and compare all five
// Lean modules. No temporary files, npm packages or compiled Lean modules.
// Run: lake env node scripts/reproduce-criterion.mjs [path-to-cadical]
// For identical proof traces use CaDiCaL 3.0.1 from the pinned toolchain.
// Lean independently checks every packed instruction with Transfer14Check.
import { spawnSync } from 'node:child_process'
import { readFileSync } from 'node:fs'

const solver = process.argv[2] ?? 'cadical'
const range = (n, a=0) => Array.from({length:n}, (_,i) => a+i)
const mod = (x, d) => (x%d+d)%d

function compare(name, source) {
  const path = new URL('../IMark/Research/'+name+'Book.lean', import.meta.url)
  const saved = readFileSync(path, 'utf8').replaceAll('\r\n', '\n')
  if (saved !== source) {
    const expected = saved.split('\n')
    const i = source.split('\n').findIndex((s,j) => expected[j] !== s)
    throw Error(name+'Book differs at line '+(i<0?expected.length:i+1))
  }
  console.log(name+'Book.lean matches')
}

// Fixed centres for the three descent tests and the two paired samples.
// A row r carries the quotient by d=2^i 3^j. At the outermost rows we
// retain only one-way constraints for moves whose targets are available.
function fixed(kind) {
  const skip=kind==='skip', bridge=kind==='bridge'
  const levels=skip?6:4, stride=skip?128:512
  const scale=skip?7776:bridge?216:432
  const clauses=[],key=[0]
  const p=(r,t)=>1+r*stride+t
  function add(r,t,k,...c) {
    if (t<0 || t>=stride || c.some(x=>!x)) throw Error('invalid column')
    clauses.push(c)
    key.push(1+8*(r*stride+t)+k)
  }
  const id=new Map()
  for (let i=0;i<levels;i++) for (let j=0;j<levels;j++) {
    const d=2**i*3**j, r=i*levels+j
    const centre=skip?60:scale/d
    const w=skip?45:bridge?Math.floor(64/d)+10:Math.floor(76/d)+40
    id.set(d,t=>p(r,centre+t))
    for (let t=Math.max(-w,3-scale/d);t<=w && centre+t<stride;t++) {
      const c=centre+t, x=p(r,c), opts=[p(r,c-2),p(r,c-3)]
      add(r,c,1,-x,-opts[0])
      add(r,c,2,-x,-opts[1])
      for (const [b,k,step] of [[2,i,levels],[3,j,1]]) {
        if (k+1===levels || t%b) continue
        const y=p(r+step,(skip?60:centre/b)+t/b)
        opts.push(y)
        add(r,c,b+1,-x,-y)
      }
      if (i+1<levels && j+1<levels) add(r,c,0,x,...opts)
    }
  }
  const z=(d,t)=>id.get(d)(t)
  const root=(k,...c)=>add(levels**2,0,k,...c)
  if (bridge || skip) {
    root(0,z(1,-2))
    root(1,z(1,2))
    if (skip) {
      root(2,z(1,12),z(1,22))
      root(3,z(9,12),z(9,22))
      root(4,z(27,12),z(27,22),z(9,-18),z(9,2),z(9,18))
      root(5,-z(3,12))
    } else {
      root(2,z(3,12),z(3,22))
      root(3,z(1,-18),z(1,12),z(1,22))
      root(4,-z(9,-2),-z(9,2),-z(3,-2),-z(3,2),-z(3,-18),-z(3,12))
    }
  } else {
    const extra=kind==='extra'
    const offsets=extra?[12,22]:[18,23]
    const pts=extra?[[3,-30],[9,-30],[2,0],[6,0],[18,-30]]:[[2,-30],[2,0],[18,-30],[4,-30]]
    root(0,z(18,0))
    pts.forEach(([d,v],i)=>root(i+1,...offsets.map(t=>z(d,v+t))))
  }
  return { key, clauses, vars:Math.max(...clauses.flat().map(Math.abs)) }
}

// Nine quotient rows for the empty-block implication. The six exceptional
// residues can exempt a five-heap block from the no-singleton condition.
function oddBlock() {
  const key=[0],clauses=[]
  const p=(r,i)=>1+128*r+i, g=(r,d,i)=>p(r+9*(d-1),i)
  const clk=(r,d,e)=>p(27+r,(d===2?0:d===3?2:5)+e)
  const allowed=[26,0,1,2,4,6]
  function add(k,i,j,...c) { key.push(1+32768*k+128*i+j);clauses.push(c) }
  for (let r=0;r<9;r++) {
    const parents=[]
    if(r>=3) parents.push([2,r-3])
    if(r%3) parents.push([3,r-1])
    for (let i=21;i<=99;i++) {
      add(r,i,0,p(r,i),p(r,i-2),p(r,i-3),g(r,2,i),g(r,3,i))
      add(r,i,1,-p(r,i),-p(r,i-2))
      add(r,i,2,-p(r,i),-p(r,i-3))
      for (const d of [2,3]) {
        const e=i%d,x=g(r,d,i),a=clk(r,d,e),j=4*d-5
        add(r,i,j,-p(r,i),-x)
        add(r,i,j+1,-x,a)
        const pa=parents.find(([k])=>k===d)
        if(pa) {
          const y=p(pa[1],(i+5*e+60*(d-1))/d)
          add(r,i,j+2,-x,y)
          add(r,i,j+3,x,-a,-y)
        }
      }
    }
    for (const d of [2,3,27]) {
      const opts=range(d).map(e=>clk(r,d,e))
      const k=9+3*r+(d===2?0:d===3?1:2)
      if (d!==27) add(k,0,0,...opts)
      for(let i=0;i<d;i++) for(let j=0;j<i;j++) add(k,i,j+1,-opts[i],-opts[j])
    }
    for(let i=0;i<27;i++) add(36+r,i,0,-clk(r,27,i),clk(r,3,i%3))
    for(const [d,par] of parents) for(let i=0;i<27;i++) for(let e=0;e<d;e++) {
      add(36+r,i,(d===2?1:3)+e,-clk(par,27,i),-clk(r,d,e),clk(r,27,(i*d+e)%27))
    }
    for (let i=24;i<=95;i+=5) {
      const mask=allowed.map(h=>clk(r,27,mod(h-(i-59)/5,27)))
      for(let j=0;j<5;j++) add(45+r,i,j,...mask,-p(r,i+j),...range(5).filter(k=>k!==j).map(k=>p(r,i+k)))
    }
  }
  for(let i=0;i<5;i++) add(54,i,0,-p(8,59+i))
  for(const i of allowed) add(54,6+i,0,-clk(8,27,i))
  return {key,clauses,vars:4608}
}

// Sixteen quotient rows for the odd-shell implication. Odd assignments
// with more than two zeros in a five-heap block need no parity clause.
function oddShell() {
  const key=[0],clauses=[]
  function add(k,i,j,...c){
   let ref=1+65536*k+1024*i+j
   if(i<0||i>=64||j<0||j>=1024||ref>=0xe00000||c.some(x=>!x||Math.abs(x)>=32768))throw Error([k,i,j,c])
   key.push(ref);clauses.push(c)
  }
  const atom=(a,r,t)=>1+a*2048+r*128+t
  const p=(r,t)=>atom(0,r,t),y=(r,t)=>atom(1,r,t),w=(r,t)=>atom(2,r,t)
  const clock=(r,d,e)=>atom(3,r,d===2?e:2+e)
  const odd=(r,b)=>atom(4,r,b)
  function parity(k,i,guard,row) {
   for(let mask=0;mask<2**row.length;mask++){
     let c=row.map((x,j)=>mask>>j&1?-x:x)
     let size=c.filter(i=>i<0).length
     if(size%2===0)continue
     if(row.length===6&&size-((mask>>5)&1)>2)continue
     add(k,i,mask,...guard,...c)
   }
  }
  for(let r=0;r<16;r++){
   for(let i=0;i<124;i++){
    let v=p(r,i+4),opts=[p(r,i),p(r,i+3),y(r,i),w(r,i)]
    add(2*r+(i>>6),i%64,0,v,...opts)
    opts.forEach((x,k)=>add(2*r+(i>>6),i%64,1+k,-v,-x))
    for(let [d,j,V,has,R] of [[2,5,y,r>=4,r-4],[3,8,w,r%4>0,r-1]]){
     const b=V(r,i),e=i%d,c=clock(r,d,e),a=p(R,64-60/d+(i+5*e)/d)
     add(2*r+(i>>6),i%64,j,-b,c)
     if(has){add(2*r+(i>>6),i%64,j+1,-b,a);add(2*r+(i>>6),i%64,j+2,b,-c,-a)}
    }
   }
   for(let d of [2,3]){
    let E=Array.from({length:d},(_,i)=>clock(r,d,i))
    add(32,r,d,...E)
    for(let i=0;i<d;i++)for(let j=0;j<i;j++)add(32,r,4+d*9+3*i+j,-E[i],-E[j])
   }
   for(let s=0;s<6;s++){
    if(r>=4)add(32,r,50+s,-clock(r,2,s%2),-clock(r-4,3,Math.floor(s/2)),clock(r,3,s%3))
    if(r%4>0)add(32,r,60+s,-clock(r,3,s%3),-clock(r-1,2,Math.floor(s/3)),clock(r,2,s%2))
   }
   for(let b=0;b<25;b++){
    parity(34+r,b,[],[...range(5).map(t=>p(r,3+5*b+t)),odd(r,b)])
    if(r%4!==3)for(let e=0;e<3;e++){
     let a=3*b-24-e
     if(a<0||a>22)continue
     parity(50+r,b*3+e,[-clock(r+1,3,e)],[odd(r,b),odd(r+1,a),odd(r+1,a+1),odd(r+1,a+2)])
    }
   }
  }
  add(33,0,1,p(15,64))
  add(33,0,2,-p(15,59))
  return {key,clauses,vars:20000}
}

// Convert CaDiCaL's LRAT trace into binary resolutions. For a proposed
// clause c, propagate under its negation until a conflict arises. Walk
// backwards from that conflict and retain only the required pivots.
function prove({key,clauses,vars},seed=0) {
  const cnt=clauses.length
  const input='p cnf '+vars+' '+cnt+'\n'+clauses.map(c=>c.join(' ')+' 0\n').join('')
  const args=['-q','-','-','--lrat','--plain','--no-binary','--unsat','--seed='+seed]
  const run=spawnSync(solver,args,{input,encoding:'utf8',maxBuffer:256*1024**2,windowsHide:true})
  if(run.status!==20) throw Error('CaDiCaL failed ('+run.status+'): '+(run.error||run.stderr))
  const a=[null,...clauses.map(c=>[c,[]])]
  let last
  for (const line of run.stdout.split(/\r?\n/)) {
    if (!/^\d+ -?\d/.test(line)) continue
    const b=line.trim().split(/\s+/).map(Number),j=b.indexOf(0)
    const h=b.slice(j+1,-1)
    last=b[0]
    if (j<1 || b.at(-1)!==0 || h.some(x=>x<=0 || x>=last)) throw Error('Bad LRAT step')
    a[last]=[b.slice(1,j),h]
  }
  if(!last || a[last][0].length) throw Error('No final conflict')
  const dict=new Map(),rows=[],rowFor=[]
  function intern(lits,ref,sources){
   let m=lits.sort((x,y)=>x-y),k=m.join(',')
   let old=dict.get(k)
   if(old!==undefined)return old
   let n=rows.length
   dict.set(k,n);rows.push({lits:m,ref,sources});return n
  }
  for(let i=1;i<=cnt;i++)rowFor[i]=intern(a[i][0],i,[])
  for(let i=cnt+1;i<a.length;i++){
   if(!a[i])continue
   let [c,h]=a[i],seen=new Set(c),steps=[],root
   for(let b of h){
     let old=rowFor[b],row=rows[old],l=0
     for(let t of row.lits)if(!seen.has(t)){
      if(l!==0){let good=row.lits.some(x=>seen.has(-x));if(good){l=NaN;break}
       throw Error('nonunit '+b+' in '+i+' '+row.lits+' vs '+[...seen])}
      l=t
     }
     if(Number.isNaN(l))continue
     if(l===0){root=old;break}
     if(seen.has(-l))continue
     seen.add(-l);steps.push([old,l])
   }
   if(root===undefined)throw Error('noclash '+i+' '+c+' '+h)
   let out=new Set(rows[root].lits)
   for(let k=steps.length-1;k>=0;k--){
    let [r,l]=steps[k]
    if(out.has(-l)){
     out.delete(-l);for(let t of rows[r].lits)if(t!==l)out.add(t)
     root=intern([...out],0,[root,r,l])
    }
   }
   if([...out].some(x=>!c.includes(x)))throw Error('non-subset at '+i)
   rowFor[i]=root
  }
  let goal=rowFor[last],refs=new Int32Array(rows.length)
  refs[goal]=2
  for(let i=rows.length-1;i>=0;i--){
   let {ref,sources,lits:c}=rows[i]
   if(!refs[i])continue
   if(ref)continue
   let [a,b]=sources;refs[a]++;refs[b]++
  }

  // Pack shared subproofs as separately checked backward references.
  let books=[],where=[]
  function word(x){return (x<0?1:0)+2*Math.abs(x)}
  function pack(data,n){
   return '0x'+(data.toReversed().map(x=>{
    let s=x.toString(16).padStart(n,'0')
    if(s.length!==n)throw Error('Overflow')
    return s
   }).join('')||'0')
  }
  function emit(k,s){
   const {ref,sources}=rows[k]
   if(ref){s.push(key[ref]);return}
   if(where[k]!==undefined){s.push(0xe00000+where[k]);return}
   let [x,y,l]=sources
   emit(x,s);emit(y,s);s.push(0xf00000+word(l))
  }
  let costs=[]
  for(let i=0;i<=goal;i++){
   let {ref,sources:s}=rows[i]
   let cost=ref?1:costs[s[0]]+costs[s[1]]+1
   if(refs[i]&&cost>92)refs[i]=2
   if(refs[i]&&rows[i].lits.length>240)refs[i]=1
   costs[i]=refs[i]>1?1:cost
  }
  for(let i=0;i<=goal;i++){
   if(refs[i]<=1||rows[i].ref)continue
   let code=[]
   emit(i,code)
   const clause=rows[i].lits.map(word)
   if(books.length>=1048576 || code.length>4096 || clause.length>256)throw Error('Size: '+code.length+', '+clause.length)
   where[i]=books.length
   books.push([pack(clause,4),pack(code,6)])
  }
  if(where[goal]!==books.length-1 || rows[goal].lits.length) throw Error('Missing final clause')
  console.log('  '+cnt+' input clauses, '+books.length+' packed rows')
  return books
}

// Match the checked Lean source, including chunk sizes and tree order.
function render(name,head,books,work=1000) {
  const ns=name==='OddShell14'?'Rank.Phase14.OddShell':name+'.Local'
  const stop=books.length
  const lines=[
   'import IMark.Research.'+name+'Clause','','/-!',
   '# Resolution certificate for the '+head,'',
   'A leaf stores two hexadecimal numbers. The first lists signed literal',
   'indices in four-digit units. The second lists instructions in six-digit',
   'units. The low-order unit comes first. Values below E00000 refer to input',
   'clauses, E00000 through EFFFFF refer to prior rows, and F00000 through FFFFFF',
   'resolve the two top clauses at the specified literal.','',
   'The book contains '+books.length+' rows. Every one is checked by kernel reduction.',
   'See Transfer14Check for the soundness theorem and '+name+'Clause for',
   'the mathematical premises.', '-/','',
   'namespace IMark.Long.'+ns+'','', name==='OddShell14'?'open Transfer.Check':'open Rank.Transfer.Check',''
  ]
  let k=0
  function tree(b,n=0){
   if(b.length===1)return '(.leaf ⟨'+b[0].join(', ')+'⟩)'
   let a=tree(b.filter((_,i)=>!(i%2)),n+1)
   let c=tree(b.filter((_,i)=>i%2),n+1)
   let r='(.node '+a+'\n  '+c+')'
   if(n===8&&r.length>1000){let x='page'+(k++);lines.push('private def '+x+' : Book :=\n  '+r+'\n');return x}
   return r
  }
  let book=tree(books)
  lines.push('private def book : Book :=\n  '+book+'\n')
  let chunks=[],p=0
  while(p<stop){
   let q=p,s=0
   while(q<stop&&s<work){s+=(books[q][1].length-2)/6;q++}
   let nm='part'+chunks.length
   lines.push('set_option maxHeartbeats 5000000 in\nprivate theorem '+nm+' : verify wide input book '+p+' '+(q-p)+' = true := by decide +kernel')
   chunks.push({p,q,nm});p=q
  }
  function glue(c){
   if(c.length===1)return c[0].nm
   let n=Math.floor(c.length/2)
   let a=glue(c.slice(0,n)),b=glue(c.slice(n))
   return '(join (p := '+c[0].p+') (q := '+(c[n].p-c[0].p)+') (r := '+(c.at(-1).q-c[n].p)+') '+a+'\n    '+b+')'
  }
  lines.push('','private theorem checked : verify wide input book 0 '+stop+' = true :=\n  '+glue(chunks))
  if(stop===books.length){
   lines.push('', 'theorem impossible {f : Env} (h : ∀ i, Holds f (input i)) : False :=',
     '  contradiction_of_book (n := '+(stop-1)+') h checked (by decide +kernel)')
  }
  lines.push('','end IMark.Long.'+ns+'','')
  compare(name,lines.join('\n'))
}

function samples() {
  const lines=[
    'import IMark.Research.TernarySamples23Clause','','/-!',
    '# Two resolution certificates for the paired observations','',
    'Both books use the wide format of Transfer14Check and have twenty',
    'rows. The statements below quantify over all input valuations.',
    '-/','',
    'namespace IMark.Long.TernarySamples23.Local','', 'open Rank.Transfer.Check',''
  ]
  function tree(b) {
    if(b.length===1) return '(.leaf ⟨'+b[0].join(', ')+'⟩)'
    const a=tree(b.filter((_,i)=>!(i%2)))
    const c=tree(b.filter((_,i)=>i%2))
    return '(.node '+a+'\n  '+c+')'
  }
  for(const [nm,val] of [['extra','true'],['pair','false']]) {
    const b=prove(fixed(nm))
    lines.push('private def '+nm+'Book : Book :=\n  '+tree(b)+'\n')
    lines.push('set_option maxHeartbeats 5000000 in')
    lines.push('private theorem '+nm+'Checked : verify wide (input '+val+') '+nm+'Book 0 '+b.length+' = true := by')
    lines.push('  decide +kernel','')
  }
  lines.push('theorem impossible {s : Bool} {f : Env} (h : ∀ i, Holds f (input s i)) : False := by')
  lines.push('  cases s')
  lines.push('  · exact contradiction_of_book (n := 19) h pairChecked (by decide +kernel)')
  lines.push('  exact contradiction_of_book (n := 19) h extraChecked (by decide +kernel)')
  lines.push('','end IMark.Long.TernarySamples23.Local','')
  compare('TernarySamples23',lines.join('\n'))
}

render('ThreeBridge23','descent by a factor of three',prove(fixed('bridge')))
samples()
render('Skip23','recovering a missed ternary observation',prove(fixed('skip')))
render('OddBlock23','exclusion of an empty block',prove(oddBlock()),1600)
render('OddShell14','local parity implication',prove(oddShell()),2400)

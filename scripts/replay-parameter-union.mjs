// Count the disjoint arithmetic families used in ParameterUnion.
// This checks arithmetic only. The game-theoretic implications are in Lean.
import assert from 'node:assert/strict'

function tile(width,test) {
  let total=0
  for(let x=1;x<=width;++x)for(let y=1;y<=width;++y)total+=Number(test(x,y))
  return total
}
const odd=x=>x%2===1
function older(u,v) {
  const d=u+v
  return (odd(u)||odd(v)) && (d%12===0 ||
    (d%18===0 && u%3!==0) ||
    (odd(u) && odd(v) && u%3!==v%3 &&
       (d%4===0 || d%9===0 || (3*u+v)%9===0 || (u+3*v)%9===0)) ||
    (u%3===0 && v%3===0 && odd(d)))
}
const aligned=(x,y)=>odd(x) && x%4===y%4
const grid=tile(1296,(x,y)=>{
  if(!odd(x) || x%3 || x%9===0)return false
  const yes=[33,57,129].some(c=>(y-c*x)%432===0) || (y-9*x)%648===0
  if(yes)assert.equal(y%9,0)
  return yes
})
assert.equal(grid,1584)
const prior=tile(36,older)
assert.equal(prior,234)
const doubled=tile(12,(x,y)=>(odd(x)||odd(y)) && !(x%12===y%12 && odd(x) && x%3))
assert.equal(doubled,104)
const layers=[]
for (const k of [1,2]) {
  let yes=0, no=0, extra=0
  const unequal=tile(k===1?12:36,(x,y)=>{
    if(x%3===0 || y%3===0)return (x%3===0)!==(y%3===0)
    if(aligned(x,y) && (x%3===y%3 || (k===2 && (x+y)%9!==0)))++yes
    else {
      ++no
      if(aligned(x,y)){
        assert(!older(3**k*x,3**k*y))
        ++extra
      }
    }
    return false
  })
  layers.push([yes,no,unequal,extra])
}
assert.deepEqual(layers,[[4,60,64,4],[60,516,576,12]])
const values=layers[0].map((x,i)=>81*x+layers[1][i])
assert.deepEqual(values,[384,5376,5760,336])
const eq=(a,b,c,d)=>assert.equal(a*d,b*c)
eq(values[0],103680,1,270)
eq(values[1],103680,7,135)
eq(values[0],values[0]+values[1],1,15)
eq(2*grid,1296**2,11,5832)
eq(doubled*4,24**2*3,13,54)
eq(prior,36**2,13,72)
eq(values[3],103680,7,2160)
eq(11*270+5832,5832*270,163,29160)
eq(13*40+13*30+7,2160,917,2160)
console.log({grid,prior,doubled,layers,uniform:'163/29160',nonuniform:'917/2160'})

// Exact Walsh audit for C4 strong powers with arbitrary coupling subgroups.
// Reproduces actual ordinary adjacency spectra; no floating point in certificates.
// JS/Node, no dependencies. Entropy and TV display values use doubles only.
const assert=(p,s)=>{if(!p)throw Error(s)};
function wt(x){let r=0;while(x){x&=x-1;r^=1}return r}
function walsh(a){for(let s=1;s<a.length;s*=2)for(let i=0;i<a.length;i+=2*s)for(let j=0;j<s;j++){const x=a[i+j],y=a[i+j+s];a[i+j]=x+y;a[i+j+s]=x-y}return a}
function baseAdj(k){const N=4**k,a=new Int32Array(N);for(let x=1;x<N;x++){let good=true;for(let j=0;j<k;j++)if(((x>>(2*j))&3)===3){good=false;break}a[x]=+good}return a}
function avgFromSpec(lam){const N=lam.length,groups=new Map;for(let x=0;x<N;x++){const v=lam[x];if(!groups.has(v))groups.set(v,new Int32Array(N));groups.get(v)[x]=1}
 const num=Array(N).fill(0n);for(const a of groups.values()){walsh(a);for(let g=0;g<N;g++)num[g]+=BigInt(a[g])**2n}
 assert(num.reduce((a,b)=>a+b,0n)===BigInt(N)**2n,"average normalization");return num}
function clock(lam){const N=lam.length,a=Array.from({length:4},()=>new Int32Array(N));for(let x=0;x<N;x++){let r=((lam[x]%8)+8)%8;a[r%4][x]=r<4?1:-1}
 for(const v of a)walsh(v);return Array.from({length:N},(_,i)=>{const [w,x,y,z]=a.map(v=>BigInt(v[i]));return [w*w+x*x+y*y+z*z,w*x+x*y+y*z-z*w]})}
function cosets(N,H){const seen=new Uint8Array(N),out=[];for(let v=0;v<N;v++)if(!seen[v]){const C=H.map(h=>v^h);for(const x of C)seen[x]=1;out.push(C)}return out}
function stats(n){const N=n.length,p=n.map(x=>Number(x)/N**2);return {D05:2*Math.log(p.reduce((z,v)=>z+Math.sqrt(v),0))/Math.log(N),D1:p.reduce((s,v)=>s+(v===0?0:-v*Math.log(v)),0)/Math.log(N),D2:-Math.log(p.reduce((s,v)=>s+v*v,0))/Math.log(N),TV:p.reduce((s,v)=>s+Math.abs(v-1/N),0)/2,ret:p[0]}}
function verify(k){const adj=baseAdj(k),N=adj.length,lam=walsh(new Int32Array(adj)),base=avgFromSpec(lam);
 const cEven=N-1,cOdd=(N-1)^ (2<<(2*(k-1))); // replace last digit 11 by 01
 for(let x=0;x<N;x++){let p=1;for(let j=0;j<k;j++)p*=[3,1,1,-1][(x>>(2*j))&3];assert(lam[x]===p-1,"actual adjacency spectrum")}
 const out={k,N,base:stats(base)};
 for(const [label,c] of [["even",cEven],["odd",cOdd]]){
  assert(!adj[c],"add a new edge");
  const A=new Int32Array(adj);A[c]=1;const sp=walsh(A),num=avgFromSpec(sp),instant=clock(sp);
  for(let x=0;x<N;x++)assert(sp[x]===lam[x]+(wt(c&x)?-1:1),"actual perturbation spectrum");
  const target=BigInt(N),flat=instant.every(([u,v])=>u===target&&v===0n);
  assert(flat===(label==="even"),"quarter-clock contrast");
  const Hmask=3; // one local two-bit 11 in an unchanged all-opposite digit
  assert(wt(Hmask&c)===0,"positive locking marginal invariant");
  for(const C of cosets(N,[0,c])){assert(base[C[0]]+base[C[1]]===num[C[0]]+num[C[1]],"exact coarse Cesaro marginal");
   const bc=clockBaseCache(k,lam),[u1,v1]=bc[C[0]],[u2,v2]=bc[C[1]];
   assert(instant[C[0]][0]+instant[C[1]][0]===u1+u2&&instant[C[0]][1]+instant[C[1]][1]===v1+v2,"coarse clock marginal");}
  const fine=base.map((b,g)=>b+base[g^c]); // doubled numerator
  const low=Array(N).fill(0n);
  const groups=new Map();for(let x=0;x<N;x++){if(Math.abs(lam[x]+1)>3)continue;const key=lam[x]+","+wt(c&x);if(!groups.has(key))groups.set(key,new Int32Array(N));groups.get(key)[x]=1}
  for(const a of groups.values()){walsh(a);for(let g=0;g<N;g++)low[g]+=BigInt(a[g])**2n}
  const diff=num.map((v,g)=>2n*v-fine[g]);for(let g=0;g<N;g++){const x=diff[g]<0n?-diff[g]:diff[g];assert(x<=2n*low[g],"relative perturbation from low sectors only")}
  let maxRel=0;for(let g=0;g<N;g++)maxRel=Math.max(maxRel,Math.abs(Number(diff[g]))/Number(fine[g]));
  assert(num[0]>0n,"return positive");
  out[label]={...stats(num),flat,maxRel,clockValues:[...new Set(instant.map(([u,v])=>u+","+v))]};
  if(k===3){if(!out.render)out.render={base:numToRatio(base),baseClock:clockBaseCache(k,lam).map(([u,v])=>(Number(u)+Math.sqrt(2)*Number(v))/N)};out.render[label]=numToRatio(num);out.render[label+"Clock"]=instant.map(([u,v])=>(Number(u)+Math.sqrt(2)*Number(v))/N)}
 }
 return out;
}
const clockCache=new Map();function clockBaseCache(k,lam){if(!clockCache.has(k))clockCache.set(k,clock(lam));return clockCache.get(k)}
function numToRatio(num){return num.map(v=>Number(v)/num.length)}
function subgroup(k,r){const N=4**k,H=[0];let state=(919+k*31+r)|0;while(H.length<2**r){state=(Math.imul(state,1664525)+1013904223)|0;let v=(state>>>0)%N;if(v!==0&&!H.includes(v))H.push(...H.map(h=>h^v))}return H}
function verifyMulti(k,r){const N=4**k,A=baseAdj(k),lam=walsh(new Int32Array(A)),p=avgFromSpec(lam),H=subgroup(k,r);let flips=0;for(let c of H)if(c&&wt(c^(c>>1))===0){A[c]^=1;flips++}if(!flips){A[H[1]]^=1;flips++}
 const sp=walsh(A),q=avgFromSpec(sp),Cp=clock(lam),Cq=clock(sp);
 for(const C of cosets(N,H)){let p0=0n,q0=0n,p1=0n,q1=0n,p2=0n,q2=0n;for(const y of C){p0+=p[y];q0+=q[y];p1+=Cp[y][0];q1+=Cq[y][0];p2+=Cp[y][1];q2+=Cq[y][1]}assert(p0===q0&&p1===q1&&p2===q2,"arbitrary commuting perturbation coset invariance")}
 return {k,r,flips,cosets:N/H.length}
}
const report=[];for(let k=2;k<=8;k++){const R=verify(k);report.push(R);console.log("DEPTH",k,"N",R.N,"even clock",R.even.flat,"odd clock",R.odd.flat,"D1 and returns",...["base","even","odd"].map(x=>[R[x].D1.toFixed(8),R[x].ret.toFixed(8)].join("/")),"max relative vs fine",R.even.maxRel.toExponential(4),R.odd.maxRel.toExponential(4))}
for(let k=2;k<=7;k++)for(let r=1;r<=Math.min(k,4);r++){const R=verifyMulti(k,r);console.log("MULTI",JSON.stringify(R))}
console.log("PASS_ALL");

function polys(k){
 const out=[];for(let a=0;a<=k;a++){let c=[1n];for(let i=0;i<k;i++){let v=i<a?3n:-1n, r=Array(c.length+1).fill(0n);for(let j=0;j<c.length;j++){r[j]+=v*c[j];r[j+1]+=c[j]}c=r}out.push({F:c.reduce((s,x)=>s+x*x,0n),c0:c[0],c1:c[1]})}return out
}
function typeNum(k,P,a,b,d,mode){
 const x=a+(d===0),y=b+(d===3);
 const base=(P[x].F+P[y].F)/2n; if(mode==="base")return base;
 const last=d^(mode==="even"?3:1),sx=b+(last===0),sy=a+(last===3),shift=(P[sx].F+P[sy].F)/2n;
 let fine=base+shift;assert(fine%2n===0n,"refined numerator integral");fine/=2n;
 const signed=(n0,n3,j,sign)=>{let L=j?P[n0].c1:P[n0].c0,M=j?P[n3].c1:P[n3].c0;if((k-j)%2)M=-M;let f=L+BigInt(sign)*M;assert(f%2n===0n,"signed slice");return f/2n};
 const groups=new Map();let norm=0n;
 for(let j=0;j<=1;j++)for(const sign of [-1,1])for(const eps of [-1,1]){
  const x1=signed(x,y,j,sign),x2=signed(sx,sy,j,sign),A=x1+BigInt(eps)*x2;
  assert(A%2n===0n,"joint slice");const v=A/2n,E=sign*3**j+eps;
  groups.set(E,(groups.get(E)||0n)+v);norm+=v*v;
 }
 const actual=fine+[...groups.values()].reduce((s,v)=>s+v*v,0n)-norm;assert(actual>=0n,"actual positive");return actual;
}
function calcTypes(k,compare){
 const P=polys(k),f=[1n];for(let i=1;i<=k;i++)f.push(f.at(-1)*BigInt(i));
 const den=16n**BigInt(k),N=4**k,out={k,N};
 const modes=["base","even","odd"];
 const sums=Object.fromEntries(modes.map(m=>[m,{num:0n,H:0,S05:0,S2:0,TV:0}]));
 for(let a=0;a<k;a++)for(let b=0;b<k-a;b++){let c=k-1-a-b,M=f[k-1]/(f[a]*f[b]*f[c])*2n**BigInt(c);
  for(let d=0;d<4;d++)for(const mode of modes){const num=typeNum(k,P,a,b,d,mode),z=sums[mode];z.num+=M*num;const p=Number(num)/Number(den),m=Number(M);if(p>0){z.H-=m*p*Math.log(p);z.S05+=m*Math.sqrt(p);z.S2+=m*p*p}z.TV+=m*Math.abs(p-1/N)/2;}}
 for(const m of modes){const z=sums[m];assert(z.num===den,"type exact normalization");out[m]={D05:2*Math.log(z.S05)/Math.log(N),D1:z.H/Math.log(N),D2:-Math.log(z.S2)/Math.log(N),TV:z.TV,ret:Number(typeNum(k,P,k-1,0,0,m))/Number(den)}}
 if(compare){
  const A=baseAdj(k),N=A.length;for(const mode of modes){const S=new Int32Array(A);if(mode!=="base")S[mode==="even"?N-1:(N-1)^(2<<(2*(k-1)))]=1;const exact=avgFromSpec(walsh(S));for(let y=0;y<N;y++){let a=0,b=0;for(let i=0;i<k-1;i++){const d=(y>>(2*i))&3;a+=d===0;b+=d===3}const d=(y>>(2*(k-1)))&3;assert(exact[y]===typeNum(k,P,a,b,d,mode),"type vs actual Walsh");}}
 }
 return out
}
const bigData=[2,3,4,5,6,7,8,16,32,64,128,200].map(k=>calcTypes(k,k<=8));
console.log("TYPE_DATA",JSON.stringify(bigData));
console.log("PASS_TYPE");

console.log("FIGURE_DATA",JSON.stringify(report.find(r=>r.k===3).render));

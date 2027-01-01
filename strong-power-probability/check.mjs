// Reproducible exact integer tests for the analytic strong-power dephasing archive.
// Node.js (no dependencies). This is a check, not the general proof.
const assert=(x,m)=>{if(!x)throw Error(m)};
function walsh(a){for(let s=1;s<a.length;s*=2)for(let i=0;i<a.length;i+=2*s)for(let j=0;j<s;j++){const u=a[i+j],v=a[i+j+s];a[i+j]=u+v;a[i+j+s]=u-v}return a}
function coeff(g,k,L,M){let a=[1n],b=[1n];for(let i=0;i<k;i++){const x=(g>>(2*i))&3;function mul(c,v){const r=Array(c.length+1).fill(0n);for(let j=0;j<c.length;j++){r[j]+=c[j]*BigInt(v);r[j+1]+=c[j]}return r}a=mul(a,L[x]);b=mul(b,M[x])}return [...a,...b].reduce((s,v)=>s+v*v,0n)}
function c4(k){const N=4**k,mu=[3,1,1,-1],groups=new Map();
for(let x=0;x<N;x++){let v=1;for(let j=0;j<k;j++)v*=mu[(x>>(2*j))&3];if(!groups.has(v))groups.set(v,new Int32Array(N));groups.get(v)[x]=1}
let num=Array(N).fill(0n);for(const a of groups.values()){walsh(a);for(let i=0;i<N;i++)num[i]+=BigInt(a[i])**2n}
let total=0n;for(let g=0;g<N;g++){assert(2n*num[g]===coeff(g,k,[3,-1,-1,-1],[1,1,1,-3]),"C4 coefficient identity");total+=num[g]}
assert(total===BigInt(N)**2n,"C4 normalisation");
return {N,num};
}
// C6 Fourier projectors (each column scaled by 6), actual eigenvalues of I+A.
function c6(k){const N=6**k,lambda=[3,2,0,-1],columns=[[1,1,1,1,1,1],[2,1,-1,-2,-1,1],[2,-1,-1,2,-1,-1],[1,-1,1,-1,1,-1]];
const all=4**k;let total=0n;
for(let y=0;y<N;y++){let yy=y,ys=[];for(let i=0;i<k;i++){ys.push(yy%6);yy=Math.floor(yy/6)}
let exact=new Map(),nz=new Map();for(let s=0;s<all;s++){let ss=s,prod=1,amp=1n,c3=0,c2=0,sg=0,zero=false;for(let i=0;i<k;i++){let j=ss%4;ss=Math.floor(ss/4);prod*=lambda[j];amp*=BigInt(columns[j][ys[i]]);if(j===0)c3++;if(j===1)c2++;if(j===2)zero=true;if(j===3)sg^=1}
exact.set(prod,(exact.get(prod)||0n)+amp);if(!zero){let key=[c3,c2,sg].join(",");nz.set(key,(nz.get(key)||0n)+amp)}}
let d=BigInt(6)**BigInt(k),q=ys.reduce((a,y)=>a*BigInt((y===0?6:0)-columns[2][y]),1n);
let z=(y===0?d:0n)-q;assert(z===(exact.get(0)||0n),"C6 zero spectral projector");
const a=[...exact.values()].reduce((s,v)=>s+v*v,0n),b=z*z+[...nz.values()].reduce((s,v)=>s+v*v,0n);
assert(a===b,"C6 nonzero character orthogonality");total+=a;
}assert(total===BigInt(N)**2n,"C6 normalization");return N;}
function complete(m,k){const N=BigInt(m)**BigInt(k),diag=(N-1n)**2n+1n,off=2n;assert(diag+(N-1n)*off===N*N,"complete graph normalization");return {N:String(N),diag:String(diag),denominator:String(N*N)};}
// Print exact checks and finite size illustrative statistics, derived from exact numerators.
for(let k=1;k<=7;k++){const {N,num}=c4(k),p=num.map(x=>Number(x)/N**2);
const H=p.reduce((s,v)=>s+(v===0?0:-v*Math.log(v)),0)/Math.log(N);
const D2=-Math.log(p.reduce((s,v)=>s+v*v,0))/Math.log(N);
const TV=p.reduce((s,v)=>s+Math.abs(v-1/N),0)/2;
console.log("C4",k,N,"exact all displacements",N,"H/log(N)",H.toFixed(8),"D2 finite",D2.toFixed(8),"TV",TV.toFixed(8),"return",p[0].toFixed(8));}
for(let k=1;k<=5;k++)console.log("C6",k,c6(k),"exact all displacements");
for(const m of [2,3,5])for(const k of [1,3,10])console.log("complete",m,k,JSON.stringify(complete(m,k)));

function typeMoments(k){
 const F=[];let factorial=[1n];for(let i=1;i<=k;i++)factorial.push(factorial.at(-1)*BigInt(i));
 for(let a=0;a<=k;a++){let c=[1n];for(let j=0;j<k;j++){const v=j<a?3n:-1n,r=Array(c.length+1).fill(0n);for(let i=0;i<c.length;i++){r[i]+=v*c[i];r[i+1]+=c[i]}c=r}F.push(c.reduce((s,v)=>s+v*v,0n))}
 let total=0n,H=0,S05=0,S2=0,TV=0,N=4**k,den=16n**BigInt(k);
 for(let a=0;a<=k;a++)for(let b=0;b<=k-a;b++){let c=k-a-b,mult=factorial[k]/(factorial[a]*factorial[b]*factorial[c])*2n**BigInt(c);const sum=F[a]+F[b];assert(sum%2n===0n,"C4 type numerator integrality");let num=sum/2n;total+=mult*num;const p=Number(num)/Number(den),m=Number(mult);
 if(p>0){H-=m*p*Math.log(p);S05+=m*Math.sqrt(p);S2+=m*p*p}TV+=m*Math.abs(p-1/N)/2;}
 assert(total===den,"C4 type exact sum");
 if(k<=7){const {num}=c4(k);for(let g=0;g<num.length;g++){let a=0,b=0;for(let i=0;i<k;i++){const x=(g>>(2*i))&3;if(x===0)a++;if(x===3)b++}assert(2n*num[g]===F[a]+F[b],"type identity vs full Walsh")}}
 return {k,D05:2*Math.log(S05)/Math.log(N),D1:H/Math.log(N),D2:-Math.log(S2)/Math.log(N),TV,return:Number((F[k]+F[0])/2n)/Number(den)}
}
const data=[1,2,3,4,5,6,7,8,16,32,64,128,200].map(typeMoments);
console.log("TYPE_DATA",JSON.stringify(data));
console.log("D1 limit",(4*Math.log(2)-1.25*Math.log(3)-0.5)/Math.log(4));

console.log("PASS: all exact spectral and type checks");

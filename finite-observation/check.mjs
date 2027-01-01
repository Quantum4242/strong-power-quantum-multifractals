// Node.js standard library only. Numerical checks of the analytic finite-window theorem.
// No numerical result is used to certify the asymptotic proof.
const Z=[-2,-1.5,-1,-.5,0,.5,1,1.5,2];
const ln3=Math.log(3),ln4=Math.log(4),phi=(1+Math.sqrt(5))/2;
const D1inf=(4*Math.log(2)-1.25*ln3-.5)/ln4;
function sinc(x){x=Math.abs(x); if(x<1e-5)return 1-x*x/6;if(x>1e15)return 0;return Math.sin(x)/x;}
function kernel(logT,sign,logE){
  const n=sign.length, K=new Float64Array(n*n);
  for(let i=0;i<n;i++){K[i*n+i]=1;for(let j=0;j<i;j++){
    const hi=Math.max(logE[i],logE[j]),lo=Math.min(logE[i],logE[j]);
    const diff=sign[i]===sign[j]?-Math.expm1(lo-hi):1+Math.exp(lo-hi);
    const y=sinc(Math.exp(logT+hi)*diff);K[i*n+j]=K[j*n+i]=y;
  }}return K;
}
function quadratic(v,K){const n=v.length;let s=0;for(let i=0;i<n;i++){
 let q=0;for(let j=0;j<n;j++)q+=K[i*n+j]*v[j];s+=v[i]*q;
}return s;}
function C(n,k){let r=1n; for(let j=1;j<=k;j++)r=r*BigInt(n-j+1)/BigInt(j);return r;}
function poly(h,k,c,d){let A=[1n];for(let j=0;j<k;j++){let v=BigInt(j<h?c:d),B=Array(A.length+1).fill(0n);A.forEach((a,i)=>{B[i]+=v*a;B[i+1]+=a;});A=B;}return A;}
function c4(k){
 const n=2*(k+1);let sign=[],logE=[],vectors=[],L=[],M=[];
 for(let a=0;a<=k;a++){sign.push(1,-1);logE.push((a-k)*ln3,(a-k)*ln3);L.push(poly(a,k,3,-1));M.push(poly(a,k,-3,1));}
 const denom=4**k;let mass0=0,entropy0=0,ret0=0;
 for(let h=0;h<=k;h++)for(let j=0;j<=k-h;j++){
   let mult=C(k,h)*C(k-h,j)*2n**BigInt(k-h-j),logM=Math.log(Number(mult));
   const v=new Float64Array(n), scale=Math.sqrt(Number(mult))/denom;
   for(let a=0;a<=k;a++){v[2*a]=Number((L[h][a]+M[j][a])/2n)*scale;v[2*a+1]=Number((L[h][a]-M[j][a])/2n)*scale;}
   let m0=v.reduce((s,b)=>s+b*b,0);
   mass0+=m0; if(m0>0)entropy0+=m0*(logM-Math.log(m0));
   if(h===k)ret0=m0;
   vectors.push({v,logM,m0,central:h===k});
 }
 if(Math.abs(mass0-1)>1e-10)throw new Error("C4 infinite normalization");
 let out=[];for(const z of Z){
   const logT=(.75*k+z*Math.sqrt(3*k)/4)*ln3, K=kernel(logT,sign,logE);
   let mass=0,H=0,tv=0,ret=0,neg=0;
   for(const {v,logM,m0,central} of vectors){
     let q=quadratic(v,K);
     if(q<0){neg-=q;q=0;}
     mass+=q; if(q>0)H+=q*(logM-Math.log(q));tv+=Math.abs(q-m0)/2;if(central)ret=q;
   }
   if(Math.abs(mass-1)>2e-9||neg>2e-9)throw new Error("C4 window mass "+JSON.stringify({k,z,mass,neg}));
   out.push({z,return:ret,tv,D1:H/(k*ln4),mass,neg});
 }
 return {k,returnInf:ret0,D1Inf:entropy0/(k*ln4),out};
}
function c4Return(k){
 let sign=[],logE=[],w=[];for(let a=0;a<=k;a++){
   const b=k-a,wt=Number(C(k,a))*Math.exp(b*ln3-k*ln4);
   const bias=3**(-b);
   sign.push(1,-1);logE.push((a-k)*ln3,(a-k)*ln3);w.push(wt*(1+bias)/2,wt*(1-bias)/2);
 }
 if(Math.abs(w.reduce((s,x)=>s+x,0)-1)>2e-10)throw Error("C4 return weights");
 return {k,out:Z.map(z=>({z,return:quadratic(w,kernel((.75*k+z*Math.sqrt(3*k)/4)*ln3,sign,logE))}))};
}
function c5Return(k){
 const a=[0,ln3-Math.log(phi),ln3+Math.log(phi)],wts=[.2,.4,.4],mu=a.reduce((s,v,i)=>s+v*wts[i],0),sigma=Math.sqrt(a.reduce((s,v,i)=>s+(v-mu)**2*wts[i],0));
 let w=[],sign=[],logE=[];
 for(let b=0;b<=k;b++)for(let c=0;c<=k-b;c++){
   const d=k-b-c;
   w.push(Number(C(k,b)*C(k-b,c))*Math.exp((c+d)*Math.log(2)-k*Math.log(5)));
   sign.push(d%2===0?1:-1);logE.push((b-k)*ln3+(c-d)*Math.log(phi));
 }
 if(Math.abs(w.reduce((s,x)=>s+x,0)-1)>2e-10)throw Error("C5 weights");
 return {k,mu,sigma,out:Z.map(z=>({z,return:quadratic(w,kernel(k*mu+z*sigma*Math.sqrt(k),sign,logE))}))};
}

function coupledReturn(k,odd){
 const states=new Map([["0,1,1",1n]]);
 let current=states;
 for(let i=0;i<k;i++){
  const local=odd&&i===k-1?[[1,1,1],[0,1,1],[0,1,-1],[0,-1,-1]]:[[1,1,1],[0,1,-1],[0,1,-1],[0,-1,1]];
  const next=new Map;
  for(const [key,v] of current){const [a,b,c]=key.split(",").map(Number);
   for(const [u,f,g] of local){const key2=[a+u,b*f,c*g].join(",");next.set(key2,(next.get(key2)||0n)+v);}
  }current=next;
 }
 const total=4n**BigInt(k);
 if([...current.values()].reduce((a,b)=>a+b,0n)!==total)throw Error("coupled count");
 const rows=[...current].map(([key,v])=>{const [a,b,c]=key.split(",").map(Number);return {a,b,c,w:Number(v)/Number(total)};});
 let out=[];
 for(const gamma of [0,.25,.5,1,2,4,8]){
   // Normalized spectral bandwidth, z=0. For k<=256 this conversion is finite.
   const logT=.75*k*ln3;let stay=0,transfer=0;
   for(const p of rows)for(const q of rows){
     const hi=Math.max(p.a,q.a),lo=Math.min(p.a,q.a);
     let d;
     if(p.a===q.a)d=(p.b-q.b)*Math.exp(logT+(p.a-k)*ln3);
     else if(p.a>q.a)d=Math.exp(logT+(hi-k)*ln3)*(p.b-q.b*Math.exp((lo-hi)*ln3));
     else d=Math.exp(logT+(hi-k)*ln3)*(p.b*Math.exp((lo-hi)*ln3)-q.b);
     const val=p.w*q.w*sinc(d+gamma*(p.c-q.c));
     stay+=val;transfer+=val*p.c*q.c;
   }
   out.push({gamma,stay,transfer,sum:stay+transfer});
 }
 return {k,odd,out};
}

function calculate(){
 let full=[8,16,32,64].map(c4);
 let c4r=[16,64,256,512].map(c4Return);
 for(let row of full.filter(r=>r.k===16||r.k===64)){
   let r=c4r.find(x=>x.k===row.k);
   for(let j=0;j<Z.length;j++)if(Math.abs(row.out[j].return-r.out[j].return)>1e-11)throw Error("return independent formulas mismatch");
 }
 let c5r=[8,16,32,64].map(c5Return);
 const coupling=[16,64,256].flatMap(k=>[false,true].map(odd=>coupledReturn(k,odd)));
 for(const row of coupling){
   const base=row.out[0].sum;
   for(const p of row.out)if(Math.abs(p.sum-base)>1e-10)throw Error("coarse paired mass changed");
   const ref=c4r.find(x=>x.k===row.k);
   if(ref&&Math.abs(row.out[0].stay-ref.out.find(x=>x.z===0).return)>1e-11)throw Error("coupled zero-strength return mismatch");
 }
 return {D1inf,Z,full,c4r,c5r,coupling,verification:"PASS: normalized full type probabilities; independent C4 return formulas; exact joint multiplicity totals; numerical invariance of paired coarse mass and zero-coupling return. Finite values are numerical, not Lean."};
}
console.log(JSON.stringify(calculate(),null,2));
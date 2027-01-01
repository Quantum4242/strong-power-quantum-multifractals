// Standard ECMAScript. Numerical evaluation of actual position-distribution
// entropies; the trigonometric product quadrature is exact in exact arithmetic.
const L=[0];for(let n=1;n<=4096;n++)L.push(L.at(-1)+Math.log(n));
const f=(n)=>n>0?n*Math.log(n):0;
function entropyTerm(logp,logmult){const a=Math.exp(logp+logmult);return [a,-a*logp];}
function lchoose(n,h){return L[n]-L[h]-L[n-h];}
function logadd(a,b){if(a<b)[a,b]=[b,a];return a+Math.log1p(Math.exp(b-a));}
function c4Position(n){
  // Conditional distinguished p = (5+3cos theta)/8, all others equal.
  // n+1 equally spaced midpoint nodes integrate every Fourier degree<=n.
  const m=n+1,ls=[],lo=[],I=[];
  for(let i=0;i<m;i++){
    const theta=2*Math.PI*(i+.5)/m;
    const c=Math.cos(theta);
    ls.push(Math.log((5+3*c)/8));
    lo.push(Math.log(Math.max((1-c)/8,1e-300)));
  }
  for(let h=0;h<=n;h++){
    const q=n-h, scale=f(h)+f(q)-f(n)-q*Math.log(3);
    let s=0;for(let i=0;i<m;i++)s+=Math.exp(h*ls[i]+q*lo[i]-scale);
    I.push(scale+Math.log(s/m));
  }
  let mass=0,H=0,overlap=0;
  for(let h=0;h<=n;h++)for(let j=0;j<=n-h;j++){
    const r=n-h-j,lp=logadd(I[h],I[j])-Math.LN2,lm=L[n]-L[h]-L[j]-L[r]+r*Math.LN2;
    const [a,hh]=entropyTerm(lp,lm);mass+=a;H+=hh;overlap+=Math.exp(lm+Math.min(lp,-n*Math.log(4)));
  }
  if(Math.abs(mass-1)>1e-8)throw Error("C4 position mass "+mass);
  return {h:H,overlap};
}
function c5Position(n){
  const m=n+1, npts=m*m, a=new Float64Array(npts),b=new Float64Array(npts),c=new Float64Array(npts);
  const cos1=Math.cos(2*Math.PI/5),cos2=Math.cos(4*Math.PI/5);
  let idx=0;
  for(let i=0;i<m;i++)for(let j=0;j<m;j++){
    const u=2*Math.PI*(i+.5)/m,v=2*Math.PI*(j+.5)/m;
    function prob(x,y){
      const re=.2+.4*x*Math.cos(u)+.4*y*Math.cos(v), im=.4*x*Math.sin(u)+.4*y*Math.sin(v);
      return re*re+im*im;
    }
    let q=[prob(1,1),2*prob(cos1,cos2),2*prob(cos2,cos1)],mass=q.reduce((s,x)=>s+x,0);
    if(Math.abs(mass-1)>1e-12)throw Error("C5 phase normalized "+mass);
    a[idx]=Math.log(Math.max(q[0],1e-300));b[idx]=Math.log(Math.max(q[1],1e-300));c[idx]=Math.log(Math.max(q[2],1e-300));idx++;
  }
  let H=0,mass=0,overlap=0;
  // We merge equivalent +/− displacement outcomes. These signs, conditional
  // on the 3 categories, have no information about the shared phase.
  for(let i=0;i<=n;i++)for(let j=0;j<=n-i;j++){
    const k=n-i-j, scale=f(i)+f(j)+f(k)-f(n);let sum=0;
    for(let u=0;u<npts;u++)sum+=Math.exp(i*a[u]+j*b[u]+k*c[u]-scale);
    if(!(sum>0))throw Error("quadrature underflow");
    const lp=scale+Math.log(sum/npts),lm=L[n]-L[i]-L[j]-L[k];
    const [v,hh]=entropyTerm(lp,lm);mass+=v;H+=hh;overlap+=Math.exp(lm+Math.min(lp,-n*Math.log(5)+(j+k)*Math.log(2)));
  }
  if(Math.abs(mass-1)>1e-8)throw Error("C5 position mass "+mass);
  return {h:H,overlap};
}
function Hbeta(n){
  let H=0,mass=0;
  for(let h=0;h<=n;h++){
    const q=n-h,lp=L[2*h]-L[h]+L[2*q]-L[q]-n*Math.log(4)-L[n];
    const [v,hh]=entropyTerm(lp,lchoose(n,h));mass+=v;H+=hh;
  }
  if(Math.abs(mass-1)>1e-8)throw Error("beta normalization");
  return H;
}
function q4(n){
  let H=0, mass=0;
  for(let a=0;a<=n;a++){
    const b=n-a,lw=lchoose(n,a)+b*Math.log(3)-n*Math.log(4),bias=3**(-b);
    for(const s of [1,-1])if(1+s*bias>0){
      const l=lw+Math.log((1+s*bias)/2);mass+=Math.exp(l);H-=Math.exp(l)*l;
    }
  }
  if(Math.abs(mass-1)>1e-8)throw Error("q4 normalization");return H;
}
function q5(n){
  let H=0,mass=0;
  for(let a=0;a<=n;a++)for(let b=0;b<=n-a;b++){
    const c=n-a-b,l=L[n]-L[a]-L[b]-L[c]+(b+c)*Math.log(2)-n*Math.log(5);
    mass+=Math.exp(l);H-=Math.exp(l)*l;
  }
  if(Math.abs(mass-1)>1e-8)throw Error("q5 normalization");return H;
}
function qsigned(n){
  let H=Math.log(2),mass=0;for(let h=0;h<=n;h++){const l=lchoose(n,h)-n*Math.log(2);H-=Math.exp(l)*l;mass+=Math.exp(l);}
  if(Math.abs(mass-1)>1e-8)throw Error("qsigned normalization");return H;
}
function calc(){
  const c4=[4,8,16,32,64,128,256,512,1024].map(k=>({k,...c4Position(k),qh:q4(k)}));
  const c5=[4,8,16,32,64,128].map(k=>({k,...c5Position(k),qh:q5(k)}));
  const signed=[4,8,16,32,64,128,256,512,1024,2048].map(k=>({k,h:Hbeta(k),qh:qsigned(k)}));
  const MI=(rows)=>rows.slice(1).map((r,i)=>({k:r.k,position:2*rows[i].h-r.h,quantum:2*rows[i].qh-r.qh}));
  const smi=signed.slice(2).map((r,j)=>{
    const i=j+2;
    return {k:r.k,position:Math.LN2+(2*signed[i-1].h-r.h)/2,
      twoPrep:Math.LN2+2*signed[i-2].h-signed[i-1].h,
      quantum:2*signed[i-1].qh-r.qh};
  });
  return {c4:MI(c4),c5:MI(c5),signed:smi,overlap4:c4.map(r=>({k:r.k,overlap:r.overlap,scaled:r.overlap/(Math.log(r.k)/r.k)**.25})),overlap5:c5.map(r=>({k:r.k,overlap:r.overlap,scaled:r.overlap/(Math.log(r.k)/r.k)})),verification:"PASS masses within 1e-8 for all probability and spectral entropies; C4/C5 use degree-exact Fourier grid in exact arithmetic. Numerical values are double precision."};
}
console.log(JSON.stringify(calc(),null,2));
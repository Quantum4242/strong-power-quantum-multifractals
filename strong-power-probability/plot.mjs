// Data-driven SVG plot. Run with Node after `node check.mjs > check.log`.
import fs from "node:fs";
const log=fs.readFileSync(new URL("./check.log",import.meta.url),"utf8");
const data=JSON.parse(log.split("\n").find(x=>x.startsWith("TYPE_DATA ")).slice(10));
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

function makeFigure(data){
 const A= c4(3),N=A.N, num=A.num.map(Number);
 const w=1180,h=420,parts=[];
 const esc=s=>String(s).replaceAll("&","&amp;").replaceAll("<","&lt;");
 const add=s=>parts.push(s), label=(x,y,s,size=15,extra="")=>add(`<text x="${x}" y="${y}" font-size="${size}" ${extra}>${esc(s)}</text>`);
 const line=(x1,y1,x2,y2,stroke="#444",extra="")=>add(`<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" stroke="${stroke}" ${extra}/>`);
 add(`<svg xmlns="http://www.w3.org/2000/svg" width="${w}" height="${h}" viewBox="0 0 ${w} ${h}"><rect width="100%" height="100%" fill="white"/><g font-family="Arial, Helvetica, sans-serif" fill="#202630">`);
 label(22,25,"(a) Actual Cesàro transition probabilities",17,'font-weight="bold"');
 label(22,47,"C₄ strong power, 64 vertices",14);
 const x0=25,y0=65,s=4.3,groups=new Map();
 function color(t){t=Math.max(-3,Math.min(4,t));const c=t<0?[51,103,181]:[179,50,48],v=Math.min(1,Math.abs(t)/(t<0?3:4));return "rgb("+c.map(q=>Math.round(250+(q-250)*v)).join(",")+")"}
 for(let y=0;y<N;y++)for(let x=0;x<N;x++){const l=Math.log2(num[x^y]/N),c=color(Math.round(l*6)/6);if(!groups.has(c))groups.set(c,[]);groups.get(c).push(`M${(x0+x*s).toFixed(2)} ${(y0+y*s).toFixed(2)}h${s}v${s}h-${s}z`)}
 for(const [c,paths] of groups)add(`<path fill="${c}" d="${paths.join("")}"/>`);
 add(`<rect x="${x0}" y="${y0}" width="${N*s}" height="${N*s}" stroke="#222" fill="none" stroke-width=".8"/>`);
 label(162,357,"Initial vertex",14,'text-anchor="middle"'); label(14,206,"Final vertex",14,'text-anchor="middle" transform="rotate(-90 14 206)"');
 for(let i=0;i<70;i++)add(`<rect x="${36+i*3.4}" y="371" width="3.4" height="10" fill="${color(-3+i/10)}"/>`);
 label(36,395,"−3",13);label(138,395,"0",13);label(268,395,"4",13);label(162,414,"log₂(64 M̄ᵤᵥ), clipped",13,'text-anchor="middle"');
 label(341,25,"(b) Participation entropy",17,'font-weight="bold"');
 label(341,47,"Exact spectral weights; finite-depth statistics",14);
 const ax=363,ay=64,aw=360,ah=278,X=k=>ax+Math.log(k)/Math.log(200)*aw,Y=v=>ay+ah*(1-v);
 for(let i=0;i<=4;i++){const v=i/4;line(ax,Y(v),ax+aw,Y(v),"#e0e5ea");label(ax-8,Y(v)+5,v.toFixed(2),12,'text-anchor="end"')}
 for(const k of [1,2,4,8,16,32,64,128,200]){line(X(k),ay+ah,X(k),ay+ah+4);label(X(k),ay+ah+18,k,12,'text-anchor="middle"')}
 const specs=[["D05","#2477a8","α = 0.5",1],["D1","#009d82","α = 1",(4*Math.log(2)-1.25*Math.log(3)-.5)/Math.log(4)],["D2","#bd4b40","α = 2",0]];
 for(const [key,c,name,limit] of specs){line(ax,Y(limit),ax+aw,Y(limit),c,'stroke-dasharray="5 5" stroke-opacity=".5"');add(`<polyline points="${data.map(p=>X(p.k).toFixed(2)+","+Y(p[key]).toFixed(2)).join(" ")}" stroke="${c}" stroke-width="2.5" fill="none"/>`);for(const p of data)add(`<circle cx="${X(p.k)}" cy="${Y(p[key])}" r="2.6" fill="${c}"/>`)}
 line(ax,ay,ax,ay+ah);line(ax,ay+ah,ax+aw,ay+ah);
 label(ax+aw/2,ay+ah+42,"Strong-product depth k (log scale)",14,'text-anchor="middle"');
 specs.forEach(([key,c,name],i)=>{line(ax+8+i*113,401,ax+25+i*113,401,c,'stroke-width="3"');label(ax+29+i*113,406,name,12)});
 label(779,25,"(c) Exact singularity spectrum",17,'font-weight="bold"');
 label(779,47,"Symbolic product metric",14);
 const bx=810,by=64,bw=305,bh=278,XX=a=>bx+bw*a,YY=a=>by+bh*(1-a);
 for(let i=0;i<=4;i++){const a=i/4;line(bx,YY(a),bx+bw,YY(a),"#e0e5ea");line(XX(a),by,XX(a),by+bh,"#e0e5ea");label(bx-8,YY(a)+4,a.toFixed(2),12,'text-anchor="end"');label(XX(a),by+bh+18,a.toFixed(2),12,'text-anchor="middle"')}
 line(bx,by,bx,by+bh);line(bx,by+bh,bx+bw,by+bh);line(bx,YY(0),XX(1),YY(1),"#006f80",'stroke-width="3"');
 label(XX(.56),YY(.56)-18,"f(a) = a",18,'font-weight="bold"');label(bx+bw/2,by+bh+42,"Local dimension a",14,'text-anchor="middle"');label(bx-37,by+bh/2,"Hausdorff dimension f(a)",14,`text-anchor="middle" transform="rotate(-90 ${bx-37} ${by+bh/2})"`);
 add("</g></svg>");return parts.join("\n")
}
fs.writeFileSync(new URL("./strong-power-probability.svg",import.meta.url),makeFigure(data));

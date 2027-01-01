import fs from "node:fs";
const data=JSON.parse(fs.readFileSync(new URL("check.json",import.meta.url),"utf8"));
function normal(x){ // Numerical quadrature (visualizing the analytic cdf)
 const n=2400,a=-9,h=(x-a)/n;
 let s=0;for(let i=0;i<=n;i++){const v=a+i*h;s+=(i===0||i===n?1:i%2===0?2:4)*Math.exp(-v*v/2)/Math.sqrt(2*Math.PI);}
 return s*h/3;
}
function plot(data){
 const W=1120,H=760;
 const c={ink:"#253746",grid:"#e2e8ed",dark:"#18324b",teal:"#127f82",orange:"#bd621e",violet:"#7055a3",light:"#95b0c4"};
 const out=['<svg xmlns="http://www.w3.org/2000/svg" width="'+W+'" height="'+H+'" viewBox="0 0 '+W+' '+H+'">','<rect width="100%" height="100%" fill="white"/>','<g font-family="Arial, Helvetica, sans-serif" fill="'+c.ink+'">'];
 const txt=(x,y,t,size=14,anchor="start",extra="")=>out.push('<text x="'+x+'" y="'+y+'" font-size="'+size+'" text-anchor="'+anchor+'" '+extra+'>'+t+'</text>');
 const line=(x1,y1,x2,y2,col,w=1,dash="")=>out.push('<line x1="'+x1+'" y1="'+y1+'" x2="'+x2+'" y2="'+y2+'" stroke="'+col+'" stroke-width="'+w+'" '+(dash?'stroke-dasharray="'+dash+'"':'')+'/>');
 txt(W/2,29,"Finite observation builds the probability fractal on a logarithmic time scale",23,"middle",'font-weight="bold"');
 txt(W/2,52,"Ordinary strong graph powers • fixed Hamiltonian bandwidth • uniform finite-time observation",14,"middle");
 function panel(x,y,w,h,title,xrange,yrange,xticks,yticks,xlabel){
   txt(x-4,y-13,title,17,"start",'font-weight="bold"');
   const xx=v=>x+(v-xrange[0])*w/(xrange[1]-xrange[0]),yy=v=>y+h-(v-yrange[0])*h/(yrange[1]-yrange[0]);
   for(const v of yticks){const Y=yy(v);line(x,Y,x+w,Y,c.grid);txt(x-10,Y+5,v.toFixed(2).replace(/0$/,"").replace(/\.$/,""),12,"end");}
   for(const v of xticks){const X=xx(v);line(X,y+h,X,y+h+5,c.ink);txt(X,y+h+20,String(v),12,"middle");}
   line(x,y,x,y+h,c.ink);line(x,y+h,x+w,y+h,c.ink);
   txt(x+w/2,y+h+41,xlabel,14,"middle");
   return {x,y,w,h,xx,yy};
 }
 function curve(p,pts,col,dash="",points=false,w=2){
 const path=pts.map((a,i)=>(i?"L":"M")+p.xx(a[0]).toFixed(2)+","+p.yy(a[1]).toFixed(2)).join(" ");
 out.push('<path d="'+path+'" fill="none" stroke="'+col+'" stroke-width="'+w+'" stroke-linejoin="round" '+(dash?'stroke-dasharray="'+dash+'"':'')+'/>');
 if(points)for(const a of pts)out.push('<circle cx="'+p.xx(a[0])+'" cy="'+p.yy(a[1])+'" r="2.8" fill="white" stroke="'+col+'" stroke-width="1.5"/>');
 }
 function legend(p,items,xoffset=10,yoffset=12){
 let x=p.x+xoffset,y=p.y+yoffset;
 for(const a of items){line(x,y-4,x+25,y-4,a[1],2.3,a[2]||"");txt(x+32,y,a[0],12);y+=17;}
 }
 const zlabel="z = (log T − kμ)/(σ√k)";
 const Z=Array.from({length:161},(_,i)=>-2+i/40);
 const p1=panel(70,89,445,215,"(a) Return to the initial vertex",[-2,2],[0,1],[-2,-1,0,1,2],[0,.25,.5,.75,1],zlabel);
 curve(p1,Z.map(z=>[z,(1-normal(z))**2]),c.dark,"",false,3);
 for(const [k,col,dash] of [[16,c.light,"4 3"],[64,c.teal,"6 4"],[512,c.orange,""]]){
 const row=data.c4r.find(r=>r.k===k);curve(p1,row.out.map(a=>[a.z,a.return]),col,dash,true,1.7);}
 curve(p1,data.c5r.at(-1).out.map(a=>[a.z,a.return]),c.violet,"2 4",true,1.7);
 legend(p1,[["Gaussian limit",c.dark],["C4, k=16",c.light,"4 3"],["C4, k=64",c.teal,"6 4"],["C4, k=512",c.orange],["C5, k=64",c.violet,"2 4"]],285,20);
 const p2=panel(625,89,445,215,"(b) Distance to the long-time probability",[-2,2],[0,1],[-2,-1,0,1,2],[0,.25,.5,.75,1],zlabel);
 curve(p2,Z.map(z=>[z,1-normal(z)]),c.dark,"",false,3);
 for(const [k,col,dash] of [[8,c.light,"4 3"],[32,c.teal,"6 4"],[64,c.orange,""]])curve(p2,data.full.find(r=>r.k===k).out.map(a=>[a.z,a.tv]),col,dash,true,1.7);
 legend(p2,[["Gaussian limit",c.dark],["C4, k=8",c.light,"4 3"],["C4, k=32",c.teal,"6 4"],["C4, k=64",c.orange]],288,20);
 const p3=panel(70,402,445,215,"(c) Shannon information dimension H/log N",[-2,2],[0,.85],[-2,-1,0,1,2],[0,.2,.4,.6,.8],zlabel);
 curve(p3,Z.map(z=>[z,data.D1inf*normal(z)]),c.dark,"",false,3);
 for(const [k,col,dash] of [[8,c.light,"4 3"],[32,c.teal,"6 4"],[64,c.orange,""]])curve(p3,data.full.find(r=>r.k===k).out.map(a=>[a.z,a.D1]),col,dash,true,1.7);
 legend(p3,[["Gaussian limit",c.dark],["C4, k=8",c.light,"4 3"],["C4, k=32",c.teal,"6 4"],["C4, k=64",c.orange]],10,20);
 const p4=panel(625,402,445,215,"(d) Tunable global coupling at z=0",[0,8],[0,.35],[0,2,4,6,8],[0,.1,.2,.3],"γ = gT  (dimensionless coupling × time)");
 const g=Array.from({length:161},(_,i)=>i/20);
 const f=v=>v===0?1:.5+Math.sin(2*v)/(4*v);
 curve(p4,g.map(a=>[a,.25*f(a)]),c.dark,"",false,2.5);
 curve(p4,g.map(a=>[a,.25*(1-f(a))]),c.orange,"",false,2.5);
 const row=data.coupling.find(r=>r.k===256&&r.odd);
 curve(p4,row.out.map(a=>[a.gamma,a.stay]),c.dark,"5 3",true,1.5);
 curve(p4,row.out.map(a=>[a.gamma,a.transfer]),c.orange,"5 3",true,1.5);
 legend(p4,[["Stay (limit)",c.dark],["Remote (limit)",c.orange],["Both dashed: k=256","gray","5 3"]],265,16);
 txt(W/2,709,"Lines: analytic asymptotic profiles. Markers: actual finite spectral calculations (not fitted curves).",14,"middle");
 txt(W/2,732,"The coupling transfers probability to a distant vertex while preserving the asymptotic entropy profile.",14,"middle");
 out.push('</g></svg>');
 return out.join("\n");
}
fs.writeFileSync(new URL("log-time-crossover.svg",import.meta.url),plot(data));
// Generate exact-data vector figures from the audit log.
// node check.mjs > check.log; node plot.mjs
import fs from "node:fs";
const log=fs.readFileSync(new URL("./check.log",import.meta.url),"utf8");
const figures=JSON.parse(log.split("\n").find(x=>x.startsWith("FIGURE_DATA ")).slice(12));
const types=JSON.parse(log.split("\n").find(x=>x.startsWith("TYPE_DATA ")).slice(10));
function plotPanels(data){
 const W=782,H=822,N=64,L=182,ink="#203041",parts=[],add=s=>parts.push(s),esc=s=>String(s).replaceAll("&","&amp;").replaceAll("<","&lt;");
 const txt=(x,y,s,z=13,ex="")=>add(`<text x="${x}" y="${y}" font-size="${z}" ${ex}>${esc(s)}</text>`);
 add(`<svg xmlns="http://www.w3.org/2000/svg" width="${W}" height="${H}" viewBox="0 0 ${W} ${H}"><rect width="100%" height="100%" fill="#fff"/><g font-family="Arial, Helvetica, sans-serif" fill="${ink}">`);
 txt(W/2,28,"A single global connection can switch uniform mixing",19,'text-anchor="middle" font-weight="bold"');
 txt(W/2,48,"Ordinary, unweighted 64-vertex graphs; actual adjacency and quantum probabilities",13,'text-anchor="middle"');
 const modes=["base","even","odd"],titles=["Original strong cube","Even coupling","Odd coupling"],sub=["26 neighbours","27 neighbours","27 neighbours"];
 function color(t,scale){if(scale==="a")return ["#f1f4f6","#277b86","#ce6b36"][t];if(scale==="i")return t===0?"#33669c":t===1?"#f1f4f6":"#ce6b36";let z=Math.max(-2,Math.min(4.3,Math.log2(t))),c=z<0?[51,103,181]:[177,55,46],v=Math.min(1,Math.abs(z)/(z<0?2:4.3));return "rgb("+c.map(q=>Math.round(250+(q-250)*v)).join(",")+")"}
 function adj(g,mode){if(g===0)return 0;const extra=mode==="even"?63:mode==="odd"?31:-1;if(g===extra)return 2;for(let i=0;i<3;i++)if(((g>>(2*i))&3)===3)return 0;return 1}
 function matrix(x0,y0,mode,scale){const colors=new Map;
  for(let y=0;y<N;y++){let x=0;while(x<N){const get=j=>scale==="a"?adj(j^y,mode):scale==="i"?data[mode+"Clock"][j^y]:data[mode][j^y],v=get(x),c=color(v,scale),start=x++;while(x<N&&color(get(x),scale)===c)x++;
    if(!colors.has(c))colors.set(c,[]);colors.get(c).push(`M${start} ${y}h${x-start}v1h-${x-start}z`);}}
  add(`<g transform="translate(${x0} ${y0}) scale(${L/N})">`);
  for(const [c,p] of colors)add(`<path fill="${c}" d="${p.join("")}"/>`);
  add('</g>');add(`<rect x="${x0}" y="${y0}" width="${L}" height="${L}" fill="none" stroke="#9eacb5" stroke-width=".6"/>`);
 }
 for(let i=0;i<3;i++){const x=118+i*219,ctr=x+L/2;txt(ctr,77,titles[i],15,'text-anchor="middle" font-weight="bold"');txt(ctr,95,sub[i],12,'text-anchor="middle"');
 matrix(x,108,modes[i],"a");matrix(x,323,modes[i],"i");matrix(x,538,modes[i],"c");txt(ctr,305,i===2?"Global shift: 11,11,01":i===1?"Global shift: 11,11,11":"No global shift",12,'text-anchor="middle"');
 txt(ctr,521,i===2?"Fails at every clock":"Exactly uniform",12,`text-anchor="middle" fill="${i===2?"#a53931":"#166b62"}" font-weight="bold"`);
 txt(ctr,737,"Initial vertex",11,'text-anchor="middle"');}
 for(const [y,l1,l2] of [[180,"Adjacency","Ordinary graph"],[395,"Readout","t = π/4"],[610,"Cesàro","Long-time mean"]]){txt(104,y,l1,13,'text-anchor="end" font-weight="bold"');txt(104,y+17,l2,11,'text-anchor="end"');}
 const lab=(x,y,c,t)=>{add(`<rect x="${x}" y="${y-10}" width="13" height="10" fill="${c}" stroke="#b5c0c6" stroke-width=".3"/>`);txt(x+18,y,t,11);};
 lab(118,760,color(1,"a"),"Original edge");lab(238,760,color(2,"a"),"Added edge");
 lab(380,760,color(0,"i"),"0");lab(433,760,color(1,"i"),"1");lab(486,760,color(2,"i"),"2");txt(535,760,"N × instantaneous P",11)
 for(let i=0;i<70;i++)add(`<rect x="${118+i*3.2}" y="780" width="3.2" height="12" fill="${color(Math.pow(2,-2+i*6.3/69),"c")}"/>`);
 txt(118,809,"−2");txt(188,809,"0");txt(338,809,"4.3",'12','text-anchor="end"');txt(360,791,"log₂(N × Cesàro P); row = final vertex",12);
 add("</g></svg>");return parts.join("\n")
}
function plotScale(data){
 const W=1100,H=385,parts=[],add=s=>parts.push(s);
 const txt=(x,y,s,z=14,ex="")=>add(`<text x="${x}" y="${y}" font-size="${z}" ${ex}>${s}</text>`);
 const line=(x,y,a,b,c="#303d49",ex="")=>add(`<line x1="${x}" y1="${y}" x2="${a}" y2="${b}" stroke="${c}" ${ex}/>`);
 add(`<svg xmlns="http://www.w3.org/2000/svg" width="${W}" height="${H}" viewBox="0 0 ${W} ${H}"><rect width="100%" height="100%" fill="white"/><g font-family="Arial, Helvetica, sans-serif" fill="#203041">`);
 txt(W/2,25,"Same asymptotic participation dimensions, different exact mixing",19,'text-anchor="middle" font-weight="bold"');
 const spec=[{title:"(a) Shannon dimension",min:.6,max:.9,val:p=>p.D1,lim:(4*Math.log(2)-1.25*Math.log(3)-.5)/Math.log(4)},{title:"(b) Second-order dimension",min:0,max:.8,val:p=>p.D2,lim:0},{title:"(c) Scaled return probability",min:0,max:2.2,val:(p,k)=>p.ret*Math.sqrt(3*Math.PI*k),lim:1}];
 const modes=[["base","#415a77","Original",""],["even","#00877e","Even global edge","6 4"],["odd","#c56a35","Odd global edge","2 4"]];
 for(let i=0;i<3;i++){const s=spec[i],x=65+354*i,y=68,w=300,h=240,X=k=>x+(Math.log(k)-Math.log(2))/(Math.log(200)-Math.log(2))*w,Y=v=>y+h*(s.max-v)/(s.max-s.min);
 txt(x,52,s.title,15,'font-weight="bold"');
 for(let j=0;j<=4;j++){let v=s.min+(s.max-s.min)*j/4;line(x,Y(v),x+w,Y(v),"#e2e7ec");txt(x-8,Y(v)+5,v.toFixed(2),11,'text-anchor="end"');}
 for(const k of [2,4,8,16,32,64,128,200]){line(X(k),y+h,X(k),y+h+4);txt(X(k),y+h+18,k,10,'text-anchor="middle"')}
 line(x,y,x,y+h);line(x,y+h,x+w,y+h);
 line(x,Y(s.lim),x+w,Y(s.lim),"#8b969e",'stroke-dasharray="3 4"');
 if(i===2){line(x,Y(.5),x+w,Y(.5),"#8b969e",'stroke-dasharray="3 4"');txt(x+w-4,Y(.5)-4,"1/2",11,'text-anchor="end"');}
 if(i===0)txt(x+w-4,Y(s.lim)-5,"0.6487247",11,'text-anchor="end"');
 for(const [m,c,name,dash] of modes){const pts=data.map(o=>[X(o.k),Y(s.val(o[m],o.k))]);add(`<polyline points="${pts.map(p=>p.map(z=>z.toFixed(2)).join(",")).join(" ")}" stroke="${c}" stroke-width="2.3" stroke-dasharray="${dash}" fill="none"/>`);for(const [u,v] of pts)add(`<circle cx="${u}" cy="${v}" r="2.3" fill="${c}"/>`);}
 txt(x+w/2,y+h+36,"Depth k (log scale)",12,'text-anchor="middle"');}
 for(let i=0;i<modes.length;i++){const [m,c,name,dash]=modes[i],x=260+i*205;line(x,365,x+30,365,c,`stroke-width="2.5" stroke-dasharray="${dash}"`);txt(x+40,370,name,12)}
 add("</g></svg>");return parts.join("\n")
}
fs.writeFileSync(new URL("./coupling-probability-panels.svg",import.meta.url),plotPanels(figures));
fs.writeFileSync(new URL("./coupling-scale.svg",import.meta.url),plotScale(types));

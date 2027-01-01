import fs from "node:fs";
const data=JSON.parse(fs.readFileSync(new URL("checks.json",import.meta.url),"utf8"));
function plot(d){
 const W=1120,H=700,C={ink:"#253746",grid:"#e0e8ed",dark:"#193b58",teal:"#128080",orange:"#b96025",violet:"#77569c",light:"#8eaabc"};
 const a=['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 '+W+' '+H+'" width="'+W+'" height="'+H+'">','<rect width="100%" height="100%" fill="white"/>','<g font-family="Georgia, STIXGeneral, serif" fill="'+C.ink+'">'];
 const t=(x,y,s,size=14,anc="start",extra="")=>a.push('<text x="'+x+'" y="'+y+'" font-size="'+size+'" text-anchor="'+anc+'" '+extra+'>'+s+'</text>');
 const l=(x,y,X,Y,c,w=1,dash="")=>a.push('<line x1="'+x+'" y1="'+y+'" x2="'+X+'" y2="'+Y+'" stroke="'+c+'" stroke-width="'+w+'" '+(dash?'stroke-dasharray="'+dash+'"':'')+'/>');
 t(W/2,29,"Phase geometry determines observable information and near-uniform probability",24,"middle",'font-weight="bold"');
 t(W/2,52,"Actual Cesàro probability distributions of strong graph powers • no vertex enumeration",15,"middle");
 function panel(x,y,w,h,title,xrange,yrange,xt,yt,xlabel){
 t(x-3,y-14,title,17,"start",'font-weight="bold"');
 const xx=v=>x+(Math.log2(v)-Math.log2(xrange[0]))*w/(Math.log2(xrange[1])-Math.log2(xrange[0])), yy=v=>y+h-(v-yrange[0])*h/(yrange[1]-yrange[0]);
 for(const v of yt){l(x,yy(v),x+w,yy(v),C.grid);t(x-10,yy(v)+5,Number(v.toFixed(3)).toString(),12,"end");}
 for(const v of xt){l(xx(v),y+h,xx(v),y+h+5,C.ink);t(xx(v),y+h+19,String(v),12,"middle");}
 l(x,y,x,y+h,C.ink);l(x,y+h,x+w,y+h,C.ink);t(x+w/2,y+h+40,xlabel,14,"middle");return {x,y,w,h,xx,yy};
 }
 function curve(p,pts,c,ds="",w=1.8,mark=true){const path=pts.map((r,i)=>(i?"L":"M")+p.xx(r[0]).toFixed(2)+","+p.yy(r[1]).toFixed(2)).join(" ");
 a.push('<path d="'+path+'" fill="none" stroke="'+c+'" stroke-width="'+w+'" '+(ds?'stroke-dasharray="'+ds+'"':'')+'/>\n');
 if(mark)for(const r of pts)a.push('<circle cx="'+p.xx(r[0])+'" cy="'+p.yy(r[1])+'" r="3" fill="white" stroke="'+c+'" stroke-width="1.7"/>');}
 function ref(p,v,c){l(p.x,p.yy(v),p.x+p.w,p.yy(v),c,1.8,"5 4");}
 function leg(p,rows,dx,dy){for(let i=0;i<rows.length;i++){let y=p.y+dy+i*18,x=p.x+dx;l(x,y-4,x+26,y-4,rows[i][1],2,rows[i][2]||"");t(x+32,y,rows[i][0],12);}}
 const diff=(x,key)=>x.slice(1).map((r,i)=>[r.k,(r[key]-x[i][key])/Math.LN2]);
 let p=panel(72,88,440,220,"(a) Ordinary graphs: information gained per doubling",[16,1024],[0,1.15],[16,32,64,128,256,512,1024],[0,.25,.5,.75,1],"Depth k");
 ref(p,.5,C.teal);ref(p,1,C.orange);
 curve(p,diff(d.c4,"quantum"),C.teal,"6 4");curve(p,diff(d.c4,"position"),C.teal);
 curve(p,diff(d.c5,"quantum"),C.orange,"6 4");curve(p,diff(d.c5,"position"),C.orange);
 leg(p,[["C4 position",C.teal],["C4 quantum",C.teal,"6 4"],["C5 position",C.orange],["C5 quantum",C.orange,"6 4"]],255,145);
 p=panel(630,88,440,220,"(b) Hidden phase: rank loss and restoration",[32,2048],[0,.65],[32,64,128,256,512,1024,2048],[0,.15,.25,.35,.5,.65],"Depth k (signed Hamiltonian example)");
 ref(p,.5,C.dark);ref(p,.25,C.orange);
 curve(p,diff(d.signed,"position"),C.orange);curve(p,diff(d.signed,"twoPrep"),C.teal);curve(p,diff(d.signed,"quantum"),C.dark,"6 4");
 leg(p,[["One position preparation",C.orange],["Two preparations",C.teal],["Quantum",C.dark,"6 4"]],180,148);
 p=panel(72,396,440,220,"(c) C4: singular flat phase",[4,1024],[.35,.8],[4,16,64,256,1024],[.4,.5,.6,.7,.8],"Depth k");
 const c4=2/(Math.PI*6**.25);
 ref(p,c4,C.dark);curve(p,d.overlap4.map(r=>[r.k,r.scaled]),C.teal);
 t(p.x+16,p.y+24,"Overlap / (log k / k)¹/⁴",15);t(p.x+p.w-10,p.yy(c4)-8,"Limit "+c4.toFixed(4),14,"end");
 p=panel(630,396,440,220,"(d) C5: four regular flat phases",[4,128],[1.55,2.17],[4,8,16,32,64,128],[1.6,1.8,2,2.15],"Depth k");
 const c5=5*Math.sqrt(5)/(2*Math.PI);
 ref(p,c5,C.dark);curve(p,d.overlap5.map(r=>[r.k,r.scaled]),C.orange);
 t(p.x+20,p.y+22,"Overlap / (log k / k)",15);t(p.x+p.w-8,p.yy(c5)+18,"Limit "+c5.toFixed(4),14,"end");
 t(W/2,683,"Markers: numerical type sums. Horizontal lines: analytic limits. Slopes in nats per natural-log depth.",14,"middle");
 a.push("</g></svg>");return a.join("\n");
}
fs.writeFileSync(new URL("phase-information.svg",import.meta.url),plot(data));
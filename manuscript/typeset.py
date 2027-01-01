from pathlib import Path
import re, subprocess, sys
HERE=Path(__file__).resolve().parent

g='αβγδζηθικλμνξοπρστυφχψωΓΔΘΛΞΠΣΦΨΩ'
greek=dict(zip(g,'alpha beta gamma delta zeta eta theta iota kappa lambda mu nu xi omicron pi rho sigma tau upsilon phi chi psi omega Gamma Delta Theta Lambda Xi Pi Sigma Phi Psi Omega'.split()))
sym={'≥':r'\geq','≤':r'\leq','≠':r'\ne','∈':r'\in','∉':r'\notin','→':r'\to','∞':r'\infty','⊗':r'\otimes','×':r'\times','−':'-','±':r'\pm','≈':r'\approx','∼':r'\sim','√':r'\sqrt{}','∑':r'\sum','∫':r'\int','∏':r'\prod','²':'^{2}','³':'^{3}','⁴':'^{4}','¹':'^{1}','ᵀ':'^{\mathsf T}','₂':'_{2}','₄':'_{4}','₅':'_{5}'}
tok=re.compile(r'[A-Za-z0-9'+g+r'≥≤≠∈∉→∞⊗×−±≈∼√∑∫∏²³⁴¹ᵀ₂₄₅_][A-Za-z0-9'+g+r'≥≤≠∈∉→∞⊗×−±≈∼√∑∫∏²³⁴¹ᵀ₂₄₅_^{}()|+*=/,.\-]*')

explicit={
'1−θᵀΣθ+O(||θ||⁴)':r'1-\theta^\top\Sigma\theta+O(\|\theta\|^4)',
'B=Σ_λ λE_λ':r'B=\sum_\lambda\lambda E_\lambda',
'1−∏_i Q(x_i,x_i)':r'1-\prod_i Q(x_i,x_i)',
'1−∏_iQ(x_i,x_i)':r'1-\prod_i Q(x_i,x_i)',
'∏_i Q(x_i,x_i)':r'\prod_i Q(x_i,x_i)',
'∏_iQ(x_i,x_i)':r'\prod_i Q(x_i,x_i)',
'p_χ=|K_χ(·,x)|²/w':r'p_\chi=|K_\chi(\cdot,x)|^2/w',
'w=Q(x,x)>0':r'w=Q(x,x)>0',
'D_α=lim H_α(P_k)/(k log m)':r'D_\alpha=\lim_{k\to\infty}H_\alpha(P_k)/(k\log m)',
'0<w<1':r'0<w<1',
'D_α=max(0,[α log w+(1−α)max_χH_α(p_χ)]/[(1−α)log m])':r'D_\alpha=\max\{0,[\alpha\log w+(1-\alpha)\max_\chi H_\alpha(p_\chi)]/[(1-\alpha)\log m]\}',
'(1−w^k)^2':r'(1-w^k)^2',
'O(log k)':r'O(\log k)',
'm^{-longest common prefix}':r'm^{-\text{longest common prefix length}}',
'H_1(p)/log m':r'H_1(p)/\log m',
'|p−u|_F²=Σ_i(p_i−u_i)²/u_i':r'|p-u|_F^2=\sum_i(p_i-u_i)^2/u_i',
'M(s)=ν{|p−u|_F≤s}':r'M(s)=\nu\{|p-u|_F\le s\}',
'∫exp(k[D(q||u)−D(q||p)])dν':r'\int \exp\{k[D(q\|u)-D(q\|p)]\}\,d\nu',
'c√(log k/k)':r'c\sqrt{\log k/k}',
'C√(log k/k)':r'C\sqrt{\log k/k}',
"M(C'√(log k/k))+o(M(√(log k/k)))":r"M(C'\sqrt{\log k/k})+o(M(\sqrt{\log k/k}))",
'M(s)∼5√5s²/(4π)':r'M(s)\sim 5\sqrt5\,s^2/(4\pi)',
'M(s)∼5√5 s²/(4π)':r'M(s)\sim 5\sqrt5\,s^2/(4\pi)',
'(θ,−θ)':r'(\theta,-\theta)',
'||H_k||=1':r'\|H_k\|=1',
'ρ=||B||':r'\rho=\|B\|',
'Y=log(ρ/|λ|)':r'Y=\log(\rho/|\lambda|)',
'μ=EY>0':r'\mu=\mathbb E Y>0',
'σ²=VarY>0':r'\sigma^2=\operatorname{Var}Y>0',
'|e−f|≥c(k+2)^{-C}max(|e|,|f|)':r'|e-f|\ge c(k+2)^{-C}\max(|e|,|f|)',
'z=(log T−kμ)/(σ√k)':r'z=(\log T-k\mu)/(\sigma\sqrt{k})',
'μ=3 log3/4':r'\mu=3\log3/4',
'μ=3log3/4':r'\mu=3\log3/4',
'σ=√3log3/4':r'\sigma=\sqrt3\,\log3/4',
'σ=√3 log3/4':r'\sigma=\sqrt3\,\log3/4',
'μ=4 log3/5':r'\mu=4\log3/5',
'μ=4log3/5':r'\mu=4\log3/5',
'σ²=4(log3)²/25+4(logφ)²/5':r'\sigma^2=4(\log3)^2/25+4(\log\phi)^2/5',
'Pr(√η min(Z_1,Z_2)+√(1−η)min(Z_3,Z_4)>z)':r'\Pr\{\sqrt\eta\min(Z_1,Z_2)+\sqrt{1-\eta}\min(Z_3,Z_4)>z\}',
'M_{ef}=√(p_a(e)p_b(f))exp(itef)':r'M_{ef}=\sqrt{p_a(e)p_b(f)}\,\exp(itef)',
"exp(it(e−e')(f−f'))":r"\exp(it(e-e')(f-f'))",
'C_a+C_b−C_a C_b':r'C_a+C_b-C_aC_b',
'C_a+C_b−C_aC_b':r'C_a+C_b-C_aC_b',
'(r/2)log k+O(1)':r'(r/2)\log k+O(1)',
'(r/2)Φ(z)log k':r'(r/2)\Phi(z)\log k',
'(r/2)Φ(z)':r'(r/2)\Phi(z)',
'1/√(3πk)':r'1/\sqrt{3\pi k}',
'(F₂²)^k':r'(\mathbb F_2^2)^k',
'X_k=C4^{⊠k}':r'X_k=C_4^{\boxtimes k}',
'c_+=(11,…,11)':r'c_+=(11,\ldots,11)',
'c_-=(11,…,11,01)':r'c_-=(11,\ldots,11,01)',
'(1/2)(3πk)^{-1/2}':r'\tfrac12(3\pi k)^{-1/2}',
'(3πk)^{-1/2}':r'(3\pi k)^{-1/2}',
'T_k²||[H_k,K_k]||→0':r'T_k^2\|[H_k,K_k]\|\to0',
'θᵀΣθ':r'\theta^\top\Sigma\theta',
'T×Z^r':r'T\times\mathbb Z^r',
'V(G)^N':r'V(G)^{\mathbb N}',
'V uniform on [0,1]':r'V\text{ uniform on }[0,1]',
'α>1':r'\alpha>1','α<1':r'\alpha<1','d>0':r'd>0',
}


# Exact inline formula normalization, shared by both language editions.
explicit.update({
 '0≤a≤1':r'0\le a\le1',
 'f(a)=a':r'f(a)=a',
 'B=I+A':r'B=I+A',
 'A_k=B^{⊗k}−I':r'A_k=B^{\otimes k}-I',
 'ℏ=1':r'\hbar=1',
 'λ_1⋯λ_k':r'\lambda_1\cdots\lambda_k',
 'Q=I−E_0':r'Q=I-E_0',
 'Γ̂':r'\widehat\Gamma',
 'K_χ=Σ_{λ≠0}χ(λ)E_λ':r'K_\chi=\sum_{\lambda\ne0}\chi(\lambda)E_\lambda',
 'Qe_x=e_x':r'Qe_x=e_x',
 'Qe_x≠e_x':r'Qe_x\ne e_x',
 '∫p_χ^{⊗k}dh':r'\int p_\chi^{\otimes k}\,dh',
 'p_χ(y)=|K_χ(y,x)|²':r'p_\chi(y)=|K_\chi(y,x)|^2',
 'I−Q^{⊗k}':r'I-Q^{\otimes k}',
 'K_χ^*K_χ=Q':r'K_\chi^*K_\chi=Q',
 '`log(Σ_y P(y)^α)/(1−α)`':r'\log\bigl(\sum_y P(y)^\alpha\bigr)/(1-\alpha)',
 'log(Σ_y P(y)^α)/(1−α)':r'\log\bigl(\sum_y P(y)^\alpha\bigr)/(1-\alpha)',
 'log(Σ_yP(y)^α)/(1−α)':r'\log\bigl(\sum_y P(y)^\alpha\bigr)/(1-\alpha)',
 'H_1(P)=−Σ_y P(y)log P(y)':r'H_1(P)=-\sum_y P(y)\log P(y)',
 'H_1(P)=−Σ_yP(y)logP(y)':r'H_1(P)=-\sum_y P(y)\log P(y)',
 'TV(P,Q)=½Σ_y|P(y)−Q(y)|':r'\operatorname{TV}(P,Q)=\tfrac12\sum_y |P(y)-Q(y)|',
 '1−TV(P,Q)=Σ_y min(P(y),Q(y))':r'1-\operatorname{TV}(P,Q)=\sum_y\min(P(y),Q(y))',
 '1−TV(P,Q)=Σ_ymin(P(y),Q(y))':r'1-\operatorname{TV}(P,Q)=\sum_y\min(P(y),Q(y))',
 'k log m':r'k\log m','k log4':r'k\log 4','k log k':r'k\log k',
 'H_α/(k log4)':r'H_\alpha/(k\log 4)',
 'H_α(P)':r'H_\alpha(P)',
 'α≠1':r'\alpha\ne1',
 '0<α<1':r'0<\alpha<1',
 'α≥1':r'\alpha\ge1',
 'λ/λ_*':r'\lambda/\lambda_*',
 'a_λ=E_λ(x,x)/w':r'a_\lambda=E_\lambda(x,x)/w',
 'τ=|T|':r'\tau=|T|',
 'k^{-r/2}':r'k^{-r/2}',
 'm^{-ℓ}':r'm^{-\ell}',
 'P_k(y_1,\ldots,y_k)':r'P_k(y_1,\ldots,y_k)',
 'P_k(y_1,…,y_k)':r'P_k(y_1,\ldots,y_k)',
 'H_1(p)/log m':r'H_1(p)/\log m',
 'f(a)≤a':r'f(a)\le a',
 'D_1≈0.648724676827':r'D_1\approx0.648724676827',
 'C_k∼(3πk)^{-1/2}':r'C_k\sim(3\pi k)^{-1/2}',
 'C_k∼1/√(3πk)':r'C_k\sim1/\sqrt{3\pi k}',
 'log₂(N P_k(y|x))':r'\log_2(N P_k(y\mid x))',
 'M(as)/M(s)→a^d':r'M(as)/M(s)\to a^d',
 's→0⁺':r's\to0^+','R_k=∫p^{⊗k}dν':r'R_k=\int p^{\otimes k}\,d\nu',
 'D(q||u)':r'D(q\|u)',
 'M(s)∼2s^{1/2}/(π3^{1/4})':r'M(s)\sim 2s^{1/2}/(\pi 3^{1/4})',
 'θ=±2π/5,±4π/5':r'\theta=\pm2\pi/5,\pm4\pi/5',
 'H_k=(B/ρ)^{⊗k}':r'H_k=(B/\rho)^{\otimes k}',
 'E_0e_x=0':r'E_0e_x=0',
 'E_λ(x,x)':r'E_\lambda(x,x)',
 'exp(−kμ)':r'\exp(-k\mu)',
 'σ√k':r'\sigma\sqrt{k}',
 't=T_kV':r't=T_kV','V uniform on [0,1]':r'V\text{ uniform on }[0,1]',
 'd_tr(ρ,σ)=½||ρ−σ||_1':r'd_{\rm tr}(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1',
 'p=1−Φ(z)':r'p=1-\Phi(z)',
 'pδ_{e_x}+(1−p)ν':r'p\delta_{e_x}+(1-p)\nu',
 'pδ_{x^ℓ}+(1−p)P_ℓ(·|x^ℓ)':r'p\delta_{x^\ell}+(1-p)P_\ell(\cdot\mid x^\ell)',
 'D_1(∞)/2':r'D_1(\infty)/2',
 'D_1(∞)':r'D_1(\infty)',
 'ρ_{k,∞}':r'\rho_{k,\infty}',
 'P_{k,∞}':r'P_{k,\infty}',
 'O(k^{-1/2})':r'O(k^{-1/2})',
 'H/log N':r'H/\log N',
 'φ=(1+√5)/2':r'\phi=(1+\sqrt{5})/2',
 'I(A:B)=S(ρ_A)+S(ρ_B)−S(ρ_AB)':r'I(A:B)=S(\rho_A)+S(\rho_B)-S(\rho_{AB})',
 'a/k→η∈(0,1)':r'a/k\to\eta\in(0,1)',
 '(r/2)Φ(z)log k':r'(r/2)\Phi(z)\log k',
 '(r/2)Φ(z)':r'(r/2)\Phi(z)',
 '(1/2)log k':r'\tfrac12\log k',
 'k^{-1/2}':r'k^{-1/2}','k^{-1}':r'k^{-1}',
 '(1−p)13/128+p(1−p)25/64':r'(1-p)\tfrac{13}{128}+p(1-p)\tfrac{25}{64}',
 'd_av/2':r'd_{\rm av}/2','d_av':r'd_{\rm av}',
 'C4^{⊠3}':r'C_4^{\boxtimes3}',
 'C4':r'C_4','C5':r'C_5',
 'c_+=(11,11,11)':r'c_+=(11,11,11)',
 'c_-=(11,11,01)':r'c_-=(11,11,01)',
 '2k−1':r'2k-1','2k':r'2k',
 '3^k':r'3^k','t=π/4':r't=\pi/4','π/4':r'\pi/4',
 'O(k²(4/5)^k)':r'O(k^2(4/5)^k)',
 'N P_{k,t}(y|x)':r'N P_{k,t}(y\mid x)',
 'log₂(N P_{k,t}(y|x))':r'\log_2(N P_{k,t}(y\mid x))',
 'N=64':r'N=64','k=200':r'k=200','k=256':r'k=256',
 'e_x':r'e_x','m^k':r'm^k','w=1':r'w=1','w<1':r'w<1',
 'f(a)':r'f(a)','M(s)':r'M(s)','gS_c':r'gS_c','γ=gT':r'\gamma=gT',
 'P_{k,T}':r'P_{k,T}','ρ_{k,T}':r'\rho_{k,T}',
 'p_a,p_b':r'p_a,p_b','α=1/2':r'\alpha=1/2',
 'α=1':r'\alpha=1','α=2':r'\alpha=2',
 'z=0':r'z=0','k≥2':r'k\ge2','m≥2':r'm\ge2',
 'a>0':r'a>0','d>0':r'd>0','r=0':r'r=0',
 'r=1':r'r=1','τ=2':r'\tau=2','Σ=3/16':r'\Sigma=3/16',
})
explicit.update({
 'c<√d':r'c<\sqrt d','C>√d':r'C>\sqrt d',"C'>C":r"C'>C",
 '√d':r'\sqrt d','√k':r'\sqrt k','√5':r'\sqrt5','√3':r'\sqrt3',
 'O(k)':r'O(k)','log k':r'\log k','1/2':r'1/2','1/4':r'1/4','3/4':r'3/4',
 'p^2':r'p^2','p²':r'p^2','1−p':r'1-p',
 'C_a+C_b−C_a C_b':r'C_a+C_b-C_a C_b',
 'log T':r'\log T','kμ':r'k\mu','1−p':r'1-p','r/2':r'r/2','k/m':r'k/m',
})
# Match whole literal formulas first. Preserve links, backtick identifiers, and already formatted mathematics.
def fmt(s):
 placeholders={}
 def protect(t):
  label='QQKEEP'+str(len(placeholders))+'QQ'
  placeholders[label]=t
  return label
 # Protect existing Markdown links and inline math delimiters. Math literal backtick in entropy definition is intentional.
 for key,v in sorted(explicit.items(),key=lambda x:-len(x[0])):
  if key.startswith('`') and key in s: s=s.replace(key,protect(r'\('+v+r'\)'))
 s=re.sub(r'!?\[[^\]\n]*\]\([^\n)]*\)|https?://[^\s]+|`[^`\n]+`|\\\([^\n]*?\\\)|\$[^$\n]+\$',lambda m:protect(m.group(0)),s)
 # One-pass replacement avoids modifying expressions introduced by other substitutions.
 pat=re.compile('|'.join(re.escape(k) for k in sorted(explicit,key=len,reverse=True)))
 s=pat.sub(lambda m:protect(r'\('+explicit[m.group(0)]+r'\)'),s)
 def repl(m):
  a=m.group(0)
  if a.startswith('QQKEEP') or not any(c in greek or c in sym or c in '_^' for c in a):return a
  if a.count('{')!=a.count('}') or a.count('(')!=a.count(')'):return a
  trail=''
  while a and a[-1] in '.,-':trail=a[-1]+trail; a=a[:-1]
  if not a:return m.group(0)
  # Greek and relation glyphs translate exactly. Radicals must be normalized by literal mapping.
  if '√' in a: return a
  t=''.join(('\\'+greek[c]+' ') if c in greek and c!='ο' else (sym[c]+' ' if c in sym and sym[c].startswith('\\') and sym[c][-1].isalpha() else sym.get(c,c)) for c in a)
  t=t.replace(r'\Sigma _',r'\sum_').replace(r'\Pi _',r'\prod_')
  t=re.sub(r'_(?!\{)(\\[A-Za-z]+ |[A-Za-z0-9]+)',r'_{\1}',t)
  t=re.sub(r'\^(?!\{)([A-Za-z0-9]+)',r'^{\1}',t)
  if t.count('{')!=t.count('}'): return m.group(0)
  return protect(r'\('+t+r'\)')+trail
 s=tok.sub(repl,s)
 for k,v in reversed(list(placeholders.items())):s=s.replace(k,v)
 return s

def pandoc(s):
 p=subprocess.run(['pandoc','-f','markdown-implicit_figures+tex_math_single_backslash+raw_tex','-t','latex','--wrap=none','--top-level-division=section'],input=s,text=True,capture_output=True,check=True)
 if p.stderr: print(p.stderr,file=sys.stderr)
 return p.stdout

def cites(s):
 # Single-pass numeric citation conversion. Intervals [0,1] are not citations.
 def f(m):
  nums=[]
  for p in m.group(1).split(','):
   ab=re.split('[–-]',p)
   nums.extend(range(int(ab[0]),int(ab[-1])+1))
  if not nums or min(nums)<1 or max(nums)>18:return m.group(0)
  return r'\cite{'+','.join('r'+str(n) for n in nums)+'}'
 return re.sub(r'\[(\d+(?:[,–-]\d+)*)\]',f,s)

def latex_bib(ref):
 out=[r'\begin{thebibliography}{18}\small\raggedright']
 for m in re.finditer(r'^(\d+)\. (.+)$',ref,re.M):
  n,s=m.groups()
  def link(m):
   u=m.group(0); suffix=''
   if u[-1] in '.;':u,suffix=u[:-1],u[-1]
   label=('doi:'+u.split('doi.org/',1)[1] if 'doi.org/' in u else ('arXiv:'+u.split('/abs/',1)[1] if 'arxiv.org/abs/' in u else ('project archive' if 'github.com/' in u else 'source')))
   return '['+label+']('+u+')'+suffix
  s=re.sub(r'https?://[^\s]+',link,s)
  s=pandoc(s).strip()
  out.append(r'\bibitem{r'+n+'} '+s)
 out.append(r'\end{thebibliography}')
 assert len(out)==20,len(out)
 return '\n'.join(out)

def prep(src,lang):
 title,rest=src.split('\n',1);title=title[2:]
 a,b=('## Abstract','## 1. Introduction') if lang=='en' else ('## 摘要','## 1. 引言')
 abstract=rest.split(a,1)[1].split(b,1)[0].strip()
 body=b+rest.split(b,1)[1]
 rh,eh=('## References','## Verification boundary') if lang=='en' else ('## 参考文献','## 形式化认证边界')
 pre,bibRest=body.split(rh,1)
 bib,tail=bibRest.split(eh,1)
 # Figure captions: parse the entire caption from the latest, fully edited source. Use the frozen vector figures.
 fence='\x60'*3
 def figure(m):
  p=Path(m.group(2));caption=m.group(3)+' '+m.group(4)
  caption=re.sub(r'^(?:Fig\.|图)\s+\d+\.\s*','',caption).strip()
  captex=pandoc(fmt(caption)).strip().replace('\n',' ')
  return '\n'+fence+'{=latex}\n'+(r'\begin{center}\begin{minipage}{0.98\linewidth}\centering\makeatletter\def\@captype{figure}\makeatother' if p.stem=='coupling-probability-panels' else r'\begin{figure}[!htbp]\centering')+'\n'+r'\includegraphics[width=0.98\linewidth,height=0.63\textheight,keepaspectratio]{figures/'+p.stem+'-'+lang+'.pdf}\n'+r'\caption{'+captex+'}\n'+r'\label{fig:'+p.stem+'}'+(r'\end{minipage}\end{center}' if p.stem=='coupling-probability-panels' else r'\end{figure}')+'\n'+fence+'\n'
 pre,count=re.subn(r'!\[([^\]]+)\]\(([^)]+)\)\s*\n\*\*((?:Fig\.|图)\s+\d+\.\s*[^*]+)\*\*\s+([^\n]+)',figure,pre)
 assert count==4,count
 def section_head(s):
  s=re.sub(r'^### \d+\.\d+\.\s+','@@SUBSECTION@@ ',s,flags=re.M)
  s=re.sub(r'^## \d+\.\s+','# ',s,flags=re.M)
  s=re.sub(r'^## (.*)$',r'# \1 {-}',s,flags=re.M)
  return s.replace('@@SUBSECTION@@','##')
 pre=section_head(pre)
 tail=section_head(eh+tail)
 def convert(s):
  blocks=re.split(r'(\$\$.*?\$\$|'+fence+'{=latex}.*?'+fence+')',s,flags=re.S)
  for i in range(0,len(blocks),2):
   blocks[i]='\n'.join(fmt(cites(l)) if not l.startswith('#') else l for l in blocks[i].split('\n'))
  return pandoc(''.join(blocks))
 tex=convert(pre)+'\n'+latex_bib(bib)+'\n'+convert(tail)
 header=r'''\usepackage[a4paper,top=21mm,bottom=21mm,left=22.5mm,right=22.5mm]{geometry}
\usepackage{amsmath,amssymb,amsthm,mathtools,booktabs,array,graphicx,xcolor}
\usepackage[hidelinks]{hyperref}
\usepackage{fontspec}
\setmainfont{Noto Serif}
\setsansfont{Noto Sans}
\newcommand{\tightlist}{\setlength{\itemsep}{0pt}\setlength{\parskip}{0pt}}
\providecommand{\pandocbounded}[1]{#1}
\setlength{\parskip}{0.25em}
\setlength{\parindent}{1.25em}
\setlength{\emergencystretch}{4em}
\renewcommand{\topfraction}{0.93}
\renewcommand{\bottomfraction}{0.84}
\renewcommand{\textfraction}{0.07}
\renewcommand{\floatpagefraction}{0.75}
\allowdisplaybreaks[2]
\urlstyle{same}
\makeatletter
\long\def\@makecaption#1#2{\vskip\abovecaptionskip\small #1.\ #2\par\vskip\belowcaptionskip}
\makeatother
'''
 if lang=='zh':header+=r'\setCJKmainfont{Noto Serif CJK SC}'+'\n'+r'\setCJKsansfont{Noto Sans CJK SC}'+'\n'
 pre=(r'\documentclass[11pt,a4paper,UTF8]{ctexart}' if lang=='zh' else r'\documentclass[11pt,a4paper]{article}')+'\n'+header
 pre+=r'\hypersetup{pdfauthor={},pdftitle={'+title+r'}}'+'\n'
 pre+=r'\title{\textbf{'+pandoc(title).strip()+'}}\n\\author{}\n\\date{'+('2027 年 1 月 1 日' if lang=='zh' else '1 January 2027')+'}\n\\begin{document}\n\\maketitle\n\\begin{abstract}\n'+pandoc(fmt(abstract))+'\n\\end{abstract}\n'
 # Fallback uncommon Unicode text glyphs, outside math only. Explicit expressions above should handle nearly all.
 replacements={'−':r'\ensuremath{-}','√':r'\ensuremath{\surd}','∫':r'\ensuremath{\int}','∑':r'\ensuremath{\sum}','⊠':r'\ensuremath{\boxtimes}','ℓ':r'\ensuremath{\ell}','ℏ':r'\ensuremath{\hbar}','⋯':r'\ensuremath{\cdots}','½':r'\ensuremath{\tfrac12}','⁺':r'\ensuremath{^{+}}'}
 for a,b in replacements.items():tex=tex.replace(a,b)
 (HERE/('paper-'+lang+'.tex')).write_text(pre+tex+'\n\\end{document}\n')
if __name__=='__main__':
 for lang,fn in [('en','PAPER.en.md'),('zh','PAPER.zh-CN.md')]:
  prep((HERE/fn).read_text(),lang)

#!/usr/bin/env python3
import os
os.environ.setdefault('MPLCONFIGDIR','/tmp/quantum-entropy-mpl')
import json, numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from scipy.special import ndtr
from scipy.integrate import quad
from scipy.stats import norm
from pathlib import Path

d=json.loads(Path('checks.json').read_text())
plt.rcParams.update({'font.family':'STIXGeneral','mathtext.fontset':'stix',
    'font.size':11,'axes.labelsize':11.5,'axes.titlesize':13,
    'xtick.labelsize':10,'ytick.labelsize':10,'axes.spines.top':False,
    'axes.spines.right':False,'svg.fonttype':'none','pdf.fonttype':42})
ink='#253746'; dark='#173957'; teal='#128082'; orange='#B66025'; violet='#7857A6'; light='#8CA9BE'
fig,ax=plt.subplots(2,3,figsize=(13.4,7.6),layout='constrained')
fig.get_layout_engine().set(rect=(0,.052,1,.948))
fig.suptitle('How quantum entanglement and probability correlations emerge on the same time scale',fontsize=18,fontweight='bold',color=ink)
z=np.linspace(-2,2,241)
def title(a,s):
    a.set_title(s,loc='left',fontweight='bold',color=ink)
    a.grid(axis='y',color='#DFE6EB',linewidth=.7);a.set_axisbelow(True)
def zx(a):a.set_xlabel(r'Scaled log time $z$');a.set_xlim(-2.08,2.08)
a=ax[0,0];title(a,'(a) Pure-state entanglement activation')
a.plot(z,ndtr(z),color=dark,lw=2.5,label=r'Theory $\Phi(z)$')
for row,c in zip(d['samples'],[light,teal,orange,violet]):
    x=np.array([p['z'] for p in row['out']]);y=[p['entropy'] for p in row['out']];err=[p['entropy_sem'] for p in row['out']]
    a.errorbar(x,y,yerr=err,marker='o',ms=3,mfc='white',elinewidth=.7,capsize=1.5,lw=1.05,color=c,label=f"$k={row['k']}$")
zx(a);a.set_ylabel(r'$\mathbb{E}[S_1]/(\frac{1}{2}\log k)$');a.legend(fontsize=9,frameon=False,loc='upper left')
a=ax[0,1];title(a,'(b) Averaged pure-state purity')
def f(z):
    return quad(lambda u:2*norm.pdf(u)*ndtr(-u)*ndtr(u-np.sqrt(2)*z)**2,-10,10,epsabs=1e-9)[0]
a.plot(z,[f(t) for t in z],color=dark,lw=2.5,label='Theory')
for row,c in zip(d['pure'],[light,teal,orange]):
    a.plot([p['z'] for p in row['out']],[p['purity'] for p in row['out']],color=c,lw=1,marker='o',ms=3,mfc='white',label=f"$k={row['k']}$")
row=d['samples'][-1];a.errorbar([p['z'] for p in row['out']],[p['purity'] for p in row['out']],yerr=[p['purity_sem'] for p in row['out']],ls='none',marker='o',ms=3,mfc='white',color=violet,capsize=1.5,label=f"$k={row['k']}$ sampled")
zx(a);a.set_ylim(0,1.025);a.set_ylabel(r'$\mathbb{E}[\mathrm{Tr}\rho_A^2]$');a.legend(fontsize=9,frameon=False,loc='upper right')
a=ax[0,2];title(a,'(c) Rényi scaling at the crossover centre')
vals=[next(p for p in x['out'] if p['z']==0) for x in d['samples']]
xx=[1/np.log(row['k']) for row in d['samples']]
for key,c,limit,lab in [('renyi_half',teal,1,r'$\alpha=1/2$'),('entropy',dark,.5,r'$\alpha=1$'),('renyi_two',orange,0,r'$\alpha=2$')]:
    a.plot(xx,[p[key] for p in vals],'-o',color=c,lw=1.1,ms=4,mfc='white',label=lab)
    a.scatter([0],[limit],marker='D',s=40,color=c,zorder=5)
    a.axhline(limit,ls=':',color=c,alpha=.5)
a.set_xlabel(r'$1/\log k$ (limit at left)');a.set_ylabel(r'$\mathbb{E}[S_\alpha]/(\frac{1}{2}\log k)$');a.set_xlim(-.018,.31);a.set_ylim(-.06,1.34);a.legend(frameon=False,fontsize=10,loc='lower right')
a=ax[1,0]; title(a,'(d) Spectral rank controls long-time purity')
K=np.array([p['k'] for p in d['rank']]);a.loglog(K,[p['C4'] for p in d['rank']],'-o',mfc='white',color=teal,ms=4,lw=1.2,label='C4: exact counts')
a.loglog(K,[p['C5'] for p in d['rank']],'-s',mfc='white',color=orange,ms=4,lw=1.2,label='C5: exact counts')
# balanced cut constants from the rank theorem
a.loglog(K,2/np.sqrt(3*np.pi*K/2),'--',color=teal,lw=1.2,label=r'Rank 1: $k^{-1/2}$')
a.loglog(K,2/(4*np.pi*(K/2)*np.sqrt(4/125)),'--',color=orange,lw=1.2,label=r'Rank 2: $k^{-1}$')
a.set_xlabel(r'Depth $k$');a.set_ylabel('Infinite-time mean purity');a.legend(frameon=False,fontsize=9)
a=ax[1,1];title(a,'(e) Position correlation overshoot')
p=ndtr(-z)
cv=(1-p)*13/128+p*(1-p)*25/64
a.plot(z,cv,color=teal,lw=2.6,label='Analytic covariance')
a.axhline(13/128,ls=':',lw=1.7,color=orange,label='Infinite-time value')
zpk=norm.ppf(.63);peak=.63*(13/128+.37*25/64)
a.scatter([zpk],[peak],color=teal,s=28,zorder=5)
a.annotate(f'{peak:.3f}',(zpk,peak),xytext=(.85,.159),fontsize=10,arrowprops={'arrowstyle':'-','color':ink})
zx(a);a.set_ylim(0,.18);a.set_ylabel('Two-slot return covariance');a.legend(frameon=False,fontsize=9,loc='lower right')
a=ax[1,2];a.axis('off')
a.text(.03,.97,'(f) Averages and single shots differ',transform=a.transAxes,fontweight='bold',fontsize=13,color=ink,va='top')
boxes=[(.72,'Single-shot pure state',r'$S_1 \sim \frac{r}{2}\Phi(z)\log k$',dark),
       (.43,'Long-time mixed state','Fully separable: zero entanglement',teal),
       (.14,'Correlations of the mixed state',r'$I(A:B) \sim \frac{r}{2}\log k$',orange)]
for yc,lab,eq,c in boxes:
    a.add_patch(plt.Rectangle((.035,yc-.095),.93,.22,transform=a.transAxes,facecolor=c,alpha=.08,edgecolor=c,lw=1))
    a.text(.075,yc+.068,lab,transform=a.transAxes,fontweight='bold',fontsize=11.5,color=c,va='center')
    a.text(.075,yc-.018,eq,transform=a.transAxes,fontsize=12,color=ink,va='center')
fig.text(.5,.012,'Solid theoretical curves and diamonds are analytic limits; finite markers are computed, not fitted. C4 panels use balanced cuts. Pure-state samples: mean ± standard error.',ha='center',fontsize=9.5,color=ink)
fig.savefig('entanglement-crossover.svg',bbox_inches='tight',pad_inches=.14)
fig.savefig('entanglement-crossover.png',dpi=180,bbox_inches='tight',pad_inches=.14)

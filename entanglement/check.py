#!/usr/bin/env python3
# Reproducible numerical tests of actual product-Hamiltonian entanglement.
# Exact integer spectral weights; high-precision phases; SVD in Float64.
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
import math, json, random, itertools
from collections import defaultdict
from pathlib import Path
import numpy as np
import mpmath as mp
from scipy.special import ndtr
from scipy.integrate import quad
from scipy.stats import norm

Z=[-2,-1.5,-1,-.5,0,.5,1,1.5,2]
SEED=6170331
def c4counts(l):
    d={}
    for a in range(l+1):
        n=l-a; p=math.comb(l,a)
        for sign in (1,-1):
            count=p*((3**n+sign)//2)
            if count:d[sign*3**a]=count
    assert sum(d.values())==4**l
    return d

def c4collision(l):
    d=c4counts(l)
    return sum(v*v for v in d.values())/16**l

def c5collision(l):
    # Exactly sum the squared trinomial counts via Vandermonde in the other two labels.
    return sum(math.comb(l,b)**2*4**(l-b)*math.comb(2*(l-b),l-b) for b in range(l+1))/25**l

def direct_c5(l):
    d={(b,c):math.comb(l,b)*math.comb(l-b,c)*2**(l-b)
       for b in range(l+1) for c in range(l-b+1)}
    assert sum(d.values())==5**l
    return sum(x*x for x in d.values())/25**l

def gap_counts(l):
    w=c4counts(l); d=defaultdict(int)
    for e,n in w.items():
        for f,m in w.items():d[abs(e-f)]+=n*m
    assert sum(d.values())==16**l
    return d

# Actual analytic averaging of the finite-window purity: sinc of products of gaps.
# Only float evaluation of sinc is used. Values outside [1e-6,1e12] are bounded
# by 2e-13 from 1 or 1e-12 from 0, respectively (using elementary sinc bounds).
def purity_window(k):
    assert k%2==0
    l=k//2; d=gap_counts(l); denom=16**l
    c=d.pop(0)/denom
    # Discard tiny gap weights only to save work; track explicit total bound.
    kept=sorted((math.log(g),w/denom) for g,w in d.items() if w/denom>=1e-20)
    omitted=1-c-sum(w for a,w in kept)
    ls=np.array([a for a,w in kept]); ws=np.array([w for a,w in kept])
    out=[]
    for z in Z:
        logtau=(-.25*k+z*math.sqrt(3*k)/4)*math.log(3)
        val=2*c-c*c
        for i in range(0,len(ls),64):
            e=ls[i:i+64,None]+ls[None,:]+logtau
            v=np.zeros_like(e)
            small=e<math.log(1e-6); mid=(~small)&(e<=math.log(1e12))
            v[small]=1
            x=np.exp(e[mid]);v[mid]=np.sin(x)/x
            val+=float(ws[i:i+64]@v@ws)
        assert -1e-12<=val<=1+1e-10
        out.append(dict(z=z,purity=val))
    return dict(k=k,out=out,omitted=omitted)

def labels(l):
    rows=[]
    for e,w in c4counts(l).items():
        p=w/4**l
        if p<1e-17:continue
        # Recover exact power-of-three label by division.
        q, a=abs(e),0
        while q>1:q//=3;a+=1
        rows.append((a,1 if e>0 else -1,p))
    a,s,p=map(np.array,zip(*rows));assert 1-float(p.sum())<1e-12
    return a.astype(int),s.astype(int),p/p.sum()

def state(k,z,v_num,bits,phase_dps,lab=None):
    a,s,w=labels(k//2) if lab is None else lab
    with mp.workdps(phase_dps):
        v=mp.mpf(v_num)/mp.mpf(2)**bits
        zz=mp.mpf(str(z))
        tau=v*mp.power(3,-mp.mpf(k)/4+zz*mp.sqrt(3*k)/4)
        twopi=2*mp.pi
        th=[float(mp.fmod(tau,twopi))]
        x=mp.fmod(tau,twopi)
        for j in range(2*int(a.max())):
            x=mp.fmod(3*x,twopi);th.append(float(x))
    phases=np.array(th)[a[:,None]+a[None,:]]*(s[:,None]*s[None,:])
    return np.sqrt(w[:,None]*w[None,:])*np.exp(1j*phases)

def metrics(m):
    sv=np.linalg.svd(m,compute_uv=False); q=sv**2
    assert abs(q.sum()-1)<2e-12
    ent=-np.sum(q[q>0]*np.log(q[q>0]));purity=q@q
    return float(ent),float(purity),float(2*np.log(np.sqrt(q).sum())),float(-np.log(purity))

def sample(k,n=40):
    # Generate enough random bits to sample even the fastest relevant phases;
    # compute angles modulo 2π at precision above k*log10(3).
    bits=int(k*math.log2(3))+128
    dps=int(k*math.log10(3))+65
    rng=random.Random(SEED+k)
    nums=[rng.getrandbits(bits) for _ in range(n)]
    lab=labels(k//2);out=[]
    for z in Z:
        vals=np.array([metrics(state(k,z,v,bits,dps,lab)) for v in nums])
        ent=vals[:,0]/(.5*math.log(k)); pur=vals[:,1]
        out.append(dict(z=z,entropy=float(ent.mean()),entropy_sem=float(ent.std(ddof=1)/math.sqrt(n)),
                        purity=float(pur.mean()),purity_sem=float(pur.std(ddof=1)/math.sqrt(n)),
                        renyi_half=float(vals[:,2].mean()/(.5*math.log(k))),renyi_two=float(vals[:,3].mean()/(.5*math.log(k)))))
    return dict(k=k,n=n,out=out,rank=int(len(lab[0])))

def run():
    # Integer four-index test of the factorized mixed difference, and exact long-time purity.
    tests=0
    for a in range(1,5):
        for b in range(1,5):
            d,e=c4counts(a),c4counts(b)
            zero=0
            for r,rp,s,sp in itertools.product(d,d,e,e):
                same=r*s-rp*s+rp*sp-r*sp==0
                assert same==((r==rp) or (s==sp)); tests+=1
                if same:zero+=d[r]*d[rp]*e[s]*e[sp]
            cn=sum(i*i for i in d.values());cm=sum(i*i for i in e.values())
            assert zero==cn*16**b+cm*16**a-cn*cm
    for l in range(1,13): assert c5collision(l)==direct_c5(l)
    # Cross-check exact sampled pure-state purity with explicit reduced density
    # And verify the high-precision modulo angle stabilizes under more precision.
    for k in [8,32,128]:
        dps=int(k*math.log10(3))+65;bits=int(k*math.log2(3))+128
        v=random.Random(k).getrandbits(bits)
        m=state(k,0.5,v,bits,dps);m2=state(k,0.5,v,bits,dps+70)
        assert np.max(np.abs(m-m2))<1e-13
        rho=m@m.conj().T
        assert abs(metrics(m)[1]-np.sum(abs(rho)**2))<1e-12
    print('PASS exact rectangle cancellation checks',tests,flush=True)
    pure=[purity_window(k) for k in [16,64,128]]
    print('PASS spectral finite-window purity',flush=True)
    samples=[sample(k) for k in [32,128,512]]+[sample(1024,24)]
    # Constant finite precision does not imply exact verification of asymptotic limits.
    print('PASS actual high-precision phase / numerical SVD samples',flush=True)
    ranks=[]
    for k in [8,16,32,64,128,256,512,1024]:
        c4,c5=c4collision(k//2),c5collision(k//2)
        ranks.append(dict(k=k,C4=2*c4-c4*c4,C5=2*c5-c5*c5))
    out=dict(Z=Z,exact_checks=tests,pure=pure,samples=samples,rank=ranks,
             note="Sinc and SVD are illustrative finite numerical checks; the proofs are analytic. C5 collision integer count cross-checked for l<=12.")
    Path('checks.json').write_text(json.dumps(out,indent=2))
    for row in samples:
        print('sample',row['k'],row['rank'],next(x for x in row['out'] if x['z']==0))
if __name__=='__main__':run()

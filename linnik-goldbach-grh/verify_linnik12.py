"""Interval certificate for the Fejer-3 Linnik–Goldbach argument."""
from decimal import Decimal as D, ROUND_CEILING, localcontext
from fractions import Fraction as F
from functools import cache
from math import gcd, lcm

from verify_linnik import Interval, iv, PI, LN2, cosine, product, sieve, upper_decimal

H12 = (2**13 - 2) * 2**61 + 4 * 10**18
C = F(101, 800)
FIRST = 71
PURE = 90
TAIL = 120
BITS = 10
DYAD_K = 40
DYAD_M = 32
P0 = Interval("0.6601618158", "0.6601618159")
DISK_A = F(1, 5)
MAJOR_ERROR = D("0.005")
DYAD_ERROR = D("0.006")
MINOR_NORM = 13
SCALE = 1 << 44


def delta(b):
    return 4 / (15 * PI.square() * iv(1 - 1 / b**2).square() * b**5)


def convolution_checks():
    """Same rectangle integration as the 18-power proof, with log N >= 51."""
    a = iv(2).exp()
    drift = iv("1.000001")
    d0 = (2 * PI * iv(1).exp()).ln()
    totals = [iv(0), iv(0)]
    mesh = 128
    for j in range(32 * mesh):
        lo, hi = F(j, mesh), F(j + 1, mesh)
        cos_lo = (cosine((lo+hi)/2) - PI/mesh).lo
        dist = min(abs(lo-1), abs(hi-1)) if not lo <= 1 <= hi else 0
        den = product((4+(2*PI*d).square()).sqrt() for d in (lo,dist,lo+1))
        mass = 4*PI.square()*(a.square()+1-2*a*cos_lo).sqrt()/(den*mesh)
        s = (1+(PI*(drift+hi)).square()).sqrt()
        l = (3*(2*s+1)).ln()
        aa = (F(1,2)+(l-d0)/51)/PI
        bb = iv("0.91")*(F(1,2)+l/51)+iv("13.788")/51
        k = max((aa+bb).hi, (aa*s.sqrt()+bb/s.sqrt()).hi)
        totals[0] += mass*PI.sqrt()*k/2
        totals[1] += mass*PI.sqrt()*(
            ((iv("3.35")+iv("0.63")*hi).sqrt()/PI+iv("0.33")/iv(5).sqrt())
            *(F(1,4)+(52+10*iv(hi)).ln()/51)+iv(7)/(51*iv(5).sqrt())
        )
    extra=F(3,2)*(iv(F(1,32**2))+iv(F(4,3*32))/iv(32).sqrt()+F(1,5*32))
    sm, lg = [(x+extra).hi for x in totals]
    # Minor pole q>Q and q<=Q, respectively. Evaluate the decreasing bounds at log N = 51.
    ell = iv(51)
    pole1 = 2*(1+ell/(2*iv(3).ln())).sqrt()/ell
    pole2 = 2*(1+ell/iv(3).ln()).sqrt()/(PI*ell)
    assert (F(4,3)*(iv(sm)+max(pole1.hi,pole2.hi)+iv("0.031")).square()).hi < MINOR_NORM
    assert lg < D("1.97")
    ed = iv("25.01")*ell.square()*(-ell/2).exp()
    assert (2*((ell/8+iv("1.5"))*ed).sqrt()+ed).hi < MAJOR_ERROR
    print("zero convolution bounds:", upper_decimal(sm), upper_decimal(lg), flush=True)


def round_up(x):
    with localcontext(rounding=ROUND_CEILING):
        return int((x*SCALE).to_integral_value())


def round_down(x):
    return -round_up(x.copy_negate())


@cache
def primes_data():
    fs = sieve(50000)
    ps = [p for p in range(3,50001,2) if fs[p]==[p]]
    order_p = {}
    for p in ps:
        a=p-1
        for r in fs[a]:
            while a%r==0 and pow(2,a//r,p)==1:
                a//=r
        order_p[p]=a
    bprod=iv(product(1+F(1,(p-1)**2) for p in ps))*iv(F(1,49999)).exp()
    prefs=[0]*50001
    data=[]
    for q in range(1,50001):
        f=fs[q]
        prefs[q]=prefs[q-1]
        if q%2 and product(f)==q:
            phi=product(p-1 for p in f)
            prefs[q]+=SCALE//phi**2
            if q<=20000:
                data.append((q,phi,product(p-2 for p in f),lcm(*(order_p[p] for p in f)),f))
    # Integer fixed-point upper bound for the uncomputed part of R0.
    rem = iv("1.93656") - F(sum(SCALE//(g*ep) for _,_,g,ep,_ in data), SCALE)
    assert rem.lo>0
    return data,prefs,bprod,rem


@cache
def bin_arc(q):
    """Return exact fixed-point trig enclosures and reduced half-numerators."""
    trig=[]
    for a in range(q):
        cs, sn = cosine(F(a,q)), cosine(F(a,q)-F(1,4))
        trig.append((round_down(cs.lo),round_up(cs.hi),round_down(sn.lo),round_up(sn.hi)))
    return trig,[a for a in range(1,(q+1)//2) if gcd(a,q)==1]


@cache
def weights(L):
    w=[1,2]+[3]*(L-4)+[2,1]
    C9=[sum(a*b for a,b in zip(w,w[s:])) for s in range(L)]
    V9=[0]*L
    for s in range(1,L):
        V9[s]=sum((w[j]*w[j+s]) << (2*(j+1)) for j in range(L-s))*(2**s-1)**2
    return w,C9,V9


def ramanujan(shift, factors):
    return product(p-1 if pow(2,shift,p)==1 else -1 for p in factors)


def major_bounds(L, q_min, q_max, tail=False):
    data,prefs,bprod,R0=primes_data()
    w,C9,V9=weights(L)
    den=9*(L-2)**2
    loss=(2*PI.square()/3)*C**2
    aR, aLower = 0,0
    tR=0
    counts={}
    gaps={}
    for e in {row[3] for row in data}:
        cnt = F(2*sum(C9[s] for s in range(e,L,e)),den)
        sl = F(2*sum(V9[s] for s in range(e,L,e)),den*2**(2*L))
        counts[e]=(cnt, max(D(0),(iv(cnt)-loss*sl).lo))
    for q,phi,g,e,_ in data:
        cnt,cntlo=counts[e]
        aR+=(SCALE*cnt.numerator+cnt.denominator*g-1)//(cnt.denominator*g)
        # decimal to Fraction is exact
        qt=F(cntlo)/g
        aLower+=SCALE*qt.numerator//qt.denominator
        if tail:
            cnt=F(1,e)
        cutoff=min(50000,q_min//q)
        if cutoff not in gaps:
            gaps[cutoff]=round_up((bprod-F(prefs[cutoff],SCALE)).hi)
        tden=cnt.denominator*phi
        tR+=(gaps[cutoff]*cnt.numerator+tden-1)//tden

    # Fejer weights exceed the triangle of length L-2 only for the last three gaps.
    excess=(8*(iv(L)*LN2/iv(3).ln()).sqrt())/(3*(L-2)**2)
    mainhi=P0*(F(aR,SCALE)+R0+excess)
    mainlo=P0*F(aLower,SCALE)
    dtail=iv(F(tR,SCALE))+(R0+excess)*bprod
    if tail:
        mainhi=iv("1.279")+P0*excess
        # The selected-modulus lower bound below suffices on the tail.
    dhi= (iv(q_max).ln()/2+iv("1.5"))*F(C9[0],den) if not tail else \
        (LN2/8+(iv("1.5")+(iv(F(800,101)).ln()+3*LN2)/8-LN2)/(L-2))
    dlo=(iv(q_min).ln()/2)*F(C9[0],den)
    total2hi = mainhi+dhi+dtail
    total2lo = mainlo+dlo-dtail
    selected2=iv(0)
    selectedP={d:iv(0) for d in (8,9,10)}
    caps=(iv(7)*PI*C/(3*(L-2)))
    m12=F(4,3)*(F(2,3)-2*iv(F(4,3)).ln())
    d2=delta(F(2))
    beta_loss=delta(F(5))*(iv(q_max).ln()/2+iv("1.5")) if not tail else iv(0)
    for q,phi,g,e,fs in data:
        if q>105:
            break
        if tail and e>40:
            continue
        if not tail:
            cr=[ramanujan(s,fs) for s in range(e)]
            z2=F(C9[0],den*phi)+F(2*sum(C9[s]*cr[s%e] for s in range(1,L)),den*phi**2)
            err=F(2*sum(V9[s]*abs(cr[s%e]) for s in range(1,L)),den*phi**2*2**(2*L))
            selected2+=z2-loss*err
        else:
            z2=F(sum(ramanujan(s,fs) for s in range(e)),e*phi**2)
            selected2+=z2-loss*F(7,6*(L-2)*phi)
        if q==1:
            continue
        trig, aa = bin_arc(q)
        coeff={}
        for j,u in enumerate([1]*e if tail else w,1):
            r=pow(2,j,q)
            coeff[r]=coeff.get(r,0)+u
        n=e if tail else 3*(L-2)
        for a in aa:
            re0=re1=im0=im1=0
            for k,b in coeff.items():
                c0,c1,s0,s1=trig[(a*k)%q]
                re0+=b*c0
                re1+=b*c1
                im0+=b*s0
                im1+=b*s1
            re=Interval(iv(F(re0,n*SCALE)).lo,iv(F(re1,n*SCALE)).hi)
            im=Interval(iv(F(im0,n*SCALE)).lo,iv(F(im1,n*SCALE)).hi)
            r0=min(D(1),(re.square()+im.square()).sqrt().hi)
            r1=min(D(1),(F(5,4)*((re-DISK_A).square()+im.square()).sqrt()).hi)
            if tail:
                rest=F(e-1,L-2)
                r0=(iv(r0)+(1-iv(r0))*rest).hi
                r1=(iv(r1)+(1-iv(r1))*rest).hi
            zones=[]
            for j in (1,2):
                a0=min(D(1),(iv(r0)+j*caps).hi)
                a1=min(D(1),(iv(r1)+j*caps*F(5,4)).hi)
                zones.append((round_up(a0),round_up(a1)))
            for d in selectedP:
                (a0,a1),(b0,b1)=zones
                v1=F(a0**(12-d)*a1**d,SCALE**12)
                v2=F(b0**(12-d)*b1**d,SCALE**12)
                selectedP[d]+=F(2,phi**2)*(v1+m12*v2)
        for d in selectedP:
            selectedP[d]+=d2/phi
    # For finite slabs full quadratic lower is preferable; for the tail we only
    # subtract the selected moduli. The selected Fourier mass tail costs <0.001.
    lower2=(total2lo-beta_loss-MAJOR_ERROR).lo if not tail else (selected2-iv("0.001")-MAJOR_ERROR).lo
    return {d:(x+total2hi-selected2+MAJOR_ERROR).hi for d,x in selectedP.items()},lower2


@cache
def sieve_entries(z):
    fs=sieve(z-1)
    data=[]
    for d in range(1,z,2):
        p=fs[d]
        if product(p)==d:
            g=product(r-2 for r in p)
            data.append((d,SCALE//g,(SCALE*d+g-1)//g))
    return data


@cache
def sieve_row(z,s):
    h=(1<<s)-1
    lo=hi=0
    for d,a,b in sieve_entries(z):
        if gcd(h,d)==1:
            lo+=a
            hi+=b
    return lo,hi


def pair_bound(L,nlo,nhi,z):
    assert z**4 <= nlo.lo
    _,C9,_=weights(L)
    main=err=iv(0)
    for s in range(1,L):
        lo,hi=sieve_row(z,s)
        a=F(C9[s],9*(L-2)**2)
        main+=iv(a*SCALE/lo)
        err+=iv(a*F(hi,lo)**2)
    nlog=nhi.ln()
    rr=iv("3.78")*2*iv(z).ln()+10
    return (nlog*(main+F(8,3)*rr*err/nlo.sqrt()+F(C9[0],18*(L-2)**2))+
           F(4*z,3)*nlog.square()/nlo+iv("0.000001")).hi


def tail_pair():
    """Section 2 of linnik-proof.md, with the larger exponent cut here."""
    ell=(iv(F(800,101))*2**TAIL).ln()
    cs=iv("1.279")+P0*(8*(iv(TAIL)*LN2/iv(3).ln()).sqrt())/(3*(TAIL-2)**2)
    term=cs*ell/(iv("1.3197")*F(128,175)*(ell/5-iv("0.16")))
    err=iv("0.419").square()*iv("1.512")*ell.square()*(-ell/10).exp()/12
    return (term+err+F(1,3)*ell.square()*(-4*ell/5).exp()+iv("0.37")).hi


HALF = [(1,0,1),(180,19,181),(84,13,85),(40,9,41),(24,7,25),(35,12,37),
        (4,3,5),(12,35,37),(7,24,25),(0,1,1),(-7,24,25),(-12,35,37),
        (-4,3,5),(-24,7,25),(-1,0,1)]
DIRS=HALF+[(p,-q,r) for p,q,r in HALF[-2:0:-1]]
ALLOC=[350,220,160,80,35,12,3,1,1,1,1,1,2,6,15]
ALLOC+=ALLOC[-2:0:-1]
assert all(p*p+q*q==r*r for p,q,r in DIRS)


def transfer():
    """Outward integer transfer, one value per direction and positive t."""
    n=1<<BITS
    rrun=DYAD_M-BITS+1
    nxt=[(2*j)%n for j in range(n)]
    rows={l:[[] for _ in HALF] for l in range(FIRST,TAIL+1)}
    trig=[(cosine(F(j,n)),cosine(F(j,n)-F(1,4))) for j in range(n+1)]
    extra=PI.square()/(2*n*n)
    ts=["0.8","1","1.1","1.25","1.4","1.55","1.7","1.9","2.2","2.45","2.8",
        "3.1","3.6","4","4.5","5.1","6.4"]

    def back(u,w):
        return [(x*(u[k]+u[k+1])+SCALE-1)//SCALE for x,k in zip(w,nxt)]

    def forward(u,z,o,w,step):
        up=[0]*n
        for j in range(1,n-1):
            term=(u[j]*w[j]+SCALE-1)//SCALE
            k=nxt[j]
            up[k]+=term
            up[k+1]+=term
        zp=[0,up[0]]+[0]*(rrun-1)
        op=[0,up[-1]]+[0]*(rrun-1)
        up[0]=up[-1]=0
        for side,new,j,k in ((z,zp,0,1),(o,op,n-1,n-2)):
            for r in range(1,rrun+1):
                term=(side[r]*w[j]+SCALE-1)//SCALE
                up[k]+=term
                if r+1<rrun or r==rrun or step+2-rrun>DYAD_K:
                    new[min(r+1,rrun)]+=term
        return up,zp,op

    for m,(p,q,r) in enumerate(HALF):
        ends=[((p*x+q*y)/r).hi for x,y in trig]
        coshi=[min(D(1),(iv(max(a,b))+extra).hi) for a,b in zip(ends,ends[1:])]
        for text in ts:
            t=D(text)
            w1,w2,w3=[[round_up(((c*iv(t)*x).exp()/2).hi) for x in coshi]
                       for c in (F(1,3),F(2,3),1)]
            # q=2^k exceptional neighborhoods are excluded only on the first slabs.
            u0=[SCALE//n]*n
            u0[0]=u0[-1]=0
            zz=[0,SCALE//n]+[0]*(rrun-1)
            st=forward(*forward(u0,zz,zz,w1,1),w2,2)
            for l in range(4,PURE):
                if l>4:
                    st=forward(*st,w3,l-2)
                if l>=FIRST:
                    a,z,o=forward(*st,w2,l-1)
                    tot=sum(x*y for x,y in zip(a,w1))+sum(z)*w1[0]+sum(o)*w1[-1]
                    rows[l][m].append((t,iv(F(2*tot,SCALE**2)).ln().hi,None))
            u=back([2*x for x in w1],w2)
            for l in range(4,TAIL+1):
                if l>4:
                    u=back(u,w3)
                if PURE<=l<TAIL:
                    jf=sum(back(back(u,w2),w1))
                    rows[l][m].append((t,iv(F(jf,SCALE*n)).ln().hi,None))
            v=u
            for _ in range(24):
                v=back(v,w3)
                # Only positivity is needed for this comparison.
                mv=max(v)
                v=[max(1,(x*SCALE)//mv) for x in v]
            lam=max(F(x,y) for x,y in zip(back(v,w3),v))
            anchor=max(F(x,y) for x,y in zip(u,v))*F(sum(back(back(v,w2),w1)),SCALE*n)
            rows[TAIL][m].append((t,iv(anchor).ln().hi,iv(lam).ln().hi))
        print("transfer direction",m,flush=True)
    return rows


def polygon(caps):
    pts=[(F(-1),F(-1)),(F(1),F(-1)),(F(1),F(1)),(F(-1),F(1))]
    for (p,q,r),h in zip(DIRS,caps):
        h=min(h, (1-DISK_A)+DISK_A*F(p,r))
        tmp=[]
        for (a,b),(c,d) in zip(pts,pts[1:]+pts[:1]):
            x,y=p*a+q*b-r*h,p*c+q*d-r*h
            if x<=0:
                tmp.append((a,b))
            if x*y<0:
                t=x/(x-y)
                tmp.append((a+t*(c-a),b+t*(d-b)))
        pts=tmp
    return pts


def polygon_bounds(pts):
    """Squared radii at the rational subsegment endpoints, rounded upward."""
    maxr=0
    tops={8:0,9:0,10:0}
    for start,end in zip(pts,pts[1:]+pts[:1]):
        den=lcm(*(x.denominator for x in start+end))
        x,y,a,b=(v.numerator*(den//v.denominator) for v in start+end)
        d12=12*den
        rden=d12*d12
        sden=16*rden
        samples=[]
        for k in range(13):
            xk=(12-k)*x+k*a
            yk=(12-k)*y+k*b
            r=((xk*xk+yk*yk)*SCALE+rden-1)//rden
            s=(((5*xk-d12)**2+25*yk*yk)*SCALE+sden-1)//sden
            samples.append((r,s))
        maxr=max(maxr,samples[0][0],samples[-1][0])
        for (r,s),(u,v) in zip(samples,samples[1:]):
            rr,ss=max(r,u),max(s,v)
            for d in tops:
                tops[d]=max(tops[d],rr**(10-d)*ss**d)
    return min(F(1),F(maxr,SCALE)),{d:iv(min(F(1),F(y,SCALE**10))).sqrt().hi for d,y in tops.items()}


def exceptional_layers(L,rows,nhi,tail):
    b=iv(MINOR_NORM).ln()+nhi.ln()/2+2*nhi.ln().ln()
    g=LN2/2+2*((nhi.ln()+LN2)/nhi.ln()).ln()
    logs=[iv(F(x,sum(ALLOC))).ln() for x in ALLOC]
    prev=[F(0)]*28
    rates=[]
    polygons=[]
    for j in range(52):
        s=F(-43,10)+j*F(6,25)
        rates.append(iv(-s).exp().hi)
        caps=[]
        for m,logw in enumerate(logs):
            vals=[]
            for t,jj,lam in rows[min(m,28-m)]:
                h=((b+s-logw+jj)/(t*(L-2))).hi
                if tail:
                    h=max(h,((g+lam)/t).hi)
                vals.append(h)
            caps.append(max(prev[m],F(min(SCALE,round_up(min(vals))),SCALE)))
        polygons.append(polygon_bounds(polygon(caps)))
        prev=caps
    return polygons+[(F(1),{8:D(1),9:D(1),10:D(1)})],rates


def none_small(d, L, nlog):
    """Absolute cost of the signed terms supported on dyadic total <24."""
    from math import comb
    counts=[0]*12
    counts[0]=1
    ans=F(0)
    for k in range(1,12):
        counts=[sum(counts[j-a] for a in (1,2,4,8) if j>=a) for j in range(12)]
        if k>=12-d:
            ans+=F(comb(d,12-k)*sum(counts),(L-2)**k)*F(5,4)**d*F(1,5)**(12-k)
    return F(4,3)*nlog.square()*ans


def score(L,layers,rates,nlo,nhi,mp,low2,pair,tail):
    c=iv(C) if tail else iv(2**L)/nlo
    logn=nhi.ln()
    extra=iv("0.00001")+(iv(DYAD_ERROR) if L<PURE else 0)
    res=[]
    for d in mp:
        p=12-d
        p1=p+F(5*d,4)
        p2=p*(p-1)+F(5*p*d,2)+F(25*d*(d-1),16)
        shift=PI.square()*c.square()*(p1*F(7,18*(L-2))+p2*F(49,54*(L-2)**2))
        cost=iv(mp[d])+shift+none_small(d,L,logn)+extra
        for j in range(24):
            h=min(D(1),layers[j][1][d])
            # Each E_i is a fixed upper bound, not the exact maximum. A
            # nondecreasing upper envelope is enough for summation by parts.
            es=[D(0)]
            for rad, dd in layers[j+1:]:
                val=(iv(rad)*max(D(0),(iv(dd[d])-h).hi)).hi
                es.append(max(es[-1],val))
            xx=sum(iv(r)*(iv(b)-a) for a,b,r in zip(es,es[1:],rates[j:]))
            res.append(((cost+h*(iv(pair)-low2)+xx).hi,d,h,xx.hi))
    return min(res)


def cells(L):
    a=max(iv(H12).lo,(iv(2**L)/C).lo)
    b=(iv(2**(L+1))/C).hi
    nr=4 if L<=77 else 2 if L<90 else 1
    # Exact Decimal endpoints from a geometric cover; final endpoint is included.
    pts=[a]+[iv(a).lo for _ in range(nr-1)]+[b]
    for j in range(1,nr):
        pts[j]=((iv(a).ln()*F(nr-j,nr)+iv(b).ln()*F(j,nr)).exp()).hi
    return [(iv(lo),iv(hi)) for lo,hi in zip(pts,pts[1:])]


def main():
    assert iv(H12).ln().lo>51
    assert C*H12>2**71
    assert H12>(4*90000)**4
    assert F(H12,2**(DYAD_M+DYAD_K))>F(39,10)
    assert delta(F(5)).hi<D("0.00001")
    assert (iv(120)*43*65**2/2**32+2*delta(F(5))).hi<DYAD_ERROR
    convolution_checks()
    rows=transfer()
    worst=(D(0),FIRST)
    for L in range(FIRST,TAIL+1):
        tail=L==TAIL
        ranges=cells(L) if not tail else [(iv(2**TAIL)/C,iv(2**(TAIL+1))/C)]
        qmin=int((ranges[0][0].sqrt().sqrt()/4).lo)
        qmax=int((ranges[-1][1].sqrt().sqrt()/4).hi)+1
        mp,low2=major_bounds(L,qmin,qmax,tail)
        if tail:
            pair=tail_pair()
        vals=[]
        for a,b in ranges:
            if not tail:
                zz=(26000,32000) if L<=74 else (44000,64000) if L<=79 else (80000,100000)
                pair=min(pair_bound(L,a,b,z) for z in zz)
            polys,rates=exceptional_layers(L,rows[L],b,tail)
            result=score(L,polys,rates,a,b,mp,low2,pair,tail)
            vals.append((result,pair))
        result,pair=max(vals)
        budget,d,h,x=result
        assert budget < 1, (L, result, pair, low2, mp)
        name=f"L >= {L}" if tail else f"L = {L}"
        print(f"{name}: budget <= {upper_decimal(budget)}, d = {d}, "
              f"h <= {upper_decimal(h)}, X <= {upper_decimal(x)}, "
              f"C_pair <= {upper_decimal(pair)}",flush=True)
        if tail:
            print(f"Worst finite budget <= {upper_decimal(worst[0])} at L = {worst[1]}; "
                  f"uniform tail <= {upper_decimal(budget)}",flush=True)
        else:
            worst=max(worst,(budget,L))
    print("All twelve-power budgets verified.")


if __name__=="__main__":
    main()

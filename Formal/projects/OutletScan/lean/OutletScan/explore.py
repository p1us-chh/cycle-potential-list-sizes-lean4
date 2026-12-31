"""Exact complete list recovery from outlet scans with an unknown offset.
Times and error bounds are in units of kappa. Python standard library only.
"""
from fractions import Fraction as F
from itertools import combinations
from math import floor
from random import Random

def loads(n,K):
    for bars in combinations(range(n+K-1),n-1):
        yield tuple(t-s-1 for s,t in zip((-1,)+bars,bars+(n+K-1,)))
def scan(x):
    """O(n) recurrence. The independent double-sum definition is checked below."""
    n=len(x)
    K=sum(x)
    a=F(sum(y*i*(n-i) for i,y in enumerate(x)),2*n)
    b=F(sum(y*(i*(n-i)-((i-1)%n)*(n-((i-1)%n))) for i,y in enumerate(x)),2*n)
    u=[a]
    d=-b
    for i in range(1,n):
        u.append(u[-1]+d)
        d+=x[i]-F(K,n)
    return tuple(u)
def direct(x):
    n=len(x)
    return tuple(F(sum(y*((i-j)%n)*(n-((i-j)%n)) for i,y in enumerate(x)),2*n) for j in range(n))
def fits(x,o,e):
    r=[a-b for a,b in zip(scan(x),o)]
    return max(r)-min(r)<=2*e
def recover(K,o,e):
    """Return all compatible profiles. At most n candidates for e < 1/4.
    Uses O(n^2) rational operations. The cost of exact arithmetic depends on bit size.
    """
    o=tuple(map(F,o))
    n=len(o)
    if not(n>=3 and K>=0 and 0<=e<F(1,4)):raise ValueError("need n>=3, K>=0, 0<=e<1/4")
    seen=set()
    for j in range(n):
        d=[]
        for i in range(n):
            base=F(2*(j-i*K)+(n-1)*K,2*n)
            d.append(base+floor(o[(i+1)%n]-o[i]-base+F(1,2)))
        x=tuple(max(0,floor(F(K,n)+d[i]-d[i-1])) for i in range(n))
        if sum(x)==K and fits(x,o,e):seen.add(x)
    return seen
def brute():
    rng=Random(289)
    count=0
    for n in range(3,11):
        for K in range(0,6 if n<=7 else 4):
            X=list(loads(n,K))
            table={x:direct(x) for x in X}
            for x,r in table.items():assert r==scan(x)
            for e in (F(0),F(1,8),F(1,5),F(2499,10000)):
                for _ in range(4):
                    x=rng.choice(X)
                    r=table[x]
                    z=[y+F(-17,13)+e*rng.choice([-1,1,F(1,3)]) for y in r]
                    ok=set()
                    for v,obs in table.items():
                        d=[a-b for a,b in zip(obs,z)]
                        if max(d)-min(d)<=2*e:ok.add(v)
                    actual=recover(K,z,e)
                    assert x in actual and actual==ok
                    count+=1
    print("Brute force matching tests",count)
    for n in [19,31,64,101]:
        x=tuple(rng.randrange(10**9) for _ in range(n))
        o=[u+F(71,9)+rng.choice([-1,1])*F(1,10) for u in scan(x)]
        assert recover(sum(x),o,F(1,10))=={x}
    print("Additional large-load tests through n=101")
if __name__=='__main__':
    brute()
    z=[0,F(1,5),-F(1,5),-F(1,5),F(1,5)]
    assert len(recover(5,z,F(1,5)))==5
    print("Five compatible profiles at n = 5.")

from itertools import product,combinations_with_replacement
from collections import Counter
def card(m,q,k):return sum((m+1)**(k-1-i//q)*m**(i//q) for i in range(k))
def empirical(h,m,d,N):
    # All nonconstant-height choices up to common shifts, min 0.
    k=len(h)
    return sum(min(u)==0 and max(a*N-b for a,b in zip(u,h))-min(a*N-b for a,b in zip(u,h))<=m*N+N-d for u in product(range(m+2),repeat=k))
def circular_count(h,m,d,N):
    # Anchor the largest discrepancy and break ties by index.
    k=len(h)
    C=0
    for i,x in enumerate(h):
        bad=sum((x==a and j<i) or 0<(x-a)%N<d for j,a in enumerate(h))
        C+=m**bad*(m+1)**(k-1-bad)
    return C
def test():
    for N in range(2,8):
        for d in range(1,N+1):
            for k in range(1,8):
                for m in range(3):
                    q=N//d
                    b=card(m,q,k)
                    for h in combinations_with_replacement(range(N),k):
                        c=circular_count(h,m,d,N)
                        assert c<=b,(m,k,d,N,h,c,b)
                        if N<=5 and k<=4:
                            assert empirical(h,m,d,N)==c,(h,m,k,d,N,c)
                    g=[(i%q)*d for i in range(k)]
                    assert circular_count(g,m,d,N)==b
    print('all translated cube tests passed')
def samples():
    for m,q in [(1,2),(1,3),(1,4),(2,2),(2,3),(3,3)]:
        vals=[card(m,q,k) for k in range(1,13)]
        print(m,q,vals)
if __name__=='__main__':samples();test()

from fractions import Fraction as Q
from itertools import product, combinations_with_replacement

def obstruction(h,m,d,N):
    k=len(h)
    # The cost when a given coordinate is made maximal.
    cost=[2*m+sum((h[i]+N-d-h[j%k])//N for j in (i-1,i+1)) for i in range(k)]
    return cost
def test_thresholds():
    for N in range(2,9):
        for d in range(1,N+1):
            for k in range(2,9):
                q=min(N//d,k)
                for m in [1,2,3]:
                    b=card(m,q,k)
                    threshold=2*m*k+(q if q>1 else 0)
                    grid=sorted((i%q)*d for i in range(k))
                    assert sum(obstruction(grid,m,d,N))==threshold
                    for h in combinations_with_replacement(range(N),k):
                        if circular_count(h,m,d,N)==b:
                            assert sum(obstruction(h,m,d,N))>=threshold
    print('sharp curvature tests passed')
def lift(n,k,m,q):
    h=sorted(i%q for i in range(k))
    w=obstruction(h,m,1,q)
    w[0]+=n-sum(w)
    assert min(w)>=0
    B={0:0}
    slope=0
    for i in range(2*k):
        slope+=w[i%k]
        B[i+1]=B[i]+slope
    slope=0
    for i in range(-1,-2*k-1,-1):
        B[i]=B[i+1]-slope
        slope-=w[i%k]
    def Fn(u):
        return [max(t*s-B[s]-u[s%k] for s in B) for t in range(-1,n+1)]
    def curve(z):
        return tuple(z[i+2]-2*z[i+1]+z[i] for i in range(n))
    def osc(u):return max(u)-min(u)
    def label(x):return sum(i*v for i,v in enumerate(x))%n
    z=Fn([Q(a,q) for a in h])
    sols=set()
    for u in product(range(m+2),repeat=k):
        if min(u) or osc([q*v-a for v,a in zip(u,h)])>m*q+q-1:continue
        F=Fn(u)
        assert osc([u-v for u,v in zip(F,z)])<=Q(m*q+q-1,q)
        x=curve(F)
        assert min(x)>=0 and sum(x)==k
        sols.add(x)
    assert len(sols)==card(m,q,k) and len(set(map(label,sols)))==1
if __name__=='__main__':
    test_thresholds()
    for k in range(2,7):
        for q in range(1,k+1):
            for m in [0,1,2]:
                n=max(3,2*m*k+(q if q>1 else 0))
                lift(n,k,m,q)
    print('sharp primal constructions passed')

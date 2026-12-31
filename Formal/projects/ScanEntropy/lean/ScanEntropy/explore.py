"""Integer checks for the finite-mass endpoint. No floating point comparisons."""
from itertools import combinations_with_replacement, product
from collections import Counter,defaultdict
def loads(n,k):
    for q in combinations_with_replacement(range(n),k):
        b=Counter(q)
        yield tuple(b[i] for i in range(n))
def scan(x):
    n=len(x)
    t=[i*(n-i) for i in range(n)]
    return tuple(sum(x[i]*t[(i-j)%n] for i in range(n)) for j in range(n))
def fits(y,z,n):
    v=[a-b for a,b in zip(y,z)]
    return max(v)-min(v) <= 2*n
def label(x):return sum(i*w for i,w in enumerate(x))%len(x)
def isolated(x):return max(x)<=1 and not any(x[i-1] and x[i] for i in range(len(x)))
def masks(x):
    n=len(x)
    return sum(all(2*b[i]-b[i-1]-b[(i+1)%n]<=x[i] for i in range(n)) for b in product(range(2),repeat=n))-1
def fingerprint():
    row=[]
    for n in range(3,11):
        k=(n+1)//2
        row.append(max(masks(x) for x in loads(n,k)))
    dense=[masks([1]*n) for n in range(3,15)]
    sparse=[masks([1,0]*k) for k in range(2,9)]
    return sparse,row,dense
def test(n,k):
    pts=[(x,label(x),scan(x)) for x in loads(n,k)]
    r=0
    for b,l,z in pts:
        cnt=Counter(m for x,m,y in pts if fits(y,z,n))
        assert max(cnt.values())<=2**k-1
        assert len(cnt)<=8*k+1
        assert sum(cnt.values())<=(8*k+1)*(2**k-1)
        assert cnt[l]==masks(b)
        assert (cnt[l]==2**k-1)==isolated(b)
        r=max(r,sum(cnt.values()))
    print(n,k,len(pts),r,flush=True)
if __name__=='__main__':
    print(fingerprint())
    for n in range(3,9):
        for k in range(1,5):
            test(n,k)


def closed(n,k,m):
    b=Counter(2*m*i for i in range(k))
    v=tuple(b[i] for i in range(n))
    s=scan(v)
    c=0
    for x in loads(n,k):
        if label(x)!=label(v):continue
        w=[q-r for q,r in zip(scan(x),s)]
        if max(w)-min(w)<=2*n*m:c+=1
    return c
if __name__=='__main__':
    for n,k,m in ((8,2,2),(12,3,2),(16,4,2),(17,4,2),(12,2,3),(18,3,3),(24,4,3),(24,3,4),(32,4,4)):
        c=closed(n,k,m)
        print(n,k,m,c)
        assert c==(m+1)**k-m**k
    for m in (2,3,4):
        print([ (m+1)**k-m**k for k in range(1,10)])

# The dual argument is also tested through direct primal enumeration
# with non-scan centers and rational noise, using the scale 2n.
def probes_arbitrary():
    from random import Random
    rng=Random(21)
    for n in range(3,9):
        for k in range(1,5):
            pts=[(label(x),scan(x)) for x in loads(n,k)]
            for t in range(40):
                r=t%4
                x,y=pts[rng.randrange(len(pts))]
                z=[v+rng.randrange(-2*n,2*n+1) for v in y]
                limit=2*n*r if r else 2*n-1
                rows=Counter()
                for a,u in pts:
                    v=[q-p for q,p in zip(u,z)]
                    if max(v)-min(v)<=limit:rows[a]+=1
                cap=(r+1)**k-r**k if r else k
                assert max(rows.values(), default=0)<=cap
                if r and k>=2 and 2*r*k>n:
                    assert max(rows.values(), default=0)<cap
                assert sum(rows.values())<=min(n,8*max(r,1)*k+1)*cap
    print('all integer residual comparisons passed')
if __name__=='__main__':probes_arbitrary()

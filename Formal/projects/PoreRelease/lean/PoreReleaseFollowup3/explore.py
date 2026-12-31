"""Min separation of equal-total outlet mean profiles, scaled by 2*n, a/b=1.
Integer arithmetic. No charge vectors are assumed to have entries in {-1,0,1}."""

from itertools import combinations
def weak_compositions(n,k):
    for b in combinations(range(n+k-1),n-1):
        yield tuple(t-s-1 for s,t in zip((-1,)+b,b+(n+k-1,)))
def probe(c):
    n=len(c)
    return tuple(sum(c[i]*((i-j)%n)*(n-(i-j)%n) for i in range(n)) for j in range(n))
def span(n,k):return n-max(d for d in range(1,min(n,k+1)) if n%d==0)
def brute(n,k):
    obs=[probe(c) for c in weak_compositions(n,k)]
    best=10**10
    for x,y in combinations(obs,2):
        for i in range(n):
            if abs(x[i]-y[i])>=best:break
        else:best=max(abs(a-b) for a,b in zip(x,y))
    assert best==span(n,k),(n,k,best,span(n,k))
    print((n,k),len(obs),best,flush=True)
if __name__=='__main__':
    for n in range(3,13):
        for k in range(1,5 if n<=10 else 4):
            brute(n,k)
    for n in range(3,100):
        for d in range(1,n):
            if n%d:continue
            q=n//d
            x=probe([int(i%q==0) for i in range(n)])
            y=probe([int(i%q==q-1) for i in range(n)])
            assert max(abs(a-b) for a,b in zip(x,y))==n-d
    print("scaled threshold at half load",[span(n,n//2) for n in range(3,22)])
    print("scaled threshold at quarter load",[span(n,n//4) for n in range(4,23)])

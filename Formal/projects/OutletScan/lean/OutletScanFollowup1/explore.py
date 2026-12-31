"""Loss of outlets, with and without knowledge of the common baseline.
All differences are scaled by 2*n/kappa. Use labelled sites."""
from itertools import combinations
def loads(n,K):
    for bars in combinations(range(n+K-1),n-1):
        yield tuple(t-s-1 for s,t in zip((-1,)+bars,bars+(n+K-1,)))
def obs(x):
    n=len(x)
    return tuple(sum(y*((i-j)%n)*(n-((i-j)%n)) for i,y in enumerate(x)) for j in range(n))
def best(n,k):
    table=[obs(x)[1:] for x in loads(n,k)]
    gap=min(max(abs(a-b) for a,b in zip(x,y)) for x,y in combinations(table,2))
    free=len({tuple(a-x[0] for a in x) for x in table})==len(table)
    return gap,free
def witness_two(n,a,b):
    x=[0]*n
    y=[0]*n
    x[a]+=2
    y[b]+=2
    for j in (-1,1):
        x[(b+j)%n]+=1
        y[(a+j)%n]+=1
    P,Q=obs(x),obs(y)
    assert x!=y and all(P[i]==Q[i] for i in range(n) if i not in (a,b))
def check():
    for n in range(3,14):
        for k in range(2,5 if n<=10 else 4):
            assert best(n,k)==(2,False)
    for n in range(3,24):
        for i,j in combinations(range(n),2):witness_two(n,i,j)
    print("Known baseline one-erasure gaps = 2 in units kappa/(2n). Unknown baseline collisions in every case.")
    print("All two-erasure witnesses through n=23 checked")
    print('one-unit, one erasure, exact gaps (ancillary)',[best(n,1)[0] for n in range(3,20)])
if __name__=='__main__':check()



def level(n,d):
    if n==3 or (n==4 and d==2):return 1
    if d==2 or n-d==2:return 3
    return 4
def test():
    cnt=0
    for n in range(3,17):
        for k in range(1,5):
            tab={x:obs(x) for x in loads(n,k)}
            for d in range(1,n):
                known={}
                for x,y in tab.items():
                    key=y[1:d]+y[d+1:]
                    known.setdefault(key,[]).append(x)
                assert (len(known)<len(tab))==(k>=level(n,d)),(n,k,d)
                cnt+=1
            free={}
            for x,y in tab.items():
                z=tuple(a-y[1] for a in y[1:])
                if z in free:
                    u=free[z]
                    f=u[1]-x[1]
                    assert f!=0 and u[-1]-x[-1]==f and x[0]-u[0]==2*f and u[2:-1]==x[2:-1]
                free[z]=x
            assert len(free)==sum(x[0]<=1 for x in tab)
    print("Two missing, exact classes",cnt)
if __name__=="__main__":test()

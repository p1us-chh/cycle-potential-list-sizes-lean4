"""Exact tests for all nonempty masks through n=12 and independent LP comparisons."""
from itertools import combinations
from fractions import Fraction as F
from pathlib import Path
import runpy
from sympy import zeros,ones,Rational as Q

def gaps(n,S):
    return [b-a for a,b in zip(S,S[1:]+(S[0]+n,))]

def test():
    oracle=runpy.run_path(str(Path(__file__).resolve().parents[1]/'OutletDesign'/'explore.py'))
    counter=lp=0
    for n in range(3,13):
        best=[n+1]*(n+1)
        L=zeros(n)
        for i in range(n):
            L[i,i]=2
            L[i,i-1]=L[i,(i+1)%n]=-1
        for m in range(1,n+1):
            for S in combinations(range(n),m):
                D=gaps(n,S)
                d=max(D)
                t=[F(0)]*n
                w=[F(0)]*n
                for i,a in enumerate(S):
                    for h in range(D[i]):
                        t[(a+h)%n]=F(h*(D[i]-h),2*n)
                    w[a]=F(D[i-1]+D[i],2*n)
                assert sum(w)==1 and min(w)>=0
                for i in range(n):
                    assert 2*t[i]-t[i-1]-t[(i+1)%n]==F(1,n)-w[i]
                assert 2*n*max(t)==(d//2)*(d-d//2)
                for b in [d-1,d]:
                    assert all(any((i-h)%n in S for h in range(b)) for i in range(n))==(b>=d)
                best[m]=min(best[m],d)
                counter+=1
                if n<=6:
                    H=oracle['check'](L,set(S),ones(n,1)/n,ones(n,1)/n,Q(7,3),Q(1,17))
                    assert H==max(t)
                    lp+=1
        assert all(best[m]==(n+m-1)//m for m in range(1,n+1))
    print('Nonempty cycle masks',counter)
    print('Additional exact LP checks',lp)

if __name__=='__main__':
    test()

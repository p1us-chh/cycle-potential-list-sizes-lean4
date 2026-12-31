"""Ordered periodic residues. Tests use signed integer arithmetic only."""
from itertools import combinations
from math import gcd
import numpy as np
import z3

def clamped(m):
 # One wave is fixed to zero. A second wave is the unit ramp, with its minimum at 0.
 # For each b the choice of a minimum is immaterial up to the actual row values.
 assert 2<=m<=10000
 a=np.arange(m,dtype=np.int64)
 trial=[]
 for b in range(2,m):
  q=(b*a)%m
  R=np.arange(0,m,gcd(m,b),dtype=np.int64)
  H=(q[None,:]+R[:,None])%m
  D=H-a[None,:]
  for i in np.flatnonzero(np.ptp(D,axis=1)<m):
   trial.append((b,int(R[i]),H[i]))
 def good(j,k):
  b,r,x=trial[j];c,s,y=trial[k]
  return b!=c and int(np.ptp(x-y))<m
 accepted=[]
 for l in range(len({p[0] for p in trial})+1):
  v=[a for a in combinations(range(len(trial)),l) if all(good(j,k) for j,k in combinations(a,2))]
  if not v:break
  accepted.extend(v)
 size=2+len(accepted[-1])
 witness=[(0,0),(1,0)]+[trial[j][:2] for j in accepted[-1]]
 return size,len(trial),len(accepted),witness,[(b,r) for b,r,_ in trial]
def native_size(m):
 return {2:2,5:5,7:4}.get(m,3)
def expected(n):
 return 5 if n%5==0 else 4 if n%7==0 else 3
def fingerprints():
 A=[clamped(m) for m in range(2,31)]
 return [[w[j] for w in A] for j in range(3)]+[[expected(n) for n in range(3,33)]]
def verify_symbols(m):
 # Independently encode arbitrary phase offsets for all trial slopes.
 # Z3 checks cases with four or more jointly compatible signals directly.
 size=native_size(m)
 r=z3.Ints(" ".join("r"+str(i) for i in range(m)))
 use=z3.Bools(" ".join("b"+str(i) for i in range(m)))
 S=z3.SolverFor("QF_LIA");S.add(use[0],use[1],r[0]==0,r[1]==0)
 for j in range(m):S.add(0<=r[j],r[j]<m)
 for j,k in combinations(range(m),2):
  d=z3.Int(f"d{j}_{k}")
  for i in range(m):
   e=(r[j]+i*j)%m-(r[k]+i*k)%m
   S.add(z3.Implies(z3.And(use[j],use[k]),z3.And(d<=e,e<d+m)))
 S.add(z3.Sum([z3.If(u,1,0) for u in use])>=size)
 assert S.check()==z3.sat
 S.add(z3.Sum([z3.If(u,1,0) for u in use])>size)
 assert S.check()==z3.unsat

def checks(max_m=140):
 print('Fingerprints through 30 or 32',fingerprints())
 count=0
 for m in range(2,max_m+1):
  size,q,cc,w,p=clamped(m)
  assert size==native_size(m),(w,m)
  if m>=8:
   assert {j for j,r in p}=={2,m-1}|({(m+1)//2} if m%2 else set())
  if m<=10: print(m,size,w,'third-row choices',p)
  count+=cc
 for m in range(2,12):verify_symbols(m)
 print('Jointly admissible subfamilies with anchored pair:',count,'maximal period tested:',max_m)
 print('Z3 SAT and UNSAT length tests at orders 2..11: 20')
if __name__=='__main__':checks()

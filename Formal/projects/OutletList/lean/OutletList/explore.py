"""Exact end-to-end tests of noisy cyclic outlet scans. All readings use 2*n integer units."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
import networkx as nx
import sympy as sp
import z3

def divisors(n):
 return [m for m in range(2,n+1) if n%m==0]

def options(n,K,e):
 assert 0<=e<F(1,4)
 yield 1,1,0
 for m in divisors(n):
  d=n//m
  if m-1>4*m*e:continue
  if d<=K:yield 2,m,d
  if m>=3 and (1 if m==3 else 2)*d<=K:yield 3,m,(1 if m==3 else 2)*d
  if m==5 and 2*d<=K:yield 5,m,2*d
  if m==7 and 3*d<=K:yield 4,m,3*d

def bound(n,K,e):return max(options(n,K,e))[0]

def compositions(n,K):
 for support in combinations_with_replacement(range(n),K):
  yield tuple(support.count(i) for i in range(n))

def scan(x):
 n=len(x)
 return tuple(sum(x[i]*((i-j)%n)*((j-i)%n) for i in range(n)) for j in range(n))

def graphs(n,K):
 A=list(map(scan,compositions(n,K)))
 G=nx.Graph()
 G.add_nodes_from(range(len(A)))
 bywidth={}
 for (i,x),(j,y) in combinations(enumerate(A),2):
  u=[a-b for a,b in zip(x,y)]
  hi=max(u);lo=min(u)
  if hi-lo<2*n:
   assert hi==-lo>0
   bywidth.setdefault(hi-lo,[]).append((i,j))
 for width in sorted(set(bywidth)|{0,2*n-1}|{2*(m-1)*(n//m) for m in divisors(n)}):
  G.add_edges_from(bywidth.get(width,[]))
  p=max(nx.find_cliques(G),key=len)
  e=F(width,8*n)
  assert len(p)==bound(n,K,e),(n,K,width,len(p),bound(n,K,e))
  # A clique gives an explicit shared datum without offsets.
  for i in range(n):
   readings=[A[j][i] for j in p]
   assert max(readings)-min(readings)<=4*n*e
  yield width,len(p)

def fingerprints():
 tab=[list(graphs(n,2)) for n in range(3,26)]
 return [[r[-1][1] for r in tab],
         [next(w//2 for w,q in r if q>=3) for r in tab],
         [bound(n,n,F(n-1,4*n)) for n in range(3,26)],
         [next(K for K in range(1,n+1) if bound(n,K,F(n-1,4*n))==bound(n,n,F(n-1,4*n))) for n in range(3,26)]]

def witnesses(m,q):
 first=[2*i+1-m for i in range(m)]
 rows=[[0]*m,first]
 if q==2:
  atoms=[m-1]
 elif m==3:
  atoms=[m-1];rows+=[[0,-2,2]]
 elif q==3:
  atoms=[m-1,(m-1)//2]
  rows+=[[4*i+(2-m%2)-(m if i<=(m-1)//2 else 3*m) for i in range(m)]]
 elif m==5:
  atoms=[2,4]
  rows+=[[-4,0,4,-2,2],[0,-4,2,-2,4],[-2,-4,4,2,0]]
 elif m==7:
  atoms=[2,4,6]
  rows+=[[-4,0,4,-6,-2,2,6],[0,-6,2,-4,4,-2,6]]
 else:raise ValueError((m,q))
 loads=[]
 for f in rows:
  D=[f[i-1]+f[(i+1)%m]-2*u for i,u in enumerate(f)]
  assert all(v%(2*m)==0 for v in D)
  x=tuple(atoms.count(i)+v//(2*m) for i,v in enumerate(D))
  assert min(x)>=0
  loads.append(x)
 Z=tuple(min(t)+max(t) for t in zip(*rows))
 assert max(abs(2*a-z) for f in rows for a,z in zip(f,Z))==m-1
 assert len(set(loads))==q
 return loads,Z

def decode(z,n,K,e):
 # Direct literal version of the integer-gradient decoder with exact floor.
 def floor(x):return x.numerator//x.denominator
 found=set()
 for a in range(n):
  u=[]
  for i in range(n):
   b=F(2*a-2*K*i+K*(n-1),2*n)
   u.append(b+floor(z[(i+1)%n]-z[i]-b+F(1,2)))
  x=tuple(max(0,floor(F(K,n)+u[i]-u[i-1])) for i in range(n))
  if sum(x)!=K:continue
  r=[F(j,2*n)-h for j,h in zip(scan(x),z)]
  if max(r)-min(r)<=2*e:found.add(x)
 return found

def test_witness(n,m,q,K):
 d=n//m;e=F(m-1,4*m)
 a,z=witnesses(m,q)
 xs=[tuple(v+(K-sum(x)*d if not j else 0) for j,v in enumerate(x*d)) for x in a]
 assert all(min(x)>=0 and sum(x)==K for x in xs)
 data=[F(u,2*n)+F(v,4*m) for u,v in zip(scan(xs[0]),z*d)]
 for x in xs:
  error=[F(u,2*n)-v for u,v in zip(scan(x),data)]
  assert max(map(abs,error))<=e
 if n<=32:
  got=decode(data,n,K,e)
  assert set(xs)<=got and len(got)<=bound(n,K,e)
 return xs

def symbolic(n):
 # L applied to the unscaled scan is 2(J-nI).
 A=sp.Matrix(n,n,lambda i,j:((i-j)%n)*((j-i)%n))
 L=sp.Matrix(n,n,lambda i,j:2 if i==j else -1 if (i-j)%n in (1,n-1) else 0)
 assert L*A==2*(sp.ones(n)-n*sp.eye(n))

def exact_feasibility(n,K,width):
 # Model the original simultaneous-fit problem with individual real offsets.
 readings=list(map(scan,compositions(n,K)))
 take=[z3.Bool(f't{a}') for a in range(len(readings))]
 z=[z3.Real(f'z{i}') for i in range(n)]
 solver=z3.Solver()
 solver.add(z[0]==0)
 for a,x in enumerate(readings):
  c=z3.Real(f'c{a}')
  for i,b in enumerate(x):
   h=4*b+c-z[i]
   solver.add(z3.Implies(take[a],z3.And(h<=width,-h<=width)))
 l=bound(n,K,F(width,8*n))
 solver.add(z3.PbGe([(t,1) for t in take],l))
 assert solver.check()==z3.sat,(n,K,width,l)
 solver.add(z3.PbGe([(t,1) for t in take],l+1))
 assert solver.check()==z3.unsat,(n,K,width,l)

def validate():
 print("OEIS input rows",fingerprints(),flush=True)
 for n in range(3,19):symbolic(n)
 trials=[]
 for n in range(3,13):
  for K in range(0,5 if n<=10 else 4):
   trials.extend((n,K,w,q) for w,q in graphs(n,K))
 print("Exact graphs across all breakpoints",len(trials),"SymPy Laplacians",16,flush=True)
 total=0
 for n in range(3,61):
  for q,m,k in options(n,n,F(n-1,4*n)):
   if m==1:continue
   for K in [k,n+1]:
    test_witness(n,m,q,K)
    total+=1
  assert bound(n,n,F(n-1,4*n))==(5 if n%5==0 else 4 if n%7==0 else 3)
 print("Simultaneous explicit scan tests (including equality)",total,flush=True)
 smt=[(n,K,w) for n,K,w,q in trials if n<=6 and 1<=K<=2]+[(7,3,12)]
 for n,K,w in smt:exact_feasibility(n,K,w)
 print("Z3 unrestricted rational-offset SAT and UNSAT checks",2*len(smt))
 if __debug__:print("All checks passed.")
 else:raise RuntimeError("Do not disable Python asserts.")
if __name__=='__main__':validate()

def cross_check():
 # Wrong and corrected quantifier scopes are distinguishable at n=3.
 a,b=(0,0,0),(1,1,1)
 assert scan(a)==(0,0,0) and scan(b)==(4,4,4)
 assert sum(a)==0!=sum(b)
 assert not all(v==u for v,u in zip(scan(a),scan(b)))
 # Check mixed masses independently, including empty lists.
 count=0
 for n in range(3,8):
  candidates=[x for k in range(3) for x in compositions(n,k)]
  for K in (0,1,2):
   for A in [()]+[(x,) for x in candidates]+list(combinations(candidates,2)):
    e=F(n-1,4*n)
    data=[scan(x) for x in A]
    good=all(sum(x)==K for x in A)
    for s in zip(*data):
     if max(s)-min(s)>4*n*e:good=False
    if good:
     z=tuple(F(max(s)+min(s),4*n) for s in zip(*data)) if data else (F(0),)*n
     assert set(A)<=decode(z,n,K,e)
    else:
     assert any(sum(x)!=K for x in A) or any(max(u-v for u,v in zip(x,y))-min(u-v for u,v in zip(x,y))>8*n*e for x,y in combinations(data,2))
    count+=1
 print('End-to-end mass constraints, including mixed and empty lists',count,flush=True)
 assert [n for n in range(3,201) if bound(n,n,F(n-1,4*n))==n]==[3,5]
if __name__=='__main__':cross_check()

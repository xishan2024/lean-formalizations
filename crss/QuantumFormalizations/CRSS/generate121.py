"""Reproduce the original (121,41) rational witness and residue coefficients.

Outputs only numerical data, not proofs. Lean independently checks every
certificate entry against the Krawtchouk transform.
"""
from functools import reduce
from math import comb, lcm
from pathlib import Path
from sympy import Matrix
from sympy.polys.matrices import DomainMatrix

n = 121
two = 2**n
T = [[sum((-1)**b*3**(i-b)*comb(j,b)*comb(n-j,i-b)
          for b in range(max(0,i-(n-j)),min(i,j)+1))
      for j in range(n+1)] for i in range(n+1)]
sign = [(-1)**j for j in range(n+1)]
eq = [[int(i==j) for j in range(n+1)] for i in range(45) if i not in [40,41,42,43]]
eq += [T[i] for i in range(45) if i not in [41,42]]
eq += [[v*s for v,s in zip(T[i],sign)] for i in range(45) if i not in [2,4,33,35,41,42,43]]
M = Matrix(eq).to_DM()
R, denom = M.solve_den(Matrix([1]+[0]*n).to_DM())
g = R.to_Matrix()/int(denom)
A = g + 3*Matrix(T)*g/(4*two)
D = reduce(lcm, [v.q for v in A],1)
ints = list(map(int,D*A))
p = [71,1,-3165,64,22947,11744,-44534,-35043,0,0,3890,3207,763]
r = [95,-970,-3841,109837,288726,-115501,-745442,-435166,-74951,0,177401,101153,17356]

def res(c, which):
    if which == 'u':
        coeff = [2**12*x for x in c]
    else:
        coeff = [sum(-x * (1 if which=='v' else (-1)**b) *
                     comb(b,t)*(-1)**t*comb(12-b,j-t)*3**(j-t)
                     for b,x in enumerate(c)
                     for t in range(max(0,j-12+b),min(b,j)+1))
                 for j in range(13)]
    return [sum(x * comb(44+(44-i-j)//2,44) for j,x in enumerate(coeff)
                if 44-i>=j and (44-i-j)%2==0) for i in range(45)]
data = {}
data['primalNumerators'] = ints
for name,c in [('pure',p),('bound',r)]:
    for which in 'uvw':
        data[name+which.upper()] = res(c,which)
    u,v,w = (data[name+which] + [0]*(n+1-45) for which in 'UVW')
    assert all(two*u[j]+sum((v[i]+sign[j]*w[i])*T[i][j] for i in range(n+1))==0 for j in range(n+1))
out = '''import Std

namespace QuantumFormalizations.CRSS

/-! Exact integer data for the original real-dimension counterexample.
    Every residue coefficient is scaled by 2^12; the primal row is scaled by
    primalDenominator. The certificate checks are in OriginalCertificate. -/

'''
out+=f'def primalDenominator : Int := {D}\n\n'
for name, xs in data.items():
    out+=f'def {name} : Array Int := #[\n'
    out+=',\n'.join('  '+', '.join(map(str,xs[i:i+4])) for i in range(0,len(xs),4))
    out+='\n]\n\n'
out+='end QuantumFormalizations.CRSS\n'
Path(__file__).with_name('OriginalData.lean').write_text(out)
print("denominator",D, "U r min",min(data['boundU']))

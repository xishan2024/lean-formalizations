"""Produce exact polynomial identities for d=4 low rows and clear-slack signs."""
from generate_d4 import *
out='''import QuantumFormalizations.CRSS.DistanceFourCubic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0
set_option maxRecDepth 1024

def certMass4 (d : D4Data) : Int := (d.a.map Prod.snd).sum
def certOrdSix4 (n : Nat) (d : D4Data) (j : Nat) : Int :=
  (d.a.map fun (i,m) => m*sixKraw n j i).sum
def certShaSix4 (n : Nat) (d : D4Data) (j : Nat) : Int :=
  (d.a.map fun (i,m) => paritySign i*m*sixKraw n j i).sum

private theorem parity_six4 (i k : Nat) : paritySign (i+6*k) = paritySign i := by
  unfold paritySign
  have hx : (i+6*k)%2=i%2 := by omega
  rw [hx]
private theorem parity_eight4 (i k : Nat) : paritySign (i+8*k) = paritySign i := by
  unfold paritySign
  have hx : (i+8*k)%2=i%2 := by omega
  rw [hx]

theorem d4_symbolic_upper (r k : Nat) (hr : r<8) :
    let n := 512+r+8*k
    let d := d4LargeData r k
    certMass4 d ≤ 13*(n:Int)*d.D := by
  dsimp only
  let t : Int := k
  have ht : 0 ≤ t := by positivity
  apply sub_nonneg.mp
  interval_cases r
'''
for r in range(8):
    n,D,X,U,G,V,H=certs(r); pol=expr(13*n*D-D-sum(U))
    out+=f'''  · have h : 13*((512+{r}+8*k:Nat):Int)*(d4LargeData {r} k).D -
        certMass4 (d4LargeData {r} k) = {pol} := by
      simp [d4LargeData,certMass4,t]
      <;> ring
    rw [h]
    positivity
'''
out+='''
theorem d4_symbolic_ord (r k j : Nat) (hr : r<8) (hj : j<4) :
    let n := 512+r+8*k
    let d := d4LargeData r k
    certOrdSix4 n d j = if j=0 then 6*certMass4 d else 0 := by
  dsimp only
  interval_cases r <;> interval_cases j <;>
    norm_num [d4LargeData,certOrdSix4,certMass4,sixKraw,Nat.cast_add,Nat.cast_mul] <;> ring

theorem d4_symbolic_sh (r k j : Nat) (hr : r<8) (hj : j<4) :
    0≤certShaSix4 (512+r+8*k) (d4LargeData r k) j := by
  let t : Int := k
  have ht : 0 ≤ t := by positivity
  interval_cases r <;> interval_cases j
'''
for r in range(8):
    n,D,X,U,G,V,H=certs(r)
    for j in range(4):
        def pp(x):return [6,6*x,3*(x**2-2*x-3*n),x**3-6*x*x+(14-9*n)*x+12*n][j]
        pol=expr(D*pp(3*n)+sum(par(r,x)*u*pp(x) for x,u in zip(X,U)))
        out+=f'''  · have h : certShaSix4 (512+{r}+8*k) (d4LargeData {r} k) {j} = {pol} := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
'''
out+='''
theorem d4_symbolic_slack (r k j : Nat) (hr : r<8) (hj : j<4) :
    if j=0 then d4CertSlack (512+r+8*k) (d4LargeData r k) (certMass4 (d4LargeData r k)) j=0
    else 0<d4CertSlack (512+r+8*k) (d4LargeData r k) (certMass4 (d4LargeData r k)) j := by
  let t : Int := k
  have ht : 0 ≤ t := by positivity
  interval_cases r <;> interval_cases j
'''
for r in range(8):
    n,D,X,U,G,V,H=certs(r); Q=3*n
    for j in range(4):
        x=Q-4*j
        ps=[6,6*x,3*(x*x-2*x-Q),x**3-6*x*x+(14-3*Q)*x+4*Q]
        pol=expr(D*sum((w-((-1)**j)*h)*p for w,h,p in zip(V,H,ps))-6*(D+sum(U))*V[j])
        out+=f'''  · have h : d4CertSlack (512+{r}+8*k) (d4LargeData {r} k) (certMass4 (d4LargeData {r} k)) {j} =
          {pol} := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
'''
out+='\nend QuantumFormalizations.CRSS\n'
Path(__file__).with_name('DistanceFourSymbolicLow.lean').write_text(out)

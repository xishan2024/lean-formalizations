module

public import QuantumFormalizations.HammingBound.QutritCoreEdgeProduct
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierScalar

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- The four unfiltered scalar coefficients in the physical increment identity. -/
theorem qutrit_core_mult_scalar_scale (n s t c : ℝ) (ht : t≠0) :
    let b := coreMultBase (1/t) ((2*t-s)/t) (c/t) (n/t)
    t^2*b.delta = coreDelta n t s ∧
    t^2*b.a0 = (8/9)*(n-s)*(6*s-7*t) ∧
    t^2*b.am1 = s*(8*n-15*s+7*t+7)/9 ∧
    t^2*b.ap1 = (64/9)*(n-s)*(n-s-1) := by
  simp only [coreMultBase,coreDelta]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp [ht] <;> ring

/-- The s−2 transfer coefficient in the normalization of the multiplier residual. -/
theorem qutrit_core_mult_two_scale (n s t c : ℝ) (ht : t≠0) :
    let b := coreMultBase (1/t) ((2*t-s)/t) (c/t) (n/t)
    let l := (2*t-s-c)/2
    let N := n-s-1
    t^2*b.e = (l+1)*(N-l+1) ∧
    t^4*b.am2 = -(2/9)*(s-c)^2*(n-s)*(n-s+1) := by
  simp only [coreMultBase]
  constructor <;> field_simp [ht] <;> ring

#print axioms qutrit_core_mult_scalar_scale
#print axioms qutrit_core_mult_two_scale
end QuantumFormalizations.HammingBound

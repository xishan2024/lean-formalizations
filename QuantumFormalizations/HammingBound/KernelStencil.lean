module
public import Mathlib.Tactic.Ring

@[expose] public section
namespace HammingKernelStencil

def adj (n : ℤ) (C : ℤ → ℤ) (s : ℤ) : ℤ := s*C (s-1)+7*s*C s+8*(n-s)*C (s+1)

theorem gammaFivePoint (n h c s : ℤ) (C : ℤ → ℤ) :
    c*C s+h*adj n C s-adj n (adj n C) s =
      -s*(s-1)*C (s-2) + s*(h-7*(2*s-1))*C (s-1) +
      (c+7*s*h-8*s*(n-s+1)-49*s^2-8*(n-s)*(s+1))*C s +
      8*(n-s)*(h-7*(2*s+1))*C (s+1) -
      64*(n-s)*(n-s-1)*C (s+2) := by
  simp only [adj, show s-1-1=s-2 by omega, show s-1+1=s by omega,
    show s+1-1=s by omega, show s+1+1=s+2 by omega]
  ring

#print axioms gammaFivePoint
end HammingKernelStencil

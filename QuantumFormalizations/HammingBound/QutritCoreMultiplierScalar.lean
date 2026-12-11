module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

namespace QuantumFormalizations.HammingBound

noncomputable def coreDelta (n t s : ℝ) : ℝ :=
  n*(n+7*t-1)-2*(n-s)*(9*s+n+7*t-1)

/-- The negative coefficient allows C_s to be replaced by I_s in the
upper bound for the filtered core multiplier. -/
theorem coreDelta_negative (n t s : ℝ)
    (ht : 1≤t) (hn : 4*t+1≤n) (hs : 1≤s) (hs' : s≤2*t) :
    coreDelta n t s<0 := by
  let N := 4*t+1
  have hdiff : coreDelta n t s≤coreDelta N t s := by
    have hp := mul_nonneg (sub_nonneg.mpr hn)
      (show 0≤n+N+16*s+7*t-1 by dsimp [N]; linarith)
    apply sub_nonneg.mp
    convert hp using 1 <;> unfold coreDelta <;> ring
  have hL : coreDelta N t 1<0 := by
    have h' := mul_pos (show 0<t by linarith) (show 0<44*t+61 by linarith)
    unfold coreDelta
    dsimp [N]
    nlinarith only [h']
  have hR : coreDelta N t (2*t)<0 := by
    have h' := mul_pos (show 0<t by linarith) (show 0<72*t+47 by linarith)
    unfold coreDelta
    dsimp [N]
    nlinarith only [h']
  have ht' : 0<2*t-1 := by linarith
  have hp : 0≤18*(2*t-1)*(s-1)*(2*t-s) := by
    have hh1 : 0≤s-1 := by linarith
    have hh2 : 0≤2*t-s := by linarith
    positivity
  have hneg : (2*t-s)*coreDelta N t 1+(s-1)*coreDelta N t (2*t)<0 := by
    by_cases h : s=1
    · rw [h,sub_self,zero_mul,add_zero]
      exact mul_neg_of_pos_of_neg ht' hL
    · exact add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) hL.le)
        (mul_neg_of_pos_of_neg (sub_pos.mpr (lt_of_le_of_ne hs (Ne.symm h))) hR)
  have hchord : (2*t-1)*coreDelta N t s =
      (2*t-s)*coreDelta N t 1+(s-1)*coreDelta N t (2*t)-
        18*(2*t-1)*(s-1)*(2*t-s) := by
    unfold coreDelta
    ring
  apply hdiff.trans_lt
  apply neg_of_mul_neg_right _ ht'.le
  rw [hchord]
  linarith only [hneg,hp]

theorem qutrit_core_defect_of_half_gap_multiplier (H V C L gamma : ℝ)
    (hH : 0≤H) (hV : 0≤V) (hgap : 2*V*C≤L^2) (hgamma : gamma≤2*H*C) :
    0≤H*L^2-V*gamma := by
  have h := mul_le_mul_of_nonneg_left hgamma hV
  have hh := mul_le_mul_of_nonneg_left hgap hH
  nlinarith only [h,hh]

#print axioms QuantumFormalizations.HammingBound.coreDelta_negative
#print axioms QuantumFormalizations.HammingBound.qutrit_core_defect_of_half_gap_multiplier
end QuantumFormalizations.HammingBound

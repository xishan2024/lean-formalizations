module

public import QuantumFormalizations.HammingBound.BinaryDecrement
public import QuantumFormalizations.HammingBound.BinaryInitial
public import QuantumFormalizations.HammingBound.BinaryRadiusOne

@[expose] public section

namespace QuantumFormalizations.HammingBound

private theorem step_algebra (E q L Δ C I : ℤ)
    (hL : 0 < L) (hq : q < E) (hE : 0 < E) (hC : 0 ≤ C)
    (hΔ : E*Δ ≤ q*L)
    (hI : q*(2*E-q)*C ≤ E^2*I) :
    0 < L-Δ ∧ (C-I)*L^2 ≤ C*(L-Δ)^2 := by
  have hsum : 0 ≤ (2*E-q)*L-E*Δ := by
    have h := mul_pos (show 0 < E-q by omega) hL
    nlinarith only [h,hΔ]
  have hprod := mul_nonneg (show 0 ≤ q*L-E*Δ by omega) hsum
  have hquad : E^2*(Δ*(2*L-Δ)) ≤ q*(2*E-q)*L^2 := by nlinarith only [hprod]
  have h₁ := mul_le_mul_of_nonneg_right hquad hC
  have h₂ := mul_le_mul_of_nonneg_right hI (sq_nonneg L)
  have hcancel : Δ*(2*L-Δ)*C ≤ I*L^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hE)
    nlinarith only [h₁,h₂]
  have hlpos : 0 < L-Δ := by
    have h := mul_pos (show 0 < E-q by omega) hL
    apply pos_of_mul_pos_right _ hE.le
    nlinarith only [h,hΔ]
  exact ⟨hlpos,by nlinarith only [hcancel]⟩

/-- Cleared-denominator target for the critical-length node--edge charge. -/
def BinaryNodeEdge (t s : ℕ) : Prop :=
  let D := 18*(t:ℤ)-5*(s:ℤ)-1
  let C := overlapAt 2 (6*t-1) s (t:ℤ) (t:ℤ)
  let I := balancedCoefficient 2 (6*t-1) s (t:ℤ) (t:ℤ)
  (4*(t:ℤ))*(2*D-4*(t:ℤ))*C ≤ D^2*I

/-- The binary critical separation step from the exact node--edge charge. -/
theorem binary_critical_step (t s : ℕ)
    (ht : 2≤t) (hs : 2≤s) (hst : s<2*t) (hI : BinaryNodeEdge t s) :
    overlapRatio 2 (6*t-1) (s+1) (t:ℤ) ≤ overlapRatio 2 (6*t-1) s (t:ℤ) := by
  let E := 18*(t:ℤ)-5*(s:ℤ)-1
  let q := 4*(t:ℤ)
  let L := lloydAt 2 (6*t-1) s (t:ℤ)
  let M := krawtchoukAt 2 (6*t-3) (s-1) ((t:ℤ)-1)
  let Δ := 4*M
  let C := overlapAt 2 (6*t-1) s (t:ℤ) (t:ℤ)
  let I := balancedCoefficient 2 (6*t-1) s (t:ℤ) (t:ℤ)
  have hq : q<E := by dsimp [q,E]; omega
  have hE : 0<E := by dsimp [q,E] at *; omega
  have hL : 0<L := lloydAt_binary_pos _ _ _ (by omega) le_rfl (by omega) (by omega)
  have hC : 0≤C := overlapAt_nonneg 2 _ _ _ _
  have hbound := (binary_critical_decrement_bound t s ht hs hst).2
  change E*M ≤ (t:ℤ)*L at hbound
  have hΔ : E*Δ≤q*L := by
    dsimp [Δ,q]
    linarith only [show E*(4*M)=4*(E*M) by ring, show 4*(t:ℤ)*L=4*((t:ℤ)*L) by ring,hbound]
  change q*(2*E-q)*C ≤ E^2*I at hI
  obtain ⟨hnext,hcross⟩ := step_algebra E q L Δ C I hL hq hE hC hΔ hI
  have hLnext : lloydAt 2 (6*t-1) (s+1) (t:ℤ)=L-Δ := by
    have h := lloydAt_separation_diff 2 (6*t-2) s (by omega) (t:ℤ)
    rw [show 6*t-2+1=6*t-1 by omega] at h
    have hshift := lloydAt_shift 2 (6*t-3) (s-1) ((t:ℤ)-1)
    rw [show 6*t-3+1=6*t-2 by omega,show s-1+1=s by omega] at hshift
    rw [hshift] at h
    change _ - L = -4*M at h
    dsimp [Δ]
    linarith only [h]
  have hCnext : overlapAt 2 (6*t-1) (s+1) (t:ℤ) (t:ℤ)=C-I := by
    have h := overlapAt_separation_diff 2 (6*t-1) s (t:ℤ) (t:ℤ) (by omega)
    change C-_ = I at h
    omega
  unfold overlapRatio
  rw [hLnext,hCnext]
  have hLR : 0<(L:ℝ) := by exact_mod_cast hL
  have hNR : 0<((L-Δ:ℤ):ℝ) := by exact_mod_cast hnext
  have hv : 0≤(alignedVolume 2 (6*t-1) (t:ℤ):ℝ) := by
    exact_mod_cast alignedVolume_nonneg 2 (6*t-1) (t:ℤ)
  apply (div_le_div_iff₀ (sq_pos_of_pos hNR) (sq_pos_of_pos hLR)).2
  have hh : ((C-I:ℤ):ℝ)*(L:ℝ)^2≤(C:ℝ)*((L-Δ:ℤ):ℝ)^2 := by exact_mod_cast hcross
  have hmul := mul_le_mul_of_nonneg_left hh hv
  nlinarith only [hmul]

/-- All radius-t Lloyd inequalities follow from the critical node--edge
targets. This is the analytic reduction, not a claim that the targets hold. -/
theorem binary_shells_of_nodeEdge (n t s : ℕ)
    (ht : 2≤t) (hn : 6*t-1≤n) (hs : 1≤s) (hst : s≤2*t)
    (charge : ∀ i : ℕ, 2 ≤ i → i < 2*t → BinaryNodeEdge t i) :
    0<lloydAt 2 n s (t:ℤ) ∧ overlapRatio 2 n s (t:ℤ)≤1 := by
  refine ⟨lloydAt_binary_pos n s t (by omega) hn hs hst,?_⟩
  apply (overlapRatio_binary_from_critical n s t (by omega) hn hs hst).trans
  by_cases h : s=1
  · subst s
    have hh := binary_ratio_sep_one (6*t-2) (t-1) (by omega)
    rw [show 6*t-2+1=6*t-1 by omega,show t-1+1=t by omega] at hh
    exact hh
  · have h₂ : ∀ u : ℕ, 2 ≤ u → u ≤ 2*t →
      overlapRatio 2 (6*t-1) u (t:ℤ) ≤ 1 := by
      intro u hu
      induction u,hu using Nat.le_induction with
      | base =>
        intro _
        have hh := binary_ratio_sep_two (6*t-3) (t-2) (by omega)
        rw [show 6*t-3+2=6*t-1 by omega,show t-2+2=t by omega] at hh
        exact hh
      | succ m hm ih =>
        intro hh
        exact (binary_critical_step t m ht hm (by omega) (charge m hm (by omega))).trans (ih (by omega))
    exact h₂ s (by omega) hst

#print axioms binary_shells_of_nodeEdge
end QuantumFormalizations.HammingBound

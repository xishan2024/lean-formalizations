module

public import QuantumFormalizations.HammingBound.QutritCoreMinusTwoLoad
public import QuantumFormalizations.HammingBound.QutritTailReduction

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

noncomputable def qutritRawA0 (n s t : ℝ) : ℝ := (8/9)*(n-s)*(6*s-7*t)
noncomputable def qutritRawAMinus (n s t : ℝ) : ℝ := s*(8*n-15*s+7*t+7)/9
noncomputable def qutritRawAPlus (n s : ℝ) : ℝ := (64/9)*(n-s)*(n-s-1)

noncomputable def qutritPhysicalLocalResidual (n s t c : ℝ) : ℝ :=
  coreDelta n t s + qutritPhysicalMinusTwo n s t c +
    qutritRawAMinus n s t*(qutritPhysicalPMinus n s t (c-1)+qutritPhysicalPMinus n s t (c+1))+
    qutritRawA0 n s t+
    qutritRawAPlus n s*(qutritPhysicalPPlus n s t (c-1)+qutritPhysicalPPlus n s t (c+1))

private theorem qutrit_increment_overlap_diff (n t j : ℕ) (hn : j<n) :
    qutritRadialOverlap n t (j:ℤ)-qutritRadialOverlap n t ((j:ℤ)+1) =
      (balancedCoefficient 7 n j (t:ℤ) (t:ℤ):ℝ) := by
  unfold qutritRadialOverlap
  rw [if_pos (by omega),if_pos (by omega)]
  rw [show (j:ℤ)+1=((j+1:ℕ):ℤ) by push_cast; rfl]
  simp only [Int.toNat_natCast]
  exact_mod_cast overlapAt_separation_diff 7 n j (t:ℤ) (t:ℤ) hn

private theorem qutrit_radial_overlap_nonneg (n t : ℕ) (j : ℤ) :
    0≤qutritRadialOverlap n t j := by
  unfold qutritRadialOverlap
  split
  · exact_mod_cast overlapAt_nonneg 7 n j.toNat (t:ℤ) (t:ℤ)
  · rfl

/-- Once the certificate proves the local inequalities, sum them over the
actual shell. No additional assumption on overlap or increments is needed. -/
theorem qutrit_core_shell_multiplier_of_local (n s t : ℕ) (hn : 4*t+1≤n)
    (hs : 2≤s) (hr : 1≤2*t-s)
    (hlocal : ∀ c ∈ coreNodeIndices s (2*t-s), qutritPhysicalLocalResidual n s t c≤0) :
    qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ) ≤
      2*qutritFilter n t s*qutritRadialOverlap n t (s:ℤ) := by
  let C := qutritRadialOverlap n t
  let I (j : ℕ) : ℝ := (balancedCoefficient 7 n j (t:ℤ) (t:ℤ):ℝ)
  let V := coreNodeIndices s (2*t-s)
  let D := qutritCoreNodeWeight n s t
  let M (c : ℕ) := qutritPhysicalPMinus n s t ((c:ℝ)-1)+qutritPhysicalPMinus n s t ((c:ℝ)+1)
  let P (c : ℕ) := qutritPhysicalPPlus n s t ((c:ℝ)-1)+qutritPhysicalPPlus n s t ((c:ℝ)+1)
  let K (c : ℕ) := qutritPhysicalMinusTwo n s t c
  let d := coreDelta n t s
  let a := -(s:ℝ)*((s:ℝ)-1)/9
  let m := qutritRawAMinus n s t
  let z := qutritRawA0 n s t
  let p := qutritRawAPlus n s
  have hN : 2*t+2≤n := by omega
  have hS : s≤2*t := by omega
  have h0 : I s=∑ c ∈ V, D c := by
    unfold I V D qutritCoreNodeWeight
    rw [qutrit_increment_parity_sum n s t (by omega) hS]
    push_cast
    rfl
  have hm : I (s-1)=∑ c ∈ V, D c*M c :=
    qutrit_increment_minus_one_all_nodes n s t hN (by omega) hr
  have hp : I (s+1)=∑ c ∈ V, D c*P c :=
    qutrit_increment_plus_one_all_nodes n s t hN (by omega) hr
  have ha : a*I (s-2)≤∑ c ∈ V, D c*K c :=
    qutrit_core_minus_two_load n s t hN hs hS
  have hI : I s≤C (s:ℤ) := by
    have hdiff := qutrit_increment_overlap_diff n t s (by omega)
    have hnonneg := qutrit_radial_overlap_nonneg n t ((s:ℤ)+1)
    change C (s:ℤ)-C ((s:ℤ)+1)=I s at hdiff
    change 0≤C ((s:ℤ)+1) at hnonneg
    linarith
  have hd : d≤0 := (coreDelta_negative n t s (by exact_mod_cast (show 1≤t by omega))
    (by exact_mod_cast hn) (by exact_mod_cast (show 1≤s by omega)) (by exact_mod_cast hS)).le
  have hC := mul_le_mul_of_nonpos_left hI hd
  have hΓ : qutritFiltered n t C (s:ℤ)-2*qutritFilter n t s*C (s:ℤ) =
      d*C (s:ℤ)+a*I (s-2)+m*I (s-1)+z*I s+p*I (s+1) := by
    have eq0 := qutrit_increment_overlap_diff n t s (by omega)
    have eqm1 := qutrit_increment_overlap_diff n t (s-1) (by omega)
    have eqm2 := qutrit_increment_overlap_diff n t (s-2) (by omega)
    have eqp1 := qutrit_increment_overlap_diff n t (s+1) (by omega)
    rw [show ((s-1:ℕ):ℤ)=(s:ℤ)-1 by omega,show (s:ℤ)-1+1=s by omega] at eqm1
    rw [show ((s-2:ℕ):ℤ)=(s:ℤ)-2 by omega,show (s:ℤ)-2+1=(s:ℤ)-1 by omega] at eqm2
    push_cast at eqp1
    rw [show (s:ℤ)+1+1=(s:ℤ)+2 by omega] at eqp1
    rw [qutrit_filtered_in_increments]
    push_cast
    change C (s:ℤ)-C ((s:ℤ)+1)=I s at eq0
    change C ((s:ℤ)-1)-C (s:ℤ)=I (s-1) at eqm1
    change C ((s:ℤ)-2)-C ((s:ℤ)-1)=I (s-2) at eqm2
    change C ((s:ℤ)+1)-C ((s:ℤ)+2)=I (s+1) at eqp1
    rw [eq0,eqm1,eqm2,eqp1]
    dsimp only [d,a,m,z,p,coreDelta,qutritFilter,qutritRawAMinus,qutritRawA0,qutritRawAPlus]
    ring
  have hsum : d*(∑ c ∈ V,D c)+(∑ c ∈ V,D c*K c)+
      m*(∑ c ∈ V,D c*M c)+z*(∑ c ∈ V,D c)+p*(∑ c ∈ V,D c*P c) =
      ∑ c ∈ V,D c*qutritPhysicalLocalResidual n s t c := by
    simp only [Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c hc
    dsimp [d,K,m,M,z,p,P,qutritPhysicalLocalResidual]
    ring
  have hnon : (∑ c ∈ V,D c*qutritPhysicalLocalResidual n s t c)≤0 :=
    Finset.sum_nonpos (fun c hc => mul_nonpos_of_nonneg_of_nonpos
      (qutrit_core_node_weight_nonneg n s t c) (hlocal c hc))
  rw [h0] at hC
  rw [hm,hp,h0] at hΓ
  change qutritFiltered n t C (s:ℤ) ≤ 2*qutritFilter n t s*C (s:ℤ)
  linarith only [hΓ,hC,ha,hsum,hnon]

#print axioms qutrit_core_shell_multiplier_of_local
end QuantumFormalizations.HammingBound

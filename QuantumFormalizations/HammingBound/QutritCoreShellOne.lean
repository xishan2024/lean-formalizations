module

public import QuantumFormalizations.HammingBound.QutritCoreResidualBridge
public import QuantumFormalizations.HammingBound.QutritMultiplierSOne

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

private theorem qutrit_sone_overlap_diff (n t j : ℕ) (hj : j<n) :
    qutritRadialOverlap n t (j:ℤ)-qutritRadialOverlap n t ((j:ℤ)+1) =
      (balancedCoefficient 7 n j (t:ℤ) (t:ℤ):ℝ) := by
  unfold qutritRadialOverlap
  rw [if_pos (by omega),if_pos (by omega)]
  rw [show (j:ℤ)+1=((j+1:ℕ):ℤ) by push_cast; rfl]
  simp only [Int.toNat_natCast]
  exact_mod_cast overlapAt_separation_diff 7 n j (t:ℤ) (t:ℤ) hj

/-- The singleton first core shell: its s−2 multiplier vanishes. -/
theorem qutrit_core_shell_one_multiplier (n t : ℕ)
    (ht : 100≤t) (hlo : 72*t≤17*n) (hhi : 84*n≤373*t+84) :
    qutritFiltered n t (qutritRadialOverlap n t) 1 ≤
      2*qutritFilter n t 1*qutritRadialOverlap n t 1 := by
  let C := qutritRadialOverlap n t
  let I (j : ℕ) : ℝ := (balancedCoefficient 7 n j (t:ℤ) (t:ℤ):ℝ)
  let D := qutritCoreNodeWeight n 1 t 1
  let d := coreDelta n t 1
  let m := qutritRawAMinus n 1 t
  let z := qutritRawA0 n 1 t
  let p := qutritRawAPlus n 1
  let M := qutritPhysicalPMinus n 1 t 0+qutritPhysicalPMinus n 1 t 2
  let P := qutritPhysicalPPlus n 1 t 0+qutritPhysicalPPlus n 1 t 2
  have hN : 2*t+2≤n := by omega
  have hr : 1≤2*t-1 := by omega
  have hV : coreNodeIndices 1 (2*t-1) = {1} := by
    ext c
    simp only [coreNodeIndices,Finset.mem_filter,Finset.mem_range,Finset.mem_singleton]
    omega
  have hI1 : I 1 = D := by
    unfold I D qutritCoreNodeWeight
    rw [qutrit_increment_parity_sum n 1 t (by omega) (by omega),hV,Finset.sum_singleton]
  have hI0 : I 0=D*M := by
    have h := qutrit_increment_minus_one_all_nodes n 1 t hN le_rfl hr
    rw [hV,Finset.sum_singleton] at h
    convert h using 1 <;> norm_num [I,D,M]
  have hI2 : I 2=D*P := by
    have h := qutrit_increment_plus_one_all_nodes n 1 t hN le_rfl hr
    rw [hV,Finset.sum_singleton] at h
    convert h using 1 <;> norm_num [I,D,P]
  have hD : 0≤D := qutrit_core_node_weight_nonneg n 1 t 1
  have hC2 : 0≤C 2 := by
    unfold C qutritRadialOverlap
    split
    · exact_mod_cast overlapAt_nonneg 7 n (Int.toNat 2) (t:ℤ) (t:ℤ)
    · rfl
  have hdiff : C 1-C 2=I 1 := by
    have h := qutrit_sone_overlap_diff n t 1 (by omega)
    norm_num at h
    exact h
  have hCD : D≤C 1 := by linarith
  have hd : d≤0 := (coreDelta_negative n t 1
    (by exact_mod_cast (show 1≤t by omega)) (by exact_mod_cast (show 4*t+1≤n by omega))
    le_rfl (by exact_mod_cast (show 1≤2*t by omega))).le
  have hδ := mul_le_mul_of_nonpos_left hCD hd
  have htR : (100:ℝ)≤t := by exact_mod_cast ht
  have ht0 : (0:ℝ)<t := by linarith
  have hloR : (72:ℝ)*t≤17*(n:ℝ) := by exact_mod_cast hlo
  have hhiR : (84:ℝ)*n≤373*(t:ℝ)+84 := by exact_mod_cast hhi
  have hl : (72/17:ℝ)*t≤n := by linarith
  have hupper : (n:ℝ)/t≤373/84+1/t := by
    apply (div_le_iff₀ ht0).2
    have he : (373/84+1/(t:ℝ))*t=(373/84:ℝ)*t+1 := by
      rw [add_mul,div_mul_cancel₀ _ ht0.ne']
    rw [he]
    linarith
  have hL := qutrit_core_local_residual_scale (n:ℝ) 1 t 1 htR (by linarith) (by norm_num) hl
      (Or.inr ⟨le_rfl,by linarith,le_rfl⟩)
  have hU := coreMultiplier_sone_residual (1/(t:ℝ)) ((n:ℝ)/t)
    (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) htR) ((le_div_iff₀ ht0).2 hl) hupper
  have hU' : coreMultiplierResidual (1/(t:ℝ)) ((2*(t:ℝ)-1)/(t:ℝ))
      (1/(t:ℝ)) ((n:ℝ)/t)≤0 := by
    rw [show (2*(t:ℝ)-1)/(t:ℝ)=2-1/(t:ℝ) by field_simp [ht0.ne'] <;> ring]
    exact hU
  have hLocal : qutritPhysicalLocalResidual n 1 t 1≤0 := by
    rw [←hL]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hU'
  have hK : qutritPhysicalMinusTwo (n:ℝ) 1 t 1=0 := by simp [qutritPhysicalMinusTwo]
  have hSum : d*D+m*I 0+z*I 1+p*I 2≤0 := by
    rw [hI0,hI1,hI2]
    have hh := mul_nonpos_of_nonneg_of_nonpos hD hLocal
    rw [qutritPhysicalLocalResidual,hK] at hh
    change D*(d+0+m*(qutritPhysicalPMinus n 1 t ((1:ℝ)-1)+qutritPhysicalPMinus n 1 t (1+1))
      +z+p*(qutritPhysicalPPlus n 1 t ((1:ℝ)-1)+qutritPhysicalPPlus n 1 t (1+1)))≤0 at hh
    norm_num at hh
    dsimp [M,P]
    nlinarith only [hh]
  have hΓ : qutritFiltered n t C 1-2*qutritFilter n t 1*C 1 =
      d*C 1+m*I 0+z*I 1+p*I 2 := by
    have e0 := qutrit_sone_overlap_diff n t 0 (by omega)
    have e1 := qutrit_sone_overlap_diff n t 1 (by omega)
    have e2 := qutrit_sone_overlap_diff n t 2 (by omega)
    norm_num at e0 e1 e2
    change C 0-C 1=I 0 at e0
    change C 1-C 2=I 1 at e1
    change C 2-C 3=I 2 at e2
    rw [qutrit_filtered_in_increments]
    norm_num
    rw [e0,e1,e2]
    dsimp [d,m,z,p,coreDelta,qutritFilter,qutritRawAMinus,qutritRawA0,qutritRawAPlus]
    ring
  change qutritFiltered n t C 1≤2*qutritFilter n t 1*C 1
  linarith only [hΓ,hSum,hδ]

#print axioms qutrit_core_shell_one_multiplier
end QuantumFormalizations.HammingBound

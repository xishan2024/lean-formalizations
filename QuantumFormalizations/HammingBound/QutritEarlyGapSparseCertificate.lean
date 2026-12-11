module
public import QuantumFormalizations.HammingBound.QutritEarlyGapChecks
public import QuantumFormalizations.HammingBound.QutritEarlyGapRingIdentity
@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
theorem coreHalfGap_early_interior_nonneg (r : Fin 3 → ℝ) (hr : InUnitCube r) :
    0≤gapEarlyExpr r := by
  obtain ⟨i,y,hy,he⟩ := coreHalfGap_box_cover r hr
  have h := List.all_eq_true.mp gapEarly_checks i.val (List.mem_range.mpr i.isLt)
  have h' : (⟨i.val%7,Nat.mod_lt _ (by decide)⟩:Fin 7)=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  dsimp only at h
  rw [h',fastCheckAffine3_eq] at h
  have hp := bernstein_affine_int_nonneg 3 (coreBoxD i) (coreBoxL i) (fun _ => 1)
    gapEarlyDegree gapEarlyCoeff (coreBoxD_pos i) h y (fun j => (hy j).1) (fun j => (hy j).2)
  rw [he,←gapEarly_identity_sparse] at hp
  exact nonneg_of_mul_nonneg_right hp (by norm_num)

#print axioms gapEarly_identity_sparse
#print axioms coreHalfGap_early_interior_nonneg
end QuantumFormalizations.HammingBound

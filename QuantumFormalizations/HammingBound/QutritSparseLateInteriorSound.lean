module

public import QuantumFormalizations.HammingBound.QutritSparseLateInteriorIdentity

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
def multLateInteriorControlOK : Prop :=
    ((multLateInteriorTree.leafBoxes (fun _ => 1) (fun _ => 0)).all
      (fun b => fastCheckAffine4 b.1 b.2 (fun _ => 1) multLateInteriorDegree multLateInteriorCoeff)) = true

theorem multLateInterior_coeff_nonneg_of_check
    (hcheck : multLateInteriorControlOK) (x : Fin 4 → ℝ) (hx : InUnitCube x) :
    0≤∑ k ∈ boxIndices 4 multLateInteriorDegree, (multLateInteriorCoeff k:ℝ)*∏ j, (x j)^(k j) := by
  let f (z : Fin 4 → ℝ) := ∑ k ∈ boxIndices 4 multLateInteriorDegree, (multLateInteriorCoeff k:ℝ)*∏ j, (z j)^(k j)
  have hc (b : (Fin 4 → ℕ)×(Fin 4 → ℕ))
      (hb : b∈multLateInteriorTree.leafBoxes (fun _ => 1) (fun _ => 0))
      (y : Fin 4 → ℝ) (hy : InUnitCube y) :
      0≤f (affineBoxArg 4 b.1 b.2 (fun _ => 1) y) := by
    have h := List.all_eq_true.mp hcheck b hb
    rw [fastCheckAffine4_eq] at h
    exact bernstein_affine_int_nonneg 4 b.1 b.2 (fun _ => 1) multLateInteriorDegree multLateInteriorCoeff
      (multLateInteriorTree.leafDen_pos _ _ (fun _ => Nat.zero_lt_succ 0) b hb) h y
      (fun j => (hy j).1) (fun j => (hy j).2)
  have h := multLateInteriorTree.sound (fun _ => 1) (fun _ => 0) f (fun _ => Nat.zero_lt_succ 0) hc x hx
  have he : affineBoxArg 4 (fun _ => 1) (fun _ => 0) (fun _ => 1) x=x := by
    funext j
    simp [affineBoxArg]
  rw [he] at h
  exact h


theorem multLateInterior_physical_nonneg_of_check (hc : multLateInteriorControlOK) (r : Fin 4 → ℝ)
    (hr : InUnitCube r) : 0≤multLateInteriorExpr r := by
  have h := multLateInterior_coeff_nonneg_of_check hc r hr
  rw [←multLateInteriorExact r] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

#print axioms multLateInterior_physical_nonneg_of_check
end QuantumFormalizations.HammingBound

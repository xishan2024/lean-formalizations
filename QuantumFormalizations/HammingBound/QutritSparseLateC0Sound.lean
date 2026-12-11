module

public import QuantumFormalizations.HammingBound.QutritSparseLateC0Identity

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
def multLateC0ControlOK : Prop :=
    ((multLateC0Tree.leafBoxes (fun _ => 1) (fun _ => 0)).all
      (fun b => fastCheckAffine3 b.1 b.2 (fun _ => 1) multLateC0Degree multLateC0Coeff)) = true

theorem multLateC0_coeff_nonneg_of_check
    (hcheck : multLateC0ControlOK) (x : Fin 3 → ℝ) (hx : InUnitCube x) :
    0≤∑ k ∈ boxIndices 3 multLateC0Degree, (multLateC0Coeff k:ℝ)*∏ j, (x j)^(k j) := by
  let f (z : Fin 3 → ℝ) := ∑ k ∈ boxIndices 3 multLateC0Degree, (multLateC0Coeff k:ℝ)*∏ j, (z j)^(k j)
  have hc (b : (Fin 3 → ℕ)×(Fin 3 → ℕ))
      (hb : b∈multLateC0Tree.leafBoxes (fun _ => 1) (fun _ => 0))
      (y : Fin 3 → ℝ) (hy : InUnitCube y) :
      0≤f (affineBoxArg 3 b.1 b.2 (fun _ => 1) y) := by
    have h := List.all_eq_true.mp hcheck b hb
    rw [fastCheckAffine3_eq] at h
    exact bernstein_affine_int_nonneg 3 b.1 b.2 (fun _ => 1) multLateC0Degree multLateC0Coeff
      (multLateC0Tree.leafDen_pos _ _ (fun _ => Nat.zero_lt_succ 0) b hb) h y
      (fun j => (hy j).1) (fun j => (hy j).2)
  have h := multLateC0Tree.sound (fun _ => 1) (fun _ => 0) f (fun _ => Nat.zero_lt_succ 0) hc x hx
  have he : affineBoxArg 3 (fun _ => 1) (fun _ => 0) (fun _ => 1) x=x := by
    funext j
    simp [affineBoxArg]
  rw [he] at h
  exact h


theorem multLateC0_physical_nonneg_of_check (hc : multLateC0ControlOK) (r : Fin 3 → ℝ)
    (hr : InUnitCube r) : 0≤multLateC0Expr r := by
  have h := multLateC0_coeff_nonneg_of_check hc r hr
  rw [←multLateC0Exact r] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

#print axioms multLateC0_physical_nonneg_of_check
end QuantumFormalizations.HammingBound

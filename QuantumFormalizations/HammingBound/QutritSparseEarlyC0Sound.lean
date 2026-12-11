module

public import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Identity

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
def multEarlyC0ControlOK : Prop :=
    ((multEarlyC0Tree.leafBoxes (fun _ => 1) (fun _ => 0)).all
      (fun b => fastCheckAffine3 b.1 b.2 (fun _ => 1) multEarlyC0Degree multEarlyC0Coeff)) = true

theorem multEarlyC0_coeff_nonneg_of_check
    (hcheck : multEarlyC0ControlOK) (x : Fin 3 → ℝ) (hx : InUnitCube x) :
    0≤∑ k ∈ boxIndices 3 multEarlyC0Degree, (multEarlyC0Coeff k:ℝ)*∏ j, (x j)^(k j) := by
  let f (z : Fin 3 → ℝ) := ∑ k ∈ boxIndices 3 multEarlyC0Degree, (multEarlyC0Coeff k:ℝ)*∏ j, (z j)^(k j)
  have hc (b : (Fin 3 → ℕ)×(Fin 3 → ℕ))
      (hb : b∈multEarlyC0Tree.leafBoxes (fun _ => 1) (fun _ => 0))
      (y : Fin 3 → ℝ) (hy : InUnitCube y) :
      0≤f (affineBoxArg 3 b.1 b.2 (fun _ => 1) y) := by
    have h := List.all_eq_true.mp hcheck b hb
    rw [fastCheckAffine3_eq] at h
    exact bernstein_affine_int_nonneg 3 b.1 b.2 (fun _ => 1) multEarlyC0Degree multEarlyC0Coeff
      (multEarlyC0Tree.leafDen_pos _ _ (fun _ => Nat.zero_lt_succ 0) b hb) h y
      (fun j => (hy j).1) (fun j => (hy j).2)
  have h := multEarlyC0Tree.sound (fun _ => 1) (fun _ => 0) f (fun _ => Nat.zero_lt_succ 0) hc x hx
  have he : affineBoxArg 3 (fun _ => 1) (fun _ => 0) (fun _ => 1) x=x := by
    funext j
    simp [affineBoxArg]
  rw [he] at h
  exact h


theorem multEarlyC0_physical_nonneg_of_check (hc : multEarlyC0ControlOK) (r : Fin 3 → ℝ)
    (hr : InUnitCube r) : 0≤multEarlyC0Expr r := by
  have h := mul_nonneg (pow_nonneg (hr 0).1 5) (multEarlyC0_coeff_nonneg_of_check hc r hr)
  rw [←multEarlyC0Exact r] at h
  exact nonneg_of_mul_nonneg_right h (by norm_num)

#print axioms multEarlyC0_physical_nonneg_of_check
end QuantumFormalizations.HammingBound

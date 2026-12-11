module

public import QuantumFormalizations.HammingBound.QutritMultiplierTensorRearrange

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

def multiplierGridCoefficient (a : (Fin 4 → ℕ) → ℤ) (w lam : ℤ) (i j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range 9, ∑ l ∈ Finset.range 7, a ![i,j,k,l] * w^k * lam^l

theorem multiplier_rectangular_grid_collapse
    (a : (Fin 4 → ℕ) → ℤ) (N M : ℕ) (x y : ℝ) (w lam : ℤ) :
    rectangularMultiplierPoly (fun k l =>
      ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, (a ![i,j,k,l]:ℝ)*x^i*y^j) w lam =
    ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range M, (multiplierGridCoefficient a w lam i j:ℝ)*x^i*y^j := by
  unfold rectangularMultiplierPoly multiplierGridCoefficient
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Finset.sum_mul]
  let A := Finset.range N
  let B := Finset.range M
  let C := Finset.range 9
  let D := Finset.range 7
  let F (i j k l : ℕ) := (a ![i,j,k,l]:ℝ) * x^i * y^j * (w:ℝ)^k * (lam:ℝ)^l
  calc
    _ = ∑ k ∈ C, ∑ l ∈ D, ∑ i ∈ A, ∑ j ∈ B, F i j k l := rfl
    _ = ∑ k ∈ C, ∑ i ∈ A, ∑ l ∈ D, ∑ j ∈ B, F i j k l := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = ∑ k ∈ C, ∑ i ∈ A, ∑ j ∈ B, ∑ l ∈ D, F i j k l := by
      refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
      exact Finset.sum_comm
    _ = ∑ i ∈ A, ∑ k ∈ C, ∑ j ∈ B, ∑ l ∈ D, F i j k l := Finset.sum_comm
    _ = ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, ∑ l ∈ D, F i j k l := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
        Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))))
      simp only [F]
      ring

#print axioms multiplier_rectangular_grid_collapse
end QuantumFormalizations.HammingBound

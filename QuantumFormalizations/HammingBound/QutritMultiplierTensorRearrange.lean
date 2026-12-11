module

public import QuantumFormalizations.HammingBound.QutritMultiplierGridIdentity
public import QuantumFormalizations.HammingBound.FastAffineFour

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000

theorem multiplier_tensor_rearrange
    (d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ) (r : Fin 4 → ℝ)
    (h2 : d 2 = 8) (h3 : d 3 = 6) :
    (∑ v ∈ boxIndices 4 d, (a v:ℝ)*∏ j,(r j)^(v j)) =
      rectangularMultiplierPoly
        (fun k l => ∑ i ∈ Finset.range (d 0+1), ∑ j ∈ Finset.range (d 1+1),
          (a ![i,j,k,l]:ℝ)*(r 0)^i*(r 1)^j) (r 2) (r 3) := by
  let A := Finset.range (d 0+1)
  let B := Finset.range (d 1+1)
  let C := Finset.range (d 2+1)
  let D := Finset.range (d 3+1)
  let F (i j k l : ℕ) := (a ![i,j,k,l]:ℝ) * (r 0)^i * (r 1)^j * (r 2)^k * (r 3)^l
  calc
    _ = ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, ∑ l ∈ D, F i j k l := by
      rw [←ratBoxIndices_eq,ratBox_sum4]
      simp_rw [ratBox_sum3]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      simp only [F,Fin.prod_univ_four]
      change (a ![i,j,k,l]:ℝ) * ((r 0)^i*(r 1)^j*(r 2)^k*(r 3)^l) = _
      ring
    _ = ∑ i ∈ A, ∑ k ∈ C, ∑ j ∈ B, ∑ l ∈ D, F i j k l := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k ∈ C, ∑ i ∈ A, ∑ j ∈ B, ∑ l ∈ D, F i j k l := Finset.sum_comm
    _ = ∑ k ∈ C, ∑ i ∈ A, ∑ l ∈ D, ∑ j ∈ B, F i j k l := by
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = ∑ k ∈ C, ∑ l ∈ D, ∑ i ∈ A, ∑ j ∈ B, F i j k l := by
      apply Finset.sum_congr rfl
      intro k _
      exact Finset.sum_comm
    _ = _ := by
      simp only [A,B,C,D,F,h2,h3,rectangularMultiplierPoly,Finset.sum_mul]

#print axioms multiplier_tensor_rearrange
end QuantumFormalizations.HammingBound

module

public import QuantumFormalizations.HammingBound.QutritMultiplierGridIdentity
public import QuantumFormalizations.HammingBound.FastAffineThree

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000

def multiplierC0GridCoefficient (m : ℕ) (a : (Fin 3 → ℕ) → ℤ)
    (v : ℤ) (i j : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m+1), a ![i,j,k]*v^k

private theorem multiplierC0Grid_collapse (d : Fin 3 → ℕ)
    (a : (Fin 3 → ℕ) → ℤ) (s X Y : ℝ) (v : ℤ) :
    (∑ k ∈ Finset.range (d 2+1),
      (s*(∑ i ∈ Finset.range (d 0+1), ∑ j ∈ Finset.range (d 1+1),
        (a ![i,j,k]:ℝ)*X^i*Y^j))*(v:ℝ)^k) =
      s*(∑ i ∈ Finset.range (d 0+1), ∑ j ∈ Finset.range (d 1+1),
        (multiplierC0GridCoefficient (d 2) a v i j:ℝ)*X^i*Y^j) := by
  simp only [multiplierC0GridCoefficient, Int.cast_sum, Int.cast_mul, Int.cast_pow]
  simp only [Finset.mul_sum, Finset.sum_mul]
  let A := Finset.range (d 0+1)
  let B := Finset.range (d 1+1)
  let C := Finset.range (d 2+1)
  let V (i j k : ℕ) : ℝ := s*((a ![i,j,k]:ℝ)*X^i*Y^j)*(v:ℝ)^k
  calc
    _ = ∑ k ∈ C, ∑ i ∈ A, ∑ j ∈ B, V i j k := rfl
    _ = ∑ i ∈ A, ∑ k ∈ C, ∑ j ∈ B, V i j k := Finset.sum_comm
    _ = ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, V i j k := by
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_)))
      unfold V
      ring

theorem multiplierC0_tensor_identity_of_values (d : Fin 3 → ℕ)
    (a : (Fin 3 → ℕ) → ℤ) (r : Fin 3 → ℝ) (hd : d 2 ≤ 6)
    (m s x u lam0 lam1 : ℝ)
    (h : ∀ j : Fin 7, m*coreMultiplierNumerator x u 0 (lam0+lam1*j.val) =
      s*(∑ i ∈ Finset.range (d 0+1), ∑ l ∈ Finset.range (d 1+1),
        (multiplierC0GridCoefficient (d 2) a (j.val:ℤ) i l:ℝ)*(r 0)^i*(r 1)^l)) :
    m*coreMultiplierNumerator x u 0 (lam0+lam1*r 2) =
      s*(∑ v ∈ boxIndices 3 d, (a v:ℝ)*∏ j,(r j)^(v j)) := by
  let F (k : ℕ) := s*(∑ i ∈ Finset.range (d 0+1), ∑ j ∈ Finset.range (d 1+1),
    (a ![i,j,k]:ℝ)*(r 0)^i*(r 1)^j)
  calc
    _ = ∑ k ∈ Finset.range (d 2+1), F k*(r 2)^k := by
      apply coreMultiplier_lam_identity_of_exact_values _ hd
      intro j
      unfold F
      have he : (j.val:ℝ) = ((j.val:ℤ):ℝ) := by norm_num
      rw [he,multiplierC0Grid_collapse]
      exact mod_cast h j
    _ = _ := by
      rw [←ratBoxIndices_eq,ratBox_sum3]
      simp only [F,Finset.mul_sum,Finset.sum_mul,Fin.prod_univ_three]
      let A := Finset.range (d 0+1)
      let B := Finset.range (d 1+1)
      let C := Finset.range (d 2+1)
      let G (i j k : ℕ) := s*((a ![i,j,k]:ℝ)*(r 0)^i*(r 1)^j)*(r 2)^k
      calc
        _ = ∑ k ∈ C, ∑ i ∈ A, ∑ j ∈ B, G i j k := rfl
        _ = ∑ i ∈ A, ∑ k ∈ C, ∑ j ∈ B, G i j k := Finset.sum_comm
        _ = ∑ i ∈ A, ∑ j ∈ B, ∑ k ∈ C, G i j k := by
          apply Finset.sum_congr rfl
          intro i _
          exact Finset.sum_comm
        _ = _ := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ =>
            Finset.sum_congr rfl (fun k _ => ?_)))
          unfold G
          change s*((a ![i,j,k]:ℝ)*(r 0)^i*(r 1)^j)*(r 2)^k =
            s*((a ![i,j,k]:ℝ)*((r 0)^i*(r 1)^j*(r 2)^k))
          ring

#print axioms multiplierC0_tensor_identity_of_values
end QuantumFormalizations.HammingBound

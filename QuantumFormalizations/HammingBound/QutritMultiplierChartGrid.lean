module

public import QuantumFormalizations.HammingBound.QutritMultiplierGridCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000

private theorem rectangularMultiplierPoly_mul (s : ℝ) (F : ℕ → ℕ → ℝ) (w lam : ℝ) :
    rectangularMultiplierPoly (fun k l => s*F k l) w lam =
      s*rectangularMultiplierPoly F w lam := by
  simp only [rectangularMultiplierPoly,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun l _ => ?_))
  ring

theorem coreMultiplier_tensor_identity_of_grid
    (d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ) (r : Fin 4 → ℝ)
    (hd2 : d 2 = 8) (hd3 : d 3 = 6)
    (m s x u w0 w1 lam0 lam1 : ℝ)
    (h : ∀ i : Fin 9, ∀ j : Fin 7,
      m * coreMultiplierNumerator x u (w0+w1*i.val) (lam0+lam1*j.val) =
        s * (∑ k ∈ Finset.range (d 0+1), ∑ l ∈ Finset.range (d 1+1),
          (multiplierGridCoefficient a (i.val:ℤ) (j.val:ℤ) k l:ℝ)*(r 0)^k*(r 1)^l)) :
    m * coreMultiplierNumerator x u (w0+w1*r 2) (lam0+lam1*r 3) =
      s * (∑ v ∈ boxIndices 4 d, (a v:ℝ)*∏ j,(r j)^(v j)) := by
  rw [multiplier_tensor_rearrange d a r hd2 hd3, ← rectangularMultiplierPoly_mul]
  apply coreMultiplier_identity_of_exact_grid
  intro i j
  rw [rectangularMultiplierPoly_mul]
  have hx : (i.val : ℝ) = ((i.val:ℤ):ℝ) := by norm_num
  have hy : (j.val : ℝ) = ((j.val:ℤ):ℝ) := by norm_num
  rw [hx,hy,multiplier_rectangular_grid_collapse]
  exact mod_cast h i j

#print axioms coreMultiplier_tensor_identity_of_grid
end QuantumFormalizations.HammingBound

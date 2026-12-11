module

public import QuantumFormalizations.HammingBound.QutritMultiplierChartGrid
public import QuantumFormalizations.HammingBound.QutritSparseEarlyInteriorData
public import QuantumFormalizations.HammingBound.QutritSparseLateInteriorData

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

set_option maxHeartbeats 0
set_option maxRecDepth 16000

noncomputable def earlyInteriorGridExpr (X Y W L : ℝ) : ℝ :=
  let q := Y/2
  let x := q*X
  let u := 2-X
  let w := X*(q+W*(1-q))
  let lam := 72/17+L*(373/84+x-72/17)
  coreMultiplierNumerator x u w lam

noncomputable def lateInteriorGridExpr (X Y W L : ℝ) : ℝ :=
  let x := X/100
  let u := 29/200+(171/200)*Y
  let w := x+W*(u-x)
  let lam := 72/17+L*(373/84+x-72/17)
  coreMultiplierNumerator x u w lam

theorem multEarlyInterior_identity_of_values (r : Fin 4 → ℝ)
    (h : ∀ i : Fin 9, ∀ j : Fin 7,
      (1628060251717513248768:ℝ) * earlyInteriorGridExpr (r 0) (r 1) i.val j.val =
        (r 0)^5 * (∑ k ∈ Finset.range 8, ∑ l ∈ Finset.range 12,
          (multiplierGridCoefficient multEarlyInteriorCoeff (i.val:ℤ) (j.val:ℤ) k l:ℝ)*
            (r 0)^k*(r 1)^l)) :
    (1628060251717513248768:ℝ) * earlyInteriorGridExpr (r 0) (r 1) (r 2) (r 3) =
      (r 0)^5*(∑ v ∈ boxIndices 4 multEarlyInteriorDegree, (multEarlyInteriorCoeff v:ℝ)*∏ j,(r j)^(v j)) := by
  let q := r 1/2
  let x := q*r 0
  let u := 2-r 0
  let w0 := r 0*q
  let w1 := r 0*(1-q)
  let lam1 := (373/84:ℝ)+x-72/17
  have hw (W : ℝ) : w0+w1*W = r 0*(q+W*(1-q)) := by unfold w0 w1; ring
  have hl (L : ℝ) : (72/17:ℝ)+lam1*L = 72/17+L*lam1 := by ring
  have he := coreMultiplier_tensor_identity_of_grid multEarlyInteriorDegree multEarlyInteriorCoeff
      r (by decide) (by decide) 1628060251717513248768 ((r 0)^5)
      x u w0 w1 (72/17) lam1 (by
        intro i j
        rw [hw,hl]
        exact h i j)
  rw [hw,hl] at he
  exact he

theorem multLateInterior_identity_of_values (r : Fin 4 → ℝ)
    (h : ∀ i : Fin 9, ∀ j : Fin 7,
      (203507531464689156096000000000000000000000000:ℝ) * lateInteriorGridExpr (r 0) (r 1) i.val j.val =
        (∑ k ∈ Finset.range 12, ∑ l ∈ Finset.range 13,
          (multiplierGridCoefficient multLateInteriorCoeff (i.val:ℤ) (j.val:ℤ) k l:ℝ)*
            (r 0)^k*(r 1)^l)) :
    (203507531464689156096000000000000000000000000:ℝ) * lateInteriorGridExpr (r 0) (r 1) (r 2) (r 3) =
      (∑ v ∈ boxIndices 4 multLateInteriorDegree, (multLateInteriorCoeff v:ℝ)*∏ j,(r j)^(v j)) := by
  let x := r 0/100
  let u := 29/200+(171/200)*r 1
  let w1 := u-x
  let lam1 := (373/84:ℝ)+x-72/17
  have hw (W : ℝ) : x+w1*W = x+W*w1 := by ring
  have hl (L : ℝ) : (72/17:ℝ)+lam1*L = 72/17+L*lam1 := by ring
  have he := coreMultiplier_tensor_identity_of_grid multLateInteriorDegree multLateInteriorCoeff
      r (by decide) (by decide) 203507531464689156096000000000000000000000000 1
      x u x w1 (72/17) lam1 (by
        intro i j
        rw [hw,hl,one_mul]
        exact h i j)
  rw [hw,hl,one_mul] at he
  exact he

#print axioms multEarlyInterior_identity_of_values
#print axioms multLateInterior_identity_of_values
end QuantumFormalizations.HammingBound

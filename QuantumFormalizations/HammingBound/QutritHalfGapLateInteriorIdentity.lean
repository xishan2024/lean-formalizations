module

import QuantumFormalizations.HammingBound.QutritLateGapValue00
import QuantumFormalizations.HammingBound.QutritLateGapValue01
import QuantumFormalizations.HammingBound.QutritLateGapValue02
import QuantumFormalizations.HammingBound.QutritLateGapValue03
import QuantumFormalizations.HammingBound.QutritLateGapValue04
import QuantumFormalizations.HammingBound.QutritLateGapValue05
import QuantumFormalizations.HammingBound.QutritLateGapValue06
import QuantumFormalizations.HammingBound.QutritLateGapValue07
import QuantumFormalizations.HammingBound.QutritLateGapValue08
import QuantumFormalizations.HammingBound.QutritLateGapValue09
import QuantumFormalizations.HammingBound.QutritLateGapValue10
public import QuantumFormalizations.HammingBound.QutritHalfGapLateInterpolateBase

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

private theorem gapLate_poly (r : Fin 3 → ℝ) :
    (∑ k ∈ boxIndices 3 gapLateDegree, (gapLateCoeff k:ℝ)*∏ j, (r j)^(k j)) =
      ∑ u ∈ Finset.range (10+1), (r 0)^u*gapLateYRow u (r 1) (r 2) := by
  rw [←ratBoxIndices_eq,ratBox_sum3]
  unfold gapLateDegree
  apply Finset.sum_congr rfl
  intro u _
  unfold gapLateYRow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  unfold gapLateZRow
  simp only [Finset.mul_sum,Fin.prod_univ_three]
  apply Finset.sum_congr rfl
  intro w _
  change (gapLateCoeff ![u,v,w]:ℝ)*((r 0)^u*(r 1)^v*(r 2)^w) = _
  ring

theorem gapLate_identity (r : Fin 3 → ℝ) :
    (48573594213171200000000000000000000000000:ℝ)*gapLateExpr r =
      ∑ k ∈ boxIndices 3 gapLateDegree, (gapLateCoeff k:ℝ)*∏ j, (r j)^(k j) := by
  have he : lateGapPolynomial (r 1) (r 2) = lateGapCoefficientPolynomial (r 1) (r 2) := by
    apply lateGapPolynomial_eq_of_values
    intro c
    fin_cases c
    · simpa using lateGapValue00 (r 1) (r 2)
    · simpa using lateGapValue01 (r 1) (r 2)
    · exact lateGapValue02 (r 1) (r 2)
    · exact lateGapValue03 (r 1) (r 2)
    · exact lateGapValue04 (r 1) (r 2)
    · exact lateGapValue05 (r 1) (r 2)
    · exact lateGapValue06 (r 1) (r 2)
    · exact lateGapValue07 (r 1) (r 2)
    · exact lateGapValue08 (r 1) (r 2)
    · exact lateGapValue09 (r 1) (r 2)
    · exact lateGapValue10 (r 1) (r 2)
  have h := congrArg (Polynomial.eval (r 0)) he
  rw [lateGapPolynomial_eval,lateGapCoefficientPolynomial_eval] at h
  have hv : (![r 0,r 1,r 2] : Fin 3 → ℝ) = r := by
    funext k
    fin_cases k <;> rfl
  rw [hv] at h
  rw [gapLate_poly]
  exact h

#print axioms gapLate_identity
end QuantumFormalizations.HammingBound

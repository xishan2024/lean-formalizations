module

import QuantumFormalizations.HammingBound.QutritEarlyGapValue00
import QuantumFormalizations.HammingBound.QutritEarlyGapValue01
import QuantumFormalizations.HammingBound.QutritEarlyGapValue02
import QuantumFormalizations.HammingBound.QutritEarlyGapValue03
import QuantumFormalizations.HammingBound.QutritEarlyGapValue04
import QuantumFormalizations.HammingBound.QutritEarlyGapValue05
import QuantumFormalizations.HammingBound.QutritEarlyGapValue06
import QuantumFormalizations.HammingBound.QutritEarlyGapValue07
import QuantumFormalizations.HammingBound.QutritEarlyGapValue08
import QuantumFormalizations.HammingBound.QutritEarlyGapValue09
import QuantumFormalizations.HammingBound.QutritEarlyGapValue10
import QuantumFormalizations.HammingBound.QutritEarlyGapValue11
import QuantumFormalizations.HammingBound.QutritEarlyGapValue12
import QuantumFormalizations.HammingBound.QutritEarlyGapValue13
public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolate

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

private theorem gapEarly_poly (r : Fin 3 → ℝ) :
    (∑ k ∈ boxIndices 3 gapEarlyDegree, (gapEarlyCoeff k:ℝ)*∏ j, (r j)^(k j)) =
      ∑ u ∈ Finset.range (13+1), (r 0)^u*gapEarlyYRow u (r 1) (r 2) := by
  rw [←ratBoxIndices_eq,ratBox_sum3]
  unfold gapEarlyDegree
  apply Finset.sum_congr rfl
  intro u _
  unfold gapEarlyYRow
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  unfold gapEarlyZRow
  simp only [Finset.mul_sum,Fin.prod_univ_three]
  apply Finset.sum_congr rfl
  intro w _
  change (gapEarlyCoeff ![u,v,w]:ℝ)*((r 0)^u*(r 1)^v*(r 2)^w) = _
  ring

theorem gapEarly_identity_sparse (r : Fin 3 → ℝ) :
    (18529355702656250000000:ℝ)*gapEarlyExpr r =
      ∑ k ∈ boxIndices 3 gapEarlyDegree, (gapEarlyCoeff k:ℝ)*∏ j, (r j)^(k j) := by
  have he : earlyGapPolynomial (r 1) (r 2) = earlyGapCoefficientPolynomial (r 1) (r 2) := by
    apply earlyGapPolynomial_eq_of_values
    intro c
    fin_cases c
    · simpa using earlyGapValue00 (r 1) (r 2)
    · simpa using earlyGapValue01 (r 1) (r 2)
    · exact earlyGapValue02 (r 1) (r 2)
    · exact earlyGapValue03 (r 1) (r 2)
    · exact earlyGapValue04 (r 1) (r 2)
    · exact earlyGapValue05 (r 1) (r 2)
    · exact earlyGapValue06 (r 1) (r 2)
    · exact earlyGapValue07 (r 1) (r 2)
    · exact earlyGapValue08 (r 1) (r 2)
    · exact earlyGapValue09 (r 1) (r 2)
    · exact earlyGapValue10 (r 1) (r 2)
    · exact earlyGapValue11 (r 1) (r 2)
    · exact earlyGapValue12 (r 1) (r 2)
    · exact earlyGapValue13 (r 1) (r 2)
  have h := congrArg (Polynomial.eval (r 0)) he
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval] at h
  have hv : (![r 0,r 1,r 2] : Fin 3 → ℝ) = r := by
    funext k
    fin_cases k <;> rfl
  rw [hv] at h
  rw [gapEarly_poly]
  exact h

#print axioms gapEarly_identity_sparse
end QuantumFormalizations.HammingBound

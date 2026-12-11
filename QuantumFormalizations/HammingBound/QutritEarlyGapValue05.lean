module

import QuantumFormalizations.HammingBound.QutritEarlyGapValue04
public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolationCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem earlySpecialized05Row00 (P : ℝ) :
    earlyCollapsedZRow 5 0 P = (451686710329591337906411777343750000:ℝ)*P^0 + (-392985528547841703952850859375000000:ℝ)*P^1 + (31075255001459165884702089843750000:ℝ)*P^2 + (624515852727445635554064843750000000:ℝ)*P^3 + (270950893292400366422479863281250000:ℝ)*P^4 + (-60766044273319642731018984375000000:ℝ)*P^5 + (1226555418089322676611269531250000:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 5 0 0 = 451686710329591337906411777343750000 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 5 0 1 = -392985528547841703952850859375000000 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 5 0 2 = 31075255001459165884702089843750000 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 5 0 3 = 624515852727445635554064843750000000 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 5 0 4 = 270950893292400366422479863281250000 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 5 0 5 = -60766044273319642731018984375000000 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 5 0 6 = 1226555418089322676611269531250000 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized05Row01 (P : ℝ) :
    earlyCollapsedZRow 5 1 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 5 1 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 5 1 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 5 1 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 5 1 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 5 1 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 5 1 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 5 1 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized05Row02 (P : ℝ) :
    earlyCollapsedZRow 5 2 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 5 2 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 5 2 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 5 2 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 5 2 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 5 2 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 5 2 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 5 2 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized05Row03 (P : ℝ) :
    earlyCollapsedZRow 5 3 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 5 3 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 5 3 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 5 3 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 5 3 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 5 3 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 5 3 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 5 3 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized05Row04 (P : ℝ) :
    earlyCollapsedZRow 5 4 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 5 4 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 5 4 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 5 4 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 5 4 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 5 4 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 5 4 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 5 4 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized05Row05 (P : ℝ) :
    earlyCollapsedZRow 5 5 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 5 5 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 5 5 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 5 5 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 5 5 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 5 5 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 5 5 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 5 5 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized05Row06 (P : ℝ) :
    earlyCollapsedZRow 5 6 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 5 6 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 5 6 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 5 6 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 5 6 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 5 6 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 5 6 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 5 6 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized05Row07 (P : ℝ) :
    earlyCollapsedZRow 5 7 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 5 7 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 5 7 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 5 7 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 5 7 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 5 7 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 5 7 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 5 7 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized05Row08 (P : ℝ) :
    earlyCollapsedZRow 5 8 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 5 8 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 5 8 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 5 8 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 5 8 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 5 8 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 5 8 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 5 8 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized05Row09 (P : ℝ) :
    earlyCollapsedZRow 5 9 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 5 9 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 5 9 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 5 9 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 5 9 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 5 9 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 5 9 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 5 9 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized05Row10 (P : ℝ) :
    earlyCollapsedZRow 5 10 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 5 10 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 5 10 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 5 10 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 5 10 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 5 10 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 5 10 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 5 10 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized05Row11 (P : ℝ) :
    earlyCollapsedZRow 5 11 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 5 11 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 5 11 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 5 11 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 5 11 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 5 11 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 5 11 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 5 11 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized05Row12 (P : ℝ) :
    earlyCollapsedZRow 5 12 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 5 12 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 5 12 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 5 12 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 5 12 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 5 12 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 5 12 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 5 12 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized05Row13 (P : ℝ) :
    earlyCollapsedZRow 5 13 P = (0:ℝ) := by
  have h0 : earlyCollapsedCoefficient 5 13 0 = 0 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 5 13 1 = 0 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 5 13 2 = 0 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 5 13 3 = 0 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 5 13 4 = 0 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 5 13 5 = 0 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 5 13 6 = 0 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

theorem earlyGapValue05 (Y P : ℝ) :
    eval (5:ℝ) (earlyGapPolynomial Y P) =
      eval (5:ℝ) (earlyGapCoefficientPolynomial Y P) := by
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval]
  have hc : (5:ℝ) = ((5:ℤ):ℝ) := by norm_num
  rw [show (∑ i ∈ Finset.range 14, (5:ℝ)^i * gapEarlyYRow i Y P) =
    ∑ i ∈ Finset.range 14, ((5:ℤ):ℝ)^i * gapEarlyYRow i Y P from by rw [←hc]]
  rw [earlyGapCoefficients_collapse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [earlySpecialized05Row00,earlySpecialized05Row01,earlySpecialized05Row02,earlySpecialized05Row03,earlySpecialized05Row04,earlySpecialized05Row05,earlySpecialized05Row06,earlySpecialized05Row07,earlySpecialized05Row08,earlySpecialized05Row09,earlySpecialized05Row10,earlySpecialized05Row11,earlySpecialized05Row12,earlySpecialized05Row13]
  unfold gapEarlyExpr coreHalfGapNumerator coreHalfGapZ
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

#print axioms earlyGapValue05
end QuantumFormalizations.HammingBound

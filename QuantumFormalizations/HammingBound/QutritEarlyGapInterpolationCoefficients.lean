module

public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolate

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

def earlyCollapsedCoefficient (x : ℤ) (j k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 14, x^i * gapEarlyCoeff ![i,j,k]

noncomputable def earlyCollapsedZRow (x : ℤ) (j : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 7, (earlyCollapsedCoefficient x j k : ℝ)*p^k

theorem earlyGapCoefficients_collapse (x : ℤ) (y p : ℝ) :
    (∑ i ∈ Finset.range 14, (x:ℝ)^i * gapEarlyYRow i y p) =
    ∑ j ∈ Finset.range 14, y^j * earlyCollapsedZRow x j p := by
  unfold gapEarlyYRow gapEarlyZRow earlyCollapsedZRow earlyCollapsedCoefficient
  calc
    _ = ∑ i ∈ Finset.range 14, ∑ j ∈ Finset.range 14, ∑ k ∈ Finset.range 7,
       (x:ℝ)^i * (y^j * ((gapEarlyCoeff ![i,j,k] : ℝ)*p^k)) := by
      simp only [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range 14, ∑ i ∈ Finset.range 14, ∑ k ∈ Finset.range 7,
       (x:ℝ)^i * (y^j * ((gapEarlyCoeff ![i,j,k] : ℝ)*p^k)) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range 14, ∑ k ∈ Finset.range 7, ∑ i ∈ Finset.range 14,
       (x:ℝ)^i * (y^j * ((gapEarlyCoeff ![i,j,k] : ℝ)*p^k)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := by
      simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
        Finset.sum_congr rfl (fun i _ => ?_)))
      ring

end QuantumFormalizations.HammingBound

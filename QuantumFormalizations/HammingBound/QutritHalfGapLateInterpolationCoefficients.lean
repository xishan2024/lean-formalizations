module

public import QuantumFormalizations.HammingBound.QutritHalfGapLateInterpolateBase

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

def lateCollapsedCoefficient (x : ℤ) (j k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range 11, x^i * gapLateCoeff ![i,j,k]

noncomputable def lateCollapsedZRow (x : ℤ) (j : ℕ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 7, (lateCollapsedCoefficient x j k : ℝ)*p^k

theorem lateGapCoefficients_collapse (x : ℤ) (y p : ℝ) :
    (∑ i ∈ Finset.range 11, (x:ℝ)^i * gapLateYRow i y p) =
    ∑ j ∈ Finset.range 14, y^j * lateCollapsedZRow x j p := by
  unfold gapLateYRow gapLateZRow lateCollapsedZRow lateCollapsedCoefficient
  calc
    _ = ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 14, ∑ k ∈ Finset.range 7,
       (x:ℝ)^i * (y^j * ((gapLateCoeff ![i,j,k] : ℝ)*p^k)) := by
      simp only [Finset.mul_sum]
    _ = ∑ j ∈ Finset.range 14, ∑ i ∈ Finset.range 11, ∑ k ∈ Finset.range 7,
       (x:ℝ)^i * (y^j * ((gapLateCoeff ![i,j,k] : ℝ)*p^k)) := Finset.sum_comm
    _ = ∑ j ∈ Finset.range 14, ∑ k ∈ Finset.range 7, ∑ i ∈ Finset.range 11,
       (x:ℝ)^i * (y^j * ((gapLateCoeff ![i,j,k] : ℝ)*p^k)) := by
      apply Finset.sum_congr rfl
      intro j _
      exact Finset.sum_comm
    _ = _ := by
      simp only [Int.cast_sum,Int.cast_mul,Int.cast_pow,Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ =>
        Finset.sum_congr rfl (fun i _ => ?_)))
      ring

end QuantumFormalizations.HammingBound

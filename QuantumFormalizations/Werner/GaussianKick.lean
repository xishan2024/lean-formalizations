module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-! Physical rank-one signed Gaussian kick and its pointwise moment identity. -/

@[expose] public section

noncomputable section

namespace WernerThreshold

open scoped ComplexConjugate BigOperators

abbrev KickVec (d : ℕ) := Fin d → ℂ

noncomputable def amplitude {d : ℕ} (u z : KickVec d) : ℂ :=
  ∑ a, conj (u a) * z a

noncomputable def kickCoefficient (h : ℝ) (a : ℂ) : ℂ :=
  Complex.I * (Real.sqrt h : ℂ) * a / (‖a‖ : ℂ)

noncomputable def kickDisplacement {d : ℕ} (h : ℝ) (u z : KickVec d) : KickVec d :=
  kickCoefficient h (amplitude u z) • u

noncomputable def kickPlus {d : ℕ} (h : ℝ) (u z : KickVec d) : KickVec d :=
  z + kickDisplacement h u z

noncomputable def kickMinus {d : ℕ} (h : ℝ) (u z : KickVec d) : KickVec d :=
  z - kickDisplacement h u z

theorem measurable_amplitude {d : ℕ} (u : KickVec d) : Measurable (amplitude u) := by
  unfold amplitude
  fun_prop

theorem measurable_kickDisplacement {d : ℕ} (h : ℝ) (u : KickVec d) :
    Measurable (kickDisplacement h u) := by
  have hA := measurable_amplitude u
  unfold kickDisplacement kickCoefficient
  fun_prop

theorem measurable_kickPlus {d : ℕ} (h : ℝ) (u : KickVec d) : Measurable (kickPlus h u) := by
  unfold kickPlus
  exact measurable_id.add (measurable_kickDisplacement h u)

theorem measurable_kickMinus {d : ℕ} (h : ℝ) (u : KickVec d) : Measurable (kickMinus h u) := by
  unfold kickMinus
  exact measurable_id.sub (measurable_kickDisplacement h u)

theorem kickCoefficient_normSq (h : ℝ) (hh : 0 ≤ h) (a : ℂ) (ha : a ≠ 0) :
    Complex.normSq (kickCoefficient h a) = h := by
  unfold kickCoefficient
  rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I,
    one_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
    ← pow_two, Real.sq_sqrt hh, ← pow_two, Complex.sq_norm]
  exact mul_div_cancel_right₀ h (mt Complex.normSq_eq_zero.mp ha)

/-- Exact pointwise version of the signed update's covariance increment. -/
theorem kick_pair_second_moment {d : ℕ} (h : ℝ) (hh : 0 ≤ h) (u z : KickVec d)
    (ha : amplitude u z ≠ 0) (i j : Fin d) :
    (kickPlus h u z i * conj (kickPlus h u z j) +
      kickMinus h u z i * conj (kickMinus h u z j)) / 2 =
      z i * conj (z j) + (h : ℂ) * (u i * conj (u j)) := by
  let c := kickCoefficient h (amplitude u z)
  have hc : c * conj c = (h : ℂ) := by
    rw [Complex.mul_conj, kickCoefficient_normSq h hh _ ha]
  change ((z i + c*u i)*conj (z j+c*u j) + (z i-c*u i)*conj (z j-c*u j))/2 =
    z i * conj (z j) + (h : ℂ) * (u i * conj (u j))
  rw [← hc]
  simp only [map_add, map_sub, map_mul]
  ring

theorem amplitude_add {d : ℕ} (u z v : KickVec d) :
    amplitude u (z + v) = amplitude u z + amplitude u v := by
  simp [amplitude, mul_add, Finset.sum_add_distrib]

theorem amplitude_sub {d : ℕ} (u z v : KickVec d) :
    amplitude u (z - v) = amplitude u z - amplitude u v := by
  simp [amplitude, mul_sub, Finset.sum_sub_distrib]

theorem amplitude_smul {d : ℕ} (u z : KickVec d) (a : ℂ) :
    amplitude u (a • z) = a * amplitude u z := by
  simp only [amplitude, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem kickCoefficient_cross_re (h : ℝ) (a : ℂ) :
    (a * conj (kickCoefficient h a)).re = 0 := by
  unfold kickCoefficient
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, ← mul_div_assoc]
  rw [show a * (-Complex.I * (Real.sqrt h : ℂ) * conj a) =
    (-Complex.I * (Real.sqrt h : ℂ)) * (a * conj a) by ring]
  simp [Complex.mul_conj, Complex.mul_re, Complex.mul_im]

/-- For a unit direction the update raises the squared projection by exactly h
under either sign; the result is independent of the phase. -/
theorem kick_shift_projection {d : ℕ} (h : ℝ) (hh : 0 ≤ h) (u z : KickVec d)
    (hunit : amplitude u u = 1) (ha : amplitude u z ≠ 0) :
    Complex.normSq (amplitude u (kickPlus h u z)) = Complex.normSq (amplitude u z) + h ∧
    Complex.normSq (amplitude u (kickMinus h u z)) = Complex.normSq (amplitude u z) + h := by
  simp only [kickPlus, kickMinus, kickDisplacement, amplitude_add, amplitude_sub,
    amplitude_smul, hunit, mul_one, Complex.normSq_add, Complex.normSq_sub,
    kickCoefficient_normSq h hh _ ha, kickCoefficient_cross_re, mul_zero, add_zero, sub_zero]
  exact ⟨trivial, trivial⟩

noncomputable def orthogonalResidual {d : ℕ} (u z : KickVec d) : KickVec d :=
  z - amplitude u z • u

theorem kick_preserves_orthogonal {d : ℕ} (h : ℝ) (u z : KickVec d)
    (hunit : amplitude u u = 1) :
    orthogonalResidual u (kickPlus h u z) = orthogonalResidual u z ∧
    orthogonalResidual u (kickMinus h u z) = orthogonalResidual u z := by
  constructor <;> ext i
  · simp only [orthogonalResidual, kickPlus, kickDisplacement, amplitude_add, amplitude_smul,
      hunit, mul_one, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [orthogonalResidual, kickMinus, kickDisplacement, amplitude_sub, amplitude_smul,
      hunit, mul_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Averaging additionally over an arbitrary finite tight frame adds h I/d,
entrywise, as asserted in the renewal step. -/
theorem frame_kick_second_moment {d : ℕ} {L : Type*} [Fintype L]
    (h : ℝ) (hh : 0 ≤ h) (u : L → KickVec d) (z : KickVec d) (w : L → ℂ)
    (ha : ∀ a, amplitude (u a) z ≠ 0) (hw : ∑ a, w a = 1)
    (i j : Fin d)
    (tight : ∑ a, w a * (u a i * conj (u a j)) =
      (if i = j then (1 : ℂ) else 0)/(d : ℂ)) :
    (∑ a, w a * ((kickPlus h (u a) z i * conj (kickPlus h (u a) z j) +
      kickMinus h (u a) z i * conj (kickMinus h (u a) z j)) / 2)) =
      z i * conj (z j) + (h : ℂ) * ((if i = j then (1 : ℂ) else 0)/(d : ℂ)) := by
  simp_rw [kick_pair_second_moment h hh _ z (ha _) i j, mul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_mul, hw, one_mul]
  congr 1
  rw [← tight, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun a _ => by ring)

end WernerThreshold

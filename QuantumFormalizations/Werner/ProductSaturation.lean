module

public import QuantumFormalizations.Werner.FiniteResponse

/-! Determinism of the relevant signs at critical local scores. -/

@[expose] public section

noncomputable section
open MeasureTheory Filter
open scoped BigOperators
namespace WernerThreshold

def qubitOutcomeSign (a : Fin 2) : ℝ := if a=0 then 1 else -1

theorem qubitOutcomeSign_abs (a : Fin 2) : |qubitOutcomeSign a|=1 := by
  by_cases h : a=0 <;> simp [qubitOutcomeSign,h]

theorem weighted_signed_gap_eq {J : Type*} [Fintype J]
    (p : J → ℝ) (z : J → ℝ) (t : ℝ) (hp : ∀ j, 0≤p j)
    (hz : ∀ j, -|t|≤z j) (hpe : (∑ j, p j)=1)
    (h : (∑ j, p j*z j) = -|t|) :
    ∀ j, 0<p j → z j = -|t| := by
  have hs : (∑ j, p j*(z j+|t|)) = 0 := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, h, hpe, one_mul,
      neg_add_cancel]
  intro j hj
  have h0 (k : J) : 0≤p k*(z k+|t|) := mul_nonneg (hp k) (by linarith [hz k])
  have he : p j*(z j+|t|)=0 := le_antisymm
    (hs ▸ (Finset.single_le_sum (fun k _ => h0 k) (Finset.mem_univ j))) (h0 j)
  have he' := (mul_eq_zero.mp he).resolve_left hj.ne'
  linarith

theorem saturated_product_point {p : Fin 2 × Fin 2 → ℝ} (hp : ∀ j, 0≤p j)
    (hpe : (∑ j,p j)=1) (x y : ℝ)
    (hx : (∑ j, p j*(qubitOutcomeSign j.1*x))= -|x|)
    (hy : (∑ j, p j*(qubitOutcomeSign j.2*y))= -|y|) :
    (∑ j, p j*((qubitOutcomeSign j.1*x)*(qubitOutcomeSign j.2*y))) = |x*y| := by
  have sign_bound (a : Fin 2) (t : ℝ) : -|t|≤qubitOutcomeSign a*t := by
    calc
      _ = -|qubitOutcomeSign a*t| := by rw [abs_mul, qubitOutcomeSign_abs, one_mul]
      _ ≤ _ := neg_abs_le _
  have hx' := weighted_signed_gap_eq p _ x hp (fun j => sign_bound j.1 x) hpe hx
  have hy' := weighted_signed_gap_eq p _ y hp (fun j => sign_bound j.2 y) hpe hy
  calc
    _ = ∑ j, p j*(|x| * |y|) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : p j=0
      · simp [hj]
      · rw [hx' j (lt_of_le_of_ne (hp j) (Ne.symm hj)), hy' j (lt_of_le_of_ne (hp j) (Ne.symm hj))]
        ring
    _ = |x*y| := by rw [← Finset.sum_mul, hpe, one_mul, abs_mul]

theorem product_sign_saturation_absolute {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p : Ω → Fin 2 × Fin 2 → ℝ)
    (hp : ∀ x a, 0≤p x a) (hps : ∀ x, (∑ a,p x a)=1)
    (x y : Ω → ℝ) (hix : Integrable (fun z => |x z|) μ) (hiy : Integrable (fun z => |y z|) μ)
    (hx : (∫ z, |x z| ∂μ) = 1/2) (hy : (∫ z, |y z| ∂μ) = 1/2)
    (hqx : Integrable (fun z => ∑ a, p z a*(qubitOutcomeSign a.1*x z)) μ)
    (hqy : Integrable (fun z => ∑ a, p z a*(qubitOutcomeSign a.2*y z)) μ)
    (hX : (∫ z, ∑ a, p z a*(qubitOutcomeSign a.1*x z) ∂μ) = -1/2)
    (hY : (∫ z, ∑ a, p z a*(qubitOutcomeSign a.2*y z) ∂μ) = -1/2)
    (hprod : (∫ z, ∑ a, p z a*((qubitOutcomeSign a.1*x z)*(qubitOutcomeSign a.2*y z)) ∂μ) = 1/4) :
    (∫ z, |x z*y z| ∂μ) = 1/4 := by
  have sign_bound (a : Fin 2) (t : ℝ) : -|t|≤qubitOutcomeSign a*t := by
    calc
      _ = -|qubitOutcomeSign a*t| := by rw [abs_mul, qubitOutcomeSign_abs, one_mul]
      _ ≤ _ := neg_abs_le _
  have hlx (z : Ω) : 0 ≤ (∑ a, p z a*(qubitOutcomeSign a.1*x z)) + |x z| := by
    rw [← sub_neg_eq_add]
    apply sub_nonneg.mpr
    conv_lhs => rw [← one_mul (-|x z|), ← hps z, Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (sign_bound a.1 _) (hp z a)
  have hly (z : Ω) : 0 ≤ (∑ a, p z a*(qubitOutcomeSign a.2*y z)) + |y z| := by
    rw [← sub_neg_eq_add]
    apply sub_nonneg.mpr
    conv_lhs => rw [← one_mul (-|y z|), ← hps z, Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (sign_bound a.2 _) (hp z a)
  have hzx : (∫ z, (∑ a, p z a*(qubitOutcomeSign a.1*x z)) + |x z| ∂μ)=0 := by
    rw [integral_add hqx hix, hX, hx]
    ring
  have hzy : (∫ z, (∑ a, p z a*(qubitOutcomeSign a.2*y z)) + |y z| ∂μ)=0 := by
    rw [integral_add hqy hiy, hY, hy]
    ring
  have hax := (integral_eq_zero_iff_of_nonneg hlx (hqx.add hix)).1 hzx
  have hay := (integral_eq_zero_iff_of_nonneg hly (hqy.add hiy)).1 hzy
  rw [← hprod]
  apply integral_congr_ae
  filter_upwards [hax,hay] with z hx' hy'
  exact (saturated_product_point (hp z) (hps z) (x z) (y z)
    (by change _ + |x z| = 0 at hx'; linarith)
    (by change _ + |y z| = 0 at hy'; linarith)).symm

#print axioms WernerThreshold.product_sign_saturation_absolute
end WernerThreshold

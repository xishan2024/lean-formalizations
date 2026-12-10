import QuantumFormalizations.Werner.PurificationKernelTools
import QuantumFormalizations.Werner.FiniteMomentPerturbation
import Mathlib.Probability.Kernel.CompProdEqIff

/-! Move a signed, moment-zero mass between two finite response outcomes. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped BigOperators MeasureTheory ENNReal
namespace WernerLHS

variable {X L : Type*} [MeasurableSpace X] [Fintype L] [DecidableEq L]

def massMove (p : X → L → ℝ) (δ : X → ℝ) (a b : L) (x : X) (c : L) : ℝ :=
  p x c + (if c=a then δ x else 0) - (if c=b then δ x else 0)

theorem massMove_measurable (p : X → L → ℝ) (δ : X → ℝ)
    (hm : ∀ c, Measurable (fun x => p x c)) (hδ : Measurable δ) (a b c : L) :
    Measurable (fun x => massMove p δ a b x c) := by
  by_cases ha : c=a <;> by_cases hb : c=b <;>
    simp [massMove,ha,hb] <;> measurability

theorem massMove_sum (p : X → L → ℝ) (δ : X → ℝ) (a b : L) (x : X) :
    (∑ c, massMove p δ a b x c) = ∑ c, p x c := by
  simp only [massMove,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,add_sub_cancel_right]

theorem massMove_nonnegative (p : X → L → ℝ) (hp : ∀ x c, 0≤p x c)
    (δ : X → ℝ) (a b : L) (hab : a≠b) (ε : ℝ)
    (hδ : ∀ x, |δ x|≤ε)
    (hout : ∀ x, ¬ (ε≤p x a ∧ ε≤p x b) → δ x=0) :
    ∀ x c, 0≤massMove p δ a b x c := by
  intro x c
  by_cases hs : ε≤p x a ∧ ε≤p x b
  · have hle := abs_le.mp (hδ x)
    by_cases ha : c=a
    · subst c
      simp only [massMove,if_pos rfl,if_true,if_neg hab,sub_zero]
      linarith [hs.1,hle.1]
    · by_cases hb : c=b
      · subst c
        simp only [massMove,if_pos rfl,if_true,if_neg ha,add_zero]
        linarith [hs.2,hle.2]
      · simpa only [massMove,if_neg ha,if_neg hb,add_zero,sub_zero] using hp x c
  · simp [massMove,hout x hs,hp x c]

theorem massMove_flip_average (p : X → L → ℝ) (δ : X → ℝ) (a b : L) (x : X) (c : L) :
    massMove p δ a b x c + massMove p (-δ) a b x c = p x c + p x c := by
  simp only [massMove,Pi.neg_apply]
  split_ifs <;> ring

theorem p_times_integrable (μ : Measure X) (p : X → L → ℝ) (f : X → ℝ)
    (hfi : Integrable f μ) (hp : ∀ x c, 0≤p x c) (hps : ∀ x, (∑ a, p x a)=1)
    (hm : ∀ c, Measurable (fun x => p x c)) (c : L) :
    Integrable (fun x => p x c * f x) μ := by
  refine hfi.norm.mono' ((hm c).aestronglyMeasurable.mul hfi.aestronglyMeasurable) ?_
  filter_upwards [] with x
  have hle : p x c≤1 := by
    rw [← hps x]
    exact Finset.single_le_sum (fun a _ => hp x a) (Finset.mem_univ c)
  rw [norm_mul,Real.norm_of_nonneg (hp x c)]
  exact mul_le_of_le_one_left (norm_nonneg (f x)) hle

theorem massMove_preserves_moment (μ : Measure X) (p : X → L → ℝ) (f δ : X → ℝ)
    (hfi : Integrable f μ) (hp : ∀ x c, 0≤p x c) (hps : ∀ x, (∑ a, p x a)=1)
    (hm : ∀ c, Measurable (fun x => p x c))
    (hδi : Integrable (fun x => δ x*f x) μ) (hδ : (∫ x, δ x*f x ∂μ)=0)
    (a b c : L) :
    (∫ x, massMove p δ a b x c * f x ∂μ) = ∫ x, p x c * f x ∂μ := by
  have hi := p_times_integrable μ p f hfi hp hps hm c
  let f₁ : X → ℝ := if c=a then (fun x => δ x*f x) else 0
  let f₂ : X → ℝ := if c=b then (fun x => δ x*f x) else 0
  have h₁ : Integrable f₁ μ := by by_cases h : c=a <;> simp [f₁,h,hδi]; exact integrable_zero X ℝ μ
  have h₂ : Integrable f₂ μ := by by_cases h : c=b <;> simp [f₂,h,hδi]; exact integrable_zero X ℝ μ
  have h₁' : (∫ x, f₁ x ∂μ)=0 := by by_cases h : c=a <;> simp [f₁,h,hδ]
  have h₂' : (∫ x, f₂ x ∂μ)=0 := by by_cases h : c=b <;> simp [f₂,h,hδ]
  have he : (fun x => massMove p δ a b x c * f x) =
      (fun x => p x c * f x + f₁ x-f₂ x) := by
    funext x
    unfold massMove f₁ f₂
    split_ifs <;> simp [add_mul,sub_mul]
  rw [he]
  have hsub := integral_sub (hi.add h₁) h₂
  change (∫ x, p x c * f x + f₁ x - f₂ x ∂μ) =
    (∫ x, p x c * f x + f₁ x ∂μ) - ∫ x, f₂ x ∂μ at hsub
  rw [hsub,integral_add hi h₁,h₁',h₂',add_zero,sub_zero]

#print axioms WernerLHS.massMove_preserves_moment
end WernerLHS

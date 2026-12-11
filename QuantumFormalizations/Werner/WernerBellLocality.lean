module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.Threshold
public import QuantumFormalizations.Werner.SpinScores

/-! The single-copy Werner local hidden-state model gives a local
hidden-variable model with Bob's Born response for every POVM. -/

@[expose] public section

noncomputable section
open Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix ComplexOrder ComplexConjugate MeasureTheory ENNReal
namespace WernerThreshold

def wernerSphereRay {d : ℕ} (x : WernerSphere d) : Fin d → ℂ :=
  gaussianCartesian d x.val

theorem outer_wernerSphereRay {d : ℕ} (x : WernerSphere d) :
    outer (wernerSphereRay x) = sphereState x := rfl

theorem wernerSphereRay_dot {d : ℕ} (x : WernerSphere d) :
    dotProduct (star (wernerSphereRay x)) (wernerSphereRay x) = 1 := by
  have he := sphereState_trace x
  rw [← outer_wernerSphereRay] at he
  simpa only [dotProduct, Pi.star_apply, Complex.star_def, Matrix.trace, Matrix.diag,
    outer, mul_comm (conj _)] using he

theorem sphere_borelQuadratic_trace {d : ℕ} (A : Local d) (x : WernerSphere d) :
    borelQuadratic A (wernerSphereRay x) = (trace (A * sphereState x)).re := by
  rw [Matrix.trace_mul_comm, ← outer_wernerSphereRay, trace_outer_mul]
  rfl

def sphereBornKernel {d : ℕ} {Y : Type*} [MeasurableSpace Y] (N : BorelPOVM d Y) :
    Kernel (WernerSphere d) Y :=
  ⟨fun x => borelPOVM_quadraticMeasure N (wernerSphereRay x), by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [borelPOVM_quadraticMeasure_apply N _ S hS, sphere_borelQuadratic_trace]
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable
    have he : Continuous (sphereState : WernerSphere d → Local d) :=
      continuous_matrix fun i j => continuous_sphereEntry i j
    apply Complex.continuous_re.comp
    change Continuous (fun x : WernerSphere d => ∑ i : Fin d, (N.effect S * sphereState x : Local d) i i)
    exact continuous_finset_sum _ fun i _ => (continuous_const.matrix_mul he).matrix_elem i i⟩

theorem sphereBornKernel_probability {d : ℕ} {Y : Type*} [MeasurableSpace Y]
    (N : BorelPOVM d Y) : IsMarkovKernel (sphereBornKernel N) := by
  constructor
  intro x
  constructor
  change borelPOVM_quadraticMeasure N (wernerSphereRay x) univ = 1
  rw [borelPOVM_quadraticMeasure_apply _ _ _ MeasurableSet.univ, N.effect_univ,
    borelQuadratic, Matrix.one_mulVec, wernerSphereRay_dot, Complex.one_re, ENNReal.ofReal_one]

theorem sphereBornKernel_toReal {d : ℕ} {Y : Type*} [MeasurableSpace Y]
    (N : BorelPOVM d Y) (x : WernerSphere d) (T : Set Y) (hT : MeasurableSet T) :
    ((sphereBornKernel N) x T).toReal = (trace (N.effect T * sphereState x)).re := by
  change (borelPOVM_quadraticMeasure N (wernerSphereRay x) T).toReal = _
  rw [borelPOVM_quadraticMeasure_apply _ _ _ hT,
    ENNReal.toReal_ofReal (borelQuadratic_nonneg (N.positive T hT) _), sphere_borelQuadratic_trace]

theorem wernerBorn_joint_trace {d : ℕ} (A B : Local d) (ρ : Bipartite d) :
    trace (B * conditional A ρ) = trace (localTensor A B * ρ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conditional, localTensor, Fintype.sum_prod_type]
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem werner_bell_local_all_povms {n : ℕ} (hd : 2≤n+1) (η : ℝ) (hη0 : 0≤η)
    (hη : η ≤ 1-1/((n+1:ℕ):ℝ))
    {O Y : Type*} [MeasurableSpace O] [StandardBorelSpace O] [Nonempty O] [MeasurableSpace Y]
    (M : BorelPOVM (n+1) O) (N : BorelPOVM (n+1) Y) :
    ∃ κ : Kernel (WernerSphere (n+1)) O, IsMarkovKernel κ ∧
      IsMarkovKernel (sphereBornKernel N) ∧
      ∀ S T, MeasurableSet S → MeasurableSet T →
        (trace (localTensor (M.effect S) (N.effect T) * state (n+1) (η:ℂ))).re =
        ∫ x, (κ x S).toReal * ((sphereBornKernel N) x T).toReal ∂wernerSpherePrior n := by
  obtain ⟨κ,hκ,he⟩ := werner_borel_at_visibility hd M η hη0 hη
  letI := hκ
  refine ⟨κ,hκ,sphereBornKernel_probability N,fun S T hS hT => ?_⟩
  simp_rw [sphereBornKernel_toReal N _ T hT]
  have hi (i j : Fin (n+1)) : Integrable (fun x => (κ x S).toReal • sphereEntry i j x)
      (wernerSpherePrior n) :=
    integrable_smul_kernelEvent κ _ ((continuous_sphereEntry i j).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) hS
  have h := integral_real_trace_mul_matrix_entries (wernerSpherePrior n)
    (fun x => (κ x S).toReal • sphereState x) hi (N.effect T)
  have hmat : (Matrix.of fun i j => ∫ x, ((κ x S).toReal • sphereState x) i j ∂wernerSpherePrior n) =
      conditional (M.effect S) (state (n+1) (η:ℂ)) := by
    ext i j
    simpa only [Matrix.smul_apply, Matrix.of_apply, sphereState] using he S hS i j
  rw [hmat, wernerBorn_joint_trace] at h
  symm
  simpa only [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using h

#print axioms WernerThreshold.werner_bell_local_all_povms
end WernerThreshold

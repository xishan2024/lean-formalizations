module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.Visibility
public import QuantumFormalizations.Werner.ComplexPolarization
public import QuantumFormalizations.Werner.WeightedKernel

/-! Continuous positive quadratic sphere probes recover every entry of the
observable matrix measure, without requiring a joint choice of eigenvectors. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators ComplexConjugate Matrix ComplexOrder MeasureTheory ENNReal
namespace WernerThreshold
open WernerLHS

def sphereQuadraticProbe {d : ℕ} (v : Fin d → ℂ) : RayFn (WernerSphere d) :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => (sesqMatrix (sphereState x) v v).re, by
    simp_rw [sesqMatrix_expand, Complex.re_sum]
    apply continuous_finset_sum
    intro i _
    apply continuous_finset_sum
    intro j _
    exact Complex.continuous_re.comp
      ((continuous_const.mul (continuous_sphereEntry i j)).mul continuous_const)⟩

theorem sphereQuadraticProbe_nonneg {d : ℕ} (v : Fin d → ℂ) (x : WernerSphere d) :
    0 ≤ sphereQuadraticProbe v x :=
  (sphereState_posSemidef x).re_dotProduct_nonneg v

def sphereEventMoment {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel (WernerSphere (n+1)) Y) (S : Set Y) : Local (n+1) :=
  fun i j => ∫ x, (κ x S).toReal • sphereEntry i j x ∂wernerSpherePrior n

theorem sphereEventMoment_quadratic {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel (WernerSphere (n+1)) Y) [IsMarkovKernel κ] (S : Set Y) (hS : MeasurableSet S)
    (v : Fin (n+1) → ℂ) :
    sesqMatrix (sphereEventMoment κ S) v v =
      (((weightedOutcome (wernerSpherePrior n ⊗ₘ κ) (sphereQuadraticProbe v) S).toReal : ℝ) : ℂ) := by
  have hg (i j : Fin (n+1)) : Integrable (sphereEntry i j) (wernerSpherePrior n) :=
    (continuous_sphereEntry i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi (i j : Fin (n+1)) : Integrable (fun x => (κ x S).toReal • sphereEntry i j x)
      (wernerSpherePrior n) := integrable_smul_kernelEvent κ _ (hg i j) hS
  unfold sphereEventMoment
  rw [← integral_sesqMatrix _ _ hi,
    weightedOutcome_compProd_event _ _ _ (sphereQuadraticProbe_nonneg v) S hS,
    ← integral_complex_ofReal (μ := wernerSpherePrior n)]
  apply integral_congr_ae
  filter_upwards [] with x
  have hscalar (r : ℝ) : sesqMatrix (r • sphereState x) v v = (r:ℂ) * sesqMatrix (sphereState x) v v := by
    simp only [sesqMatrix_expand, Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  change sesqMatrix ((κ x S).toReal • sphereState x) v v =
    (((κ x S).toReal * (sphereQuadraticProbe v x) : ℝ) : ℂ)
  rw [hscalar, Complex.ofReal_mul]
  rw [show ((sphereQuadraticProbe v x : ℝ) : ℂ) = sesqMatrix (sphereState x) v v from
    sesqMatrix_real_of_nonneg (sphereState_posSemidef x) v]

/-- An exact match of entrywise moments implies equality of the finite scalar
outcome measures for these probes; conversely the scalar probes identify the matrix. -/
theorem sphereEventMoment_eq_of_probes {n : ℕ} {Y : Type*} [MeasurableSpace Y]
    (κ : Kernel (WernerSphere (n+1)) Y) [IsMarkovKernel κ] (S : Set Y) (hS : MeasurableSet S)
    (B : Local (n+1)) (hB : B.PosSemidef)
    (h : ∀ v, (weightedOutcome (wernerSpherePrior n ⊗ₘ κ) (sphereQuadraticProbe v) S).toReal =
      (sesqMatrix B v v).re) : sphereEventMoment κ S = B := by
  apply matrix_ext_of_complex_quadratic
  intro v
  rw [sphereEventMoment_quadratic _ _ hS, h v, sesqMatrix_real_of_nonneg hB]

#print axioms WernerThreshold.sphereEventMoment_quadratic
#print axioms WernerThreshold.sphereEventMoment_eq_of_probes
end WernerThreshold

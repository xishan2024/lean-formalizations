module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.WernerDeterministicPartition
public import QuantumFormalizations.Werner.PureRayPrior

/-! The finite-outcome deterministic response is a partition of pure
rays, not just a partition of their phase representatives. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators Matrix ComplexOrder MeasureTheory
namespace WernerThreshold
open WernerLHS

def rayDensityEntryTest {n : ℕ} (i j : Fin (n+1)) (part : Bool) :
    RayFn (DensitySpace (Fin (n+1))) :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => if part then (x.val i j).re else (x.val i j).im, by
      cases part
      · exact Complex.continuous_im.comp (densityEntry_continuous i j)
      · exact Complex.continuous_re.comp (densityEntry_continuous i j)⟩

theorem werner_critical_finite_ray_partition {n m : ℕ} (hd : 2≤n+1)
    (A : Fin (m+1) → Local (n+1)) (hA : ∀ a, (A a).PosSemidef) (hM : ∑ a, A a=1) :
    ∃ f : DensitySpace (Fin (n+1)) → Fin (m+1), Measurable f ∧
      ∀ a i j, (∫ x in f ⁻¹' {a}, x.val i j ∂wernerPureRayPrior n) =
        conditional (A a) (state (n+1) (critical (n+1))) i j := by
  obtain ⟨κ,hκ,hmat⟩ := finitePOVM_critical_response A hA hM
  letI := hκ
  obtain ⟨k,hk,hkmat⟩ := probability_pushforward_model
    (wernerSpherePrior n) densityOfSphere (densityOfSphere_measurable (n+1)) κ
  letI := hk
  let μ := wernerPureRayPrior n
  let g := fun p : Fin (n+1) × Fin (n+1) × Bool => rayDensityEntryTest p.1 p.2.1 p.2.2
  letI : NullSingletonClass μ := wernerPureRayPrior_noAtoms n (by omega)
  obtain ⟨f,hf,h⟩ := finite_response_purification μ
    (fun k S hS hpos => by
      obtain ⟨E,hE,hdis⟩ := exists_disjoint_positive_compact_pieces μ k S hS
        (pos_iff_ne_zero.mpr hpos)
      exact ⟨E,fun a => (hE a).2.1,fun a => (hE a).2.2.ne',hdis,fun a => (hE a).1⟩) g k
  refine ⟨f,hf,fun a i j => ?_⟩
  have hEntry : Integrable (fun x : DensitySpace (Fin (n+1)) => x.val i j) μ :=
    (densityEntry_continuous i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI : Integrable (fun x => (k x {a}).toReal • x.val i j) μ :=
    integrable_smul_kernelEvent k _ hEntry (measurableSet_singleton a)
  have hS : Integrable (fun x : DensitySpace (Fin (n+1)) => x.val i j) (μ.restrict (f ⁻¹' {a})) :=
    hEntry.integrableOn
  have he : (∫ x, (k x {a}).toReal • x.val i j ∂μ) =
      conditional (A a) (state (n+1) (critical (n+1))) i j :=
    (hkmat a i j).trans ((hmat a i j).trans (criticalEffectEntry_physical hd _ _ _))
  rw [← he]
  apply Complex.ext
  · have he := h a (i,j,true)
    change (∫ x in f ⁻¹' {a}, (x.val i j).re ∂μ) =
      ∫ x, (k x {a}).toReal * (x.val i j).re ∂μ at he
    have hSR : (∫ x in f ⁻¹' {a}, (x.val i j).re ∂μ) =
        (∫ x in f ⁻¹' {a}, x.val i j ∂μ).re := integral_re hS
    have hIR : (∫ x, ((k x {a}).toReal • x.val i j).re ∂μ) =
        (∫ x, (k x {a}).toReal • x.val i j ∂μ).re := integral_re hI
    rw [← hSR, ← hIR]
    simpa [Complex.real_smul,Complex.mul_re] using he
  · have he := h a (i,j,false)
    change (∫ x in f ⁻¹' {a}, (x.val i j).im ∂μ) =
      ∫ x, (k x {a}).toReal * (x.val i j).im ∂μ at he
    have hSI : (∫ x in f ⁻¹' {a}, (x.val i j).im ∂μ) =
        (∫ x in f ⁻¹' {a}, x.val i j ∂μ).im := integral_im hS
    have hII : (∫ x, ((k x {a}).toReal • x.val i j).im ∂μ) =
        (∫ x, (k x {a}).toReal • x.val i j ∂μ).im := integral_im hI
    rw [← hSI, ← hII]
    simpa [Complex.real_smul,Complex.mul_im] using he

#print axioms WernerThreshold.werner_critical_finite_ray_partition
end WernerThreshold

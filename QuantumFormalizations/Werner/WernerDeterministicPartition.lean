module

public import QuantumFormalizations.Werner.FiniteOutcomePurification
public import QuantumFormalizations.Werner.SphereAtomless
public import QuantumFormalizations.Werner.WernerParentPOVM

/-! For finitely many outcomes the pure-ray ensemble can use a measurable
partition with the same critical Werner assemblage. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Matrix
open scoped BigOperators Matrix ComplexOrder MeasureTheory
namespace WernerThreshold
open WernerLHS

def sphereEntryTest {n : ℕ} (i j : Fin (n+1)) (part : Bool) : RayFn (WernerSphere (n+1)) :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun x => if part then (sphereEntry i j x).re else (sphereEntry i j x).im, by
      cases part
      · exact Complex.continuous_im.comp (continuous_sphereEntry i j)
      · exact Complex.continuous_re.comp (continuous_sphereEntry i j)⟩

theorem werner_critical_deterministic_partition {n m : ℕ} (hd : 2≤n+1)
    (A : Fin (m+1) → Local (n+1)) (hA : ∀ a, (A a).PosSemidef)
    (hM : ∑ a, A a=1) :
    ∃ f : WernerSphere (n+1) → Fin (m+1), Measurable f ∧
      ∀ a i j, (∫ x in f ⁻¹' {a}, sphereEntry i j x ∂wernerSpherePrior n) =
        conditional (A a) (state (n+1) (critical (n+1))) i j := by
  obtain ⟨κ,hκ,hmat⟩ := finitePOVM_critical_response A hA hM
  letI := hκ
  let μ := wernerSpherePrior n
  let g := fun p : Fin (n+1) × Fin (n+1) × Bool => sphereEntryTest p.1 p.2.1 p.2.2
  obtain ⟨f,hf,h⟩ := finite_response_purification μ
    (fun k S hS hpos => by
      obtain ⟨E,hE,hdis⟩ := wernerSpherePrior_disjoint_positive_pieces n (by omega) k S hS
        (pos_iff_ne_zero.mpr hpos)
      exact ⟨E,fun a => (hE a).2.1,fun a => (hE a).2.2.ne',hdis,fun a => (hE a).1⟩) g κ
  refine ⟨f,hf,fun a i j => ?_⟩
  have hI : Integrable (fun x => (κ x {a}).toReal • sphereEntry i j x) μ :=
    integrable_smul_kernelEvent κ _ (sphereEntry_integrable i j) (measurableSet_singleton a)
  have hS : Integrable (sphereEntry i j) (μ.restrict (f ⁻¹' {a})) :=
    (sphereEntry_integrable (n:=n) i j).integrableOn
  have he : (∫ x, (κ x {a}).toReal • sphereEntry i j x ∂μ) =
      conditional (A a) (state (n+1) (critical (n+1))) i j :=
    (hmat a i j).trans (criticalEffectEntry_physical hd _ _ _)
  rw [← he]
  apply Complex.ext
  · have he := h a (i,j,true)
    change (∫ x in f ⁻¹' {a}, (sphereEntry i j x).re ∂μ) =
      ∫ x, (κ x {a}).toReal * (sphereEntry i j x).re ∂μ at he
    have hSR : (∫ x in f ⁻¹' {a}, (sphereEntry i j x).re ∂μ) =
        (∫ x in f ⁻¹' {a}, sphereEntry i j x ∂μ).re := integral_re hS
    have hIR : (∫ x, ((κ x {a}).toReal • sphereEntry i j x).re ∂μ) =
        (∫ x, (κ x {a}).toReal • sphereEntry i j x ∂μ).re := integral_re hI
    rw [← hSR, ← hIR]
    simpa [Complex.real_smul,Complex.mul_re] using he
  · have he := h a (i,j,false)
    change (∫ x in f ⁻¹' {a}, (sphereEntry i j x).im ∂μ) =
      ∫ x, (κ x {a}).toReal * (sphereEntry i j x).im ∂μ at he
    have hSI : (∫ x in f ⁻¹' {a}, (sphereEntry i j x).im ∂μ) =
        (∫ x in f ⁻¹' {a}, sphereEntry i j x ∂μ).im := integral_im hS
    have hII : (∫ x, ((κ x {a}).toReal • sphereEntry i j x).im ∂μ) =
        (∫ x, (κ x {a}).toReal • sphereEntry i j x ∂μ).im := integral_im hI
    rw [← hSI, ← hII]
    simpa [Complex.real_smul,Complex.mul_im] using he

#print axioms WernerThreshold.werner_critical_deterministic_partition
end WernerThreshold

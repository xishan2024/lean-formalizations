module

public import QuantumFormalizations.Werner.TwinSteering

/-! Symmetric marginal identities for the second factor. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Filter
open scoped BigOperators ComplexOrder Matrix
namespace WernerThreshold
open WernerProjective

def traceLeft {d : ℕ} (A : Bipartite d) : Local d :=
  fun i j => ∑ k, A (k,i) (k,j)

theorem traceLeft_swap {d : ℕ} (A : Bipartite d) :
    traceLeft A = traceRight (A.submatrix Prod.swap Prod.swap) := rfl

theorem traceLeft_posSemidef {d : ℕ} (A : Bipartite d) (hA : A.PosSemidef) :
    (traceLeft A).PosSemidef := traceRight_posSemidef _ (hA.submatrix Prod.swap)

theorem trace_traceLeft {d : ℕ} (A : Bipartite d) : (traceLeft A).trace = A.trace := by
  rw [traceLeft_swap, trace_traceRight]
  exact Equiv.sum_comp (Equiv.prodComm (Fin d) (Fin d)) (fun i => A i i)

theorem traceLeft_measurable {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (τ : Ω → Bipartite d) (hm : @Measurable Ω (Twin d → Twin d → ℂ) _ _ τ) :
    @Measurable Ω (Fin d → Fin d → ℂ) _ _ (traceLeft ∘ τ) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  change Measurable (fun x => ∑ k : Fin d, τ x (k,i) (k,j))
  exact Finset.measurable_sum Finset.univ fun k _ =>
    (measurable_pi_apply (k,j)).comp ((measurable_pi_apply (k,i)).comp hm)

theorem traceLeft_tensor {d : ℕ} (A B : Local d) :
    traceLeft (localTensor A B) = A.trace • B := by
  ext i j
  change (∑ k, A k k * B i j) = (∑ k, A k k) * B i j
  rw [← Finset.sum_mul]

theorem traceLeft_twin_basis {d : ℕ} (hd : 2≤d) (η : ℂ) (A : Local d) :
    traceLeft (twinConditional (localTensor 1 A) (twinState (state d η))) =
      conditional A (state d η) := by
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [twinConditional_tensor, traceLeft_tensor, state_marginal hd, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, smul_eq_mul, inv_mul_cancel₀ hn, one_smul]

theorem twin_first_is_basis_model {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 2≤d)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (τ : Ω → Bipartite d)
    (hm : @Measurable Ω (Twin d → Twin d → ℂ) _ _ τ)
    (hτ : ∀ x, (τ x).PosSemidef) (htr : ∀ x, (τ x).trace=1)
    (hlocal : ∀ U : UnitaryMatrices d, ∃ κ : Kernel Ω (Fin d), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) =
        twinConditional (localTensor (basisProjector U a) 1)
          (twinState (state d (critical d))) i j) :
    ∀ U : UnitaryMatrices d, ∃ κ : Kernel Ω (Fin d), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • traceRight (τ x) i j ∂μ) =
        conditional (basisProjector U a) (state d (critical d)) i j := by
  intro U
  obtain ⟨κ,hκ,he⟩ := hlocal U
  letI := hκ
  refine ⟨κ,hκ,fun a i j => ?_⟩
  simp only [traceRight, Finset.smul_sum]
  rw [integral_finset_sum _ (fun k _ => integrable_smul_kernelEvent κ _
    (twin_entries_integrable μ τ hm hτ htr (i,k) (j,k)) (measurableSet_singleton a))]
  simp_rw [he]
  exact congrArg (fun A : Local d => A i j) (traceRight_twin_basis hd _ _)

theorem twin_second_is_basis_model {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (hd : 2≤d)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (τ : Ω → Bipartite d)
    (hm : @Measurable Ω (Twin d → Twin d → ℂ) _ _ τ)
    (hτ : ∀ x, (τ x).PosSemidef) (htr : ∀ x, (τ x).trace=1)
    (hlocal : ∀ U : UnitaryMatrices d, ∃ κ : Kernel Ω (Fin d), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) =
        twinConditional (localTensor 1 (basisProjector U a))
          (twinState (state d (critical d))) i j) :
    ∀ U : UnitaryMatrices d, ∃ κ : Kernel Ω (Fin d), IsMarkovKernel κ ∧
      ∀ a i j, (∫ x, (κ x {a}).toReal • traceLeft (τ x) i j ∂μ) =
        conditional (basisProjector U a) (state d (critical d)) i j := by
  intro U
  obtain ⟨κ,hκ,he⟩ := hlocal U
  letI := hκ
  refine ⟨κ,hκ,fun a i j => ?_⟩
  simp only [traceLeft, Finset.smul_sum]
  rw [integral_finset_sum _ (fun k _ => integrable_smul_kernelEvent κ _
    (twin_entries_integrable μ τ hm hτ htr (k,i) (k,j)) (measurableSet_singleton a))]
  simp_rw [he]
  exact congrArg (fun A : Local d => A i j) (traceLeft_twin_basis hd _ _)

theorem pure_traceRight_implies_tensor_marginals {d : ℕ} (A : Bipartite d)
    (hA : A.PosSemidef) (htr : A.trace=1)
    (v : Fin d → ℂ) (hv : (∑ j, Complex.normSq (v j))=1)
    (h : traceRight A=outer v) :
    A=localTensor (traceRight A) (traceLeft A) := by
  obtain ⟨B,hB,hfact⟩ := pure_marginal_factors A hA v hv h
  have ht := trace_product_factor A v hv B hfact
  have hW : A=localTensor (outer v) B := by
    ext ⟨i,k⟩ ⟨j,l⟩
    exact hfact i k j l
  have hleft : traceLeft A=B := by
    rw [hW, traceLeft_tensor]
    have htv : (outer v).trace=1 := by
      simp [outer, Matrix.trace, Complex.mul_conj, ← Complex.ofReal_sum, hv]
    rw [htv, one_smul]
  rw [h,hleft]
  exact hW

#print axioms WernerThreshold.twin_second_is_basis_model
end WernerThreshold

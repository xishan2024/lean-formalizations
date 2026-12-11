module

public import QuantumFormalizations.Werner.QubitPauli
public import QuantumFormalizations.Werner.ProductSaturation
public import QuantumFormalizations.Werner.TwoCopyWitness
public import QuantumFormalizations.Werner.TwinSteering

/-! Single-axis and product-axis scores of the physical critical qubit state. -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
namespace WernerThreshold

theorem spin_conditional_trace (u : Fin 3 → ℝ) (a : Fin 2) :
    (conditional (spinEffect u a) (state 2 (critical 2))).trace=1/2 := by
  rw [spinEffect_critical, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    spin_trace, Matrix.trace_one]
  norm_num

theorem spin_conditional_spin_trace (u : Fin 3 → ℝ) (hu : dotProduct u u=1) (a : Fin 2) :
    (spin u * conditional (spinEffect u a) (state 2 (critical 2))).trace =
      -((qubitOutcomeSign a):ℂ)/4 := by
  rw [spinEffect_critical, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_one,
    spin_sq u hu, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    spin_trace, Matrix.trace_one]
  by_cases h : a=0 <;> norm_num [qubitOutcomeSign,h]

theorem tensor_trace_mul {d : ℕ} (A B C D : Local d) :
    (localTensor A B * localTensor C D).trace = (A*C).trace*(B*D).trace := by
  change (tensorMatrix A B * tensorMatrix C D).trace = _
  rw [tensorMatrix_mul, tensorMatrix_trace]

theorem spin_product_conditional_traces (u v : Fin 3 → ℝ)
    (hu : dotProduct u u=1) (hv : dotProduct v v=1) (a b : Fin 2) :
    let σ := twinConditional (localTensor (spinEffect u a) (spinEffect v b))
      (twinState (state 2 (critical 2)))
    (localTensor (spin u) 1 * σ).trace = -((qubitOutcomeSign a):ℂ)/8 ∧
    (localTensor 1 (spin v) * σ).trace = -((qubitOutcomeSign b):ℂ)/8 ∧
    (localTensor (spin u) (spin v) * σ).trace =
      ((qubitOutcomeSign a * qubitOutcomeSign b : ℝ) : ℂ)/16 := by
  dsimp only
  rw [twinConditional_tensor]
  simp only [tensor_trace_mul, one_mul, spin_conditional_trace, spin_conditional_spin_trace _ hu,
    spin_conditional_spin_trace _ hv, Complex.ofReal_mul]
  constructor
  · ring
  constructor <;> ring

theorem spin_trace_product_real (u : Fin 3 → ℝ) (A : Local 2) (hA : A.IsHermitian) :
    (trace (spin u * A)).im = 0 := by
  have hconj : conj (trace (spin u * A)) = trace (spin u * A) := by
    change star (trace (spin u * A)) = _
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      hA.eq, (spin_hermitian u).eq, Matrix.trace_mul_comm]
  have he := congrArg Complex.im hconj
  simp only [Complex.conj_im] at he
  linarith

theorem integral_trace_mul_matrix_entries {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (A : Ω → Matrix J J ℂ) (hA : ∀ i j, Integrable (fun x => A x i j) μ)
    (T : Matrix J J ℂ) :
    (∫ x, trace (T*A x) ∂μ) = trace (T*(Matrix.of fun i j => ∫ x, A x i j ∂μ)) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum Finset.univ
    (f := fun (i : J) (x : Ω) => ∑ j : J, T i j * A x j i)
    (fun i _ => integrable_finsetSum _ (fun j _ => (hA j i).const_mul _))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum Finset.univ (f := fun (j : J) (x : Ω) => T i j * A x j i)
    (fun j _ => (hA j i).const_mul _)]
  simp only [integral_const_mul]

theorem integral_real_trace_mul_matrix_entries {Ω J : Type*} [MeasurableSpace Ω] [Fintype J]
    (μ : Measure Ω) (A : Ω → Matrix J J ℂ) (hA : ∀ i j, Integrable (fun x => A x i j) μ)
    (T : Matrix J J ℂ) :
    (∫ x, (trace (T*A x)).re ∂μ) =
      (trace (T*(Matrix.of fun i j => ∫ x, A x i j ∂μ))).re := by
  have hf : Integrable (fun x => trace (T*A x)) μ := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => (hA j i).const_mul _))
  have hh : (∫ x, (trace (T*A x)).re ∂μ) = (∫ x, trace (T*A x) ∂μ).re := integral_re hf
  rw [hh, integral_trace_mul_matrix_entries μ A hA]

theorem probability_kernel_sum_singletons {Ω L : Type*} [MeasurableSpace Ω]
    [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    (κ : Kernel Ω L) [IsMarkovKernel κ] (x : Ω) :
    (∑ a, (κ x {a}).toReal)=1 := by
  rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top _ _)]
  have h := sum_measure_singleton (μ:=κ x) (s:=(Finset.univ : Finset L))
  simpa using congrArg ENNReal.toReal h

theorem product_physical_score {Ω L : Type*} [MeasurableSpace Ω] [MeasurableSpace L]
    [MeasurableSingletonClass L]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (τ : Ω → Bipartite 2)
    (hm : @Measurable Ω (Twin 2 → Twin 2 → ℂ) _ _ τ)
    (hτ : ∀ x, (τ x).PosSemidef) (htr : ∀ x, (τ x).trace=1)
    (κ : Kernel Ω L) [IsMarkovKernel κ]
    (σ : L → Bipartite 2) (hσ : ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ)=σ a i j)
    (a : L) (T : Bipartite 2) :
    (∫ x, (κ x {a}).toReal * (trace (T * τ x)).re ∂μ) = (trace (T * σ a)).re := by
  have hi (i j) : Integrable (fun x => (κ x {a}).toReal • τ x i j) μ :=
    integrable_smul_kernelEvent κ _ (twin_entries_integrable μ τ hm hτ htr i j) (measurableSet_singleton a)
  have he := integral_real_trace_mul_matrix_entries μ
    (fun x => (κ x {a}).toReal • τ x) hi T
  have htarget : (Matrix.of fun i j => ∫ x, ((κ x {a}).toReal • τ x) i j ∂μ) = σ a := by
    ext i j
    simpa only [Matrix.smul_apply, Matrix.of_apply] using hσ a i j
  rw [htarget] at he
  simpa only [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using he

#print axioms WernerThreshold.spin_product_conditional_traces
#print axioms WernerThreshold.product_physical_score
end WernerThreshold

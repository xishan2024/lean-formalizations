import QuantumFormalizations.Werner.Algebra
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace WernerThreshold
open scoped BigOperators ComplexConjugate Matrix ComplexOrder

abbrev Twin (d : ℕ) := Fin d × Fin d
abbrev TwinState (d : ℕ) := Matrix (Twin d × Twin d) (Twin d × Twin d) ℂ

/-- Tensor product of the two independent Werner-pair states, reordered as A₁A₂:B₁B₂. -/
noncomputable def twinState {d : ℕ} (ρ : Bipartite d) : TwinState d :=
  fun p q => ρ (p.1.1,p.2.1) (q.1.1,q.2.1) * ρ (p.1.2,p.2.2) (q.1.2,q.2.2)

noncomputable def twinConditional {d : ℕ} (M : Bipartite d) (ρ : TwinState d) : Bipartite d :=
  fun b b' => ∑ a : Twin d, ∑ a' : Twin d, M a a' * ρ (a',b) (a,b')

noncomputable def localTensor {d : ℕ} (M N : Local d) : Bipartite d :=
  fun p q => M p.1 q.1 * N p.2 q.2

theorem twinConditional_tensor {d : ℕ} (M N : Local d) (ρ : Bipartite d) :
    twinConditional (localTensor M N) (twinState ρ) =
      localTensor (conditional M ρ) (conditional N ρ) := by
  ext b b'
  simp only [twinConditional, twinState, localTensor, conditional, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a' _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro k' _
  ring

theorem twinConditional_add {d : ℕ} (M N : Bipartite d) (ρ : TwinState d) :
    twinConditional (M+N) ρ = twinConditional M ρ + twinConditional N ρ := by
  ext p q
  simp [twinConditional, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem twinConditional_smul {d : ℕ} (c : ℂ) (M : Bipartite d) (ρ : TwinState d) :
    twinConditional (c • M) ρ = c • twinConditional M ρ := by
  ext p q
  simp only [twinConditional, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

noncomputable def matrixUnit {d : ℕ} (a b : Fin d) : Local d :=
  fun i j => if i=a ∧ j=b then 1 else 0

theorem trace_matrixUnit {d : ℕ} (a b : Fin d) :
    (matrixUnit a b).trace = if a=b then (1:ℂ) else 0 := by
  by_cases h : a=b
  · subst b
    simp [Matrix.trace, Matrix.diag, matrixUnit]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro i _
    change (if i=a ∧ i=b then (1:ℂ) else 0) = _
    rw [if_neg (fun hi => h (hi.1.symm.trans hi.2))]

/-- A Bell projector on the 0,1 levels, viewed as a physical effect on A₁A₂. -/
noncomputable def bellEffect (n : ℕ) : Bipartite (n+2) :=
  (1/2 : ℂ) • (((localTensor (matrixUnit 0 0) (matrixUnit 0 0) +
    localTensor (matrixUnit 0 1) (matrixUnit 0 1)) +
    localTensor (matrixUnit 1 0) (matrixUnit 1 0)) +
    localTensor (matrixUnit 1 1) (matrixUnit 1 1))

noncomputable def bellSigma (n : ℕ) : Bipartite (n+2) :=
  twinConditional (bellEffect n) (twinState (state (n+2) (critical (n+2))))

noncomputable def witnessC (d : ℕ) : ℂ := 1 + 1/(d : ℂ)

private theorem scaled_conditional_matrixUnit {d : ℕ} (hd : 2 ≤ d) (a b i j : Fin d) :
    (d : ℂ)^2 * conditional (matrixUnit a b) (state d (critical d)) i j =
      witnessC d * (if a=b then 1 else 0) * (if i=j then 1 else 0) -
        (if i=a ∧ j=b then 1 else 0) := by
  have h0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  rw [conditional_critical hd]
  simp only [trace_matrixUnit, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    smul_eq_mul, matrixUnit, witnessC]
  field_simp <;> ring

private theorem scale_bellSigma (n : ℕ) (p q : Twin (n+2)) :
    ((n+2 : ℕ) : ℂ)^4 * bellSigma n p q =
      (1/2 : ℂ) * (
        (((n+2 : ℕ) : ℂ)^2 * conditional (matrixUnit 0 0) (state (n+2) (critical (n+2))) p.1 q.1) *
          (((n+2 : ℕ) : ℂ)^2 * conditional (matrixUnit 0 0) (state (n+2) (critical (n+2))) p.2 q.2) +
        (((n+2 : ℕ) : ℂ)^2 * conditional (matrixUnit 0 1) (state (n+2) (critical (n+2))) p.1 q.1) *
          (((n+2 : ℕ) : ℂ)^2 * conditional (matrixUnit 0 1) (state (n+2) (critical (n+2))) p.2 q.2) +
        (((n+2 : ℕ) : ℂ)^2 * conditional (matrixUnit 1 0) (state (n+2) (critical (n+2))) p.1 q.1) *
          (((n+2 : ℕ) : ℂ)^2 * conditional (matrixUnit 1 0) (state (n+2) (critical (n+2))) p.2 q.2) +
        (((n+2 : ℕ) : ℂ)^2 * conditional (matrixUnit 1 1) (state (n+2) (critical (n+2))) p.1 q.1) *
          (((n+2 : ℕ) : ℂ)^2 * conditional (matrixUnit 1 1) (state (n+2) (critical (n+2))) p.2 q.2)) := by
  simp only [bellSigma, bellEffect, twinConditional_add, twinConditional_smul, twinConditional_tensor,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, localTensor]
  ring

def bitEmbed (n : ℕ) : Fin 2 → Fin (n+2) := Fin.castLE (by omega)

@[simp] theorem bitEmbed_zero (n : ℕ) : bitEmbed n 0 = 0 := rfl
@[simp] theorem bitEmbed_one (n : ℕ) : bitEmbed n 1 = 1 := by
  apply Fin.ext
  simp [bitEmbed]

def qubitBlock (n : ℕ) (p : Fin 2 × Fin 2) : Twin (n+2) :=
  (bitEmbed n p.1, bitEmbed n p.2)

/-- Restricted two-copy assemblage in the four-dimensional active block. -/
theorem bellSigma_block (n : ℕ) (p q : Fin 2 × Fin 2) :
    ((n+2 : ℕ) : ℂ)^4 * bellSigma n (qubitBlock n p) (qubitBlock n q) =
      (witnessC (n+2)^2-witnessC (n+2)) *
        (if p=q then (1:ℂ) else 0) + bellEffect n (qubitBlock n p) (qubitBlock n q) := by
  rw [scale_bellSigma]
  simp_rw [scaled_conditional_matrixUnit (by omega : 2 ≤ n+2)]
  obtain ⟨i,j⟩ := p
  obtain ⟨k,l⟩ := q
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bellEffect, localTensor, matrixUnit, qubitBlock, Prod.ext_iff, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul] <;> ring

/-- Transpose only the Bob₂ matrix index. -/
def partialTranspose₂ {d : ℕ} (B : Bipartite d) : Bipartite d :=
  fun p q => B (p.1,q.2) (q.1,p.2)

/-- Expectation in the normalized two-level singlet (|01⟩ − |10⟩)/√2. -/
noncomputable def singletExpectation {n : ℕ} (B : Bipartite (n+2)) : ℂ :=
  (1/2 : ℂ) * (B (0,1) (0,1) + B (1,0) (1,0) - B (0,1) (1,0) - B (1,0) (0,1))

private theorem bellSigma_scaled_diagonal01 (n : ℕ) :
    ((n+2 : ℕ) : ℂ)^4 * bellSigma n (0,1) (0,1) =
      witnessC (n+2)^2-witnessC (n+2) := by
  simpa [qubitBlock, Prod.ext_iff, bellEffect, localTensor, matrixUnit, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul] using bellSigma_block n (0,1) (0,1)

private theorem bellSigma_scaled_diagonal10 (n : ℕ) :
    ((n+2 : ℕ) : ℂ)^4 * bellSigma n (1,0) (1,0) =
      witnessC (n+2)^2-witnessC (n+2) := by
  simpa [qubitBlock, Prod.ext_iff, bellEffect, localTensor, matrixUnit, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul] using bellSigma_block n (1,0) (1,0)

private theorem bellSigma_scaled_offDiagonal00_11 (n : ℕ) :
    ((n+2 : ℕ) : ℂ)^4 * bellSigma n (0,0) (1,1) = 1/2 := by
  simpa [qubitBlock, Prod.ext_iff, bellEffect, localTensor, matrixUnit, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul] using bellSigma_block n (0,0) (1,1)

private theorem bellSigma_scaled_offDiagonal11_00 (n : ℕ) :
    ((n+2 : ℕ) : ℂ)^4 * bellSigma n (1,1) (0,0) = 1/2 := by
  simpa [qubitBlock, Prod.ext_iff, bellEffect, localTensor, matrixUnit, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul] using bellSigma_block n (1,1) (0,0)

/-- Exact physical two-copy Bell-outcome witness, Eq. (13) of Zhang–Chen. -/
theorem eq13_exact (n : ℕ) :
    ((n+2 : ℕ) : ℂ)^4 * singletExpectation (partialTranspose₂ (bellSigma n)) =
      (((n+2 : ℕ) : ℂ)+1)/((n+2 : ℕ) : ℂ)^2 - 1/2 := by
  unfold singletExpectation partialTranspose₂
  dsimp only
  rw [show ∀ (a b c d r : ℂ), r * ((1/2) * (a+b-c-d)) =
      (1/2) * (r*a+r*b-r*c-r*d) by intros; ring]
  rw [bellSigma_scaled_diagonal01, bellSigma_scaled_diagonal10,
    bellSigma_scaled_offDiagonal00_11, bellSigma_scaled_offDiagonal11_00]
  have h0 : ((n+2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  unfold witnessC
  field_simp <;> ring

theorem eq13_negativity (n : ℕ) (hn : 1 ≤ n) :
    (singletExpectation (partialTranspose₂ (bellSigma n))).re < 0 := by
  have h := congrArg Complex.re (eq13_exact n)
  have hd : (3:ℝ) ≤ ((n+2 : ℕ) : ℝ) := by exact_mod_cast (show 3≤n+2 by omega)
  have hp : (0:ℝ) < ((n+2 : ℕ) : ℝ)^4 := by positivity
  change ((((n+2 : ℕ) : ℂ)^4) * _).re = _ at h
  have hdcast : ((n+2 : ℕ) : ℂ)^4 = ((((n+2 : ℕ) : ℝ)^4 : ℝ) : ℂ) := by push_cast; rfl
  rw [hdcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
  have H : (((n+2 : ℕ) : ℂ)+1)/((n+2 : ℕ) : ℂ)^2 - 1/2 =
      (((((n+2 : ℕ) : ℝ)+1)/((n+2 : ℕ) : ℝ)^2 - 1/2 : ℝ) : ℂ) := by push_cast; rfl
  rw [H, Complex.ofReal_re] at h
  have hn' : (((n+2 : ℕ) : ℝ)+1)/((n+2 : ℕ) : ℝ)^2 - 1/2 < 0 := by
    apply sub_neg.mpr
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [sq_nonneg (((n+2 : ℕ) : ℝ)-3)]
  by_contra! hbad
  exact (not_lt_of_ge (mul_nonneg hp.le hbad)) (h.trans_lt hn')

private def basisTwin {d : ℕ} (u : Twin d) : Twin d → ℂ := Pi.single u 1

private noncomputable def normalizedTwoLevels (u v : Twin (n+2)) (sign : ℂ) :
    Twin (n+2) → ℂ :=
  ((Real.sqrt 2)⁻¹ : ℝ) • (basisTwin u + sign • basisTwin v)

noncomputable def bellVector (n : ℕ) : Twin (n+2) → ℂ :=
  normalizedTwoLevels (0,0) (1,1) 1

noncomputable def singletVector (n : ℕ) : Twin (n+2) → ℂ :=
  normalizedTwoLevels (0,1) (1,0) (-1)

private theorem realSqrtTwoInv_sq : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ))^2 = 1/2 := by
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  push_cast
  ring

theorem singletExpectation_quadratic {n : ℕ} (B : Bipartite (n+2)) :
    singletExpectation B = dotProduct (star (singletVector n)) (B *ᵥ singletVector n) := by
  let u : Twin (n+2) := (0,1)
  let v : Twin (n+2) := (1,0)
  let r : ℝ := (Real.sqrt 2)⁻¹
  have hstar (a : Twin (n+2)) : star (basisTwin a) = basisTwin a := by
    ext t
    by_cases h : t=a
    · subst t; simp [basisTwin]
    · simp [basisTwin, h, Pi.single_eq_of_ne]
  have hv : singletVector n = (r : ℂ) • (basisTwin u - basisTwin v) := by
    funext j
    simp [singletVector, normalizedTwoLevels, u, v, r, sub_eq_add_neg, Complex.real_smul] <;> ring
  have hc : star (r : ℂ) = (r : ℂ) := by simp
  rw [hv, star_smul, hc, star_sub, hstar, hstar, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul, smul_eq_mul, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    dotProduct_sub]
  simp only [basisTwin, single_dotProduct, one_mul, Matrix.mulVec_single_one]
  rw [← mul_assoc, ← pow_two, show (r:ℂ)^2 = 1/2 from realSqrtTwoInv_sq]
  simp [singletExpectation, u, v]
  ring

theorem eq13_not_PPT (n : ℕ) (hn : 1 ≤ n) :
    ¬ (partialTranspose₂ (bellSigma n)).PosSemidef := by
  intro h
  exact (not_lt_of_ge
    (show 0 ≤ (singletExpectation (partialTranspose₂ (bellSigma n))).re from by
      rw [singletExpectation_quadratic]
      exact h.re_dotProduct_nonneg (singletVector n))) (eq13_negativity n hn)

private theorem bellVector_apply (n : ℕ) (p : Twin (n+2)) :
    bellVector n p = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      (if p=(0,0) then 1 else if p=(1,1) then 1 else 0) := by
  have h01 : ((0,0) : Twin (n+2)) ≠ (1,1) := by simp [Prod.ext_iff]
  by_cases h0 : p=(0,0)
  · subst p
    simp [bellVector, normalizedTwoLevels, basisTwin, Pi.single_eq_of_ne, h01, Complex.real_smul]
  · by_cases h1 : p=(1,1)
    · subst p
      simp [bellVector, normalizedTwoLevels, basisTwin, Pi.single_eq_of_ne, h01.symm, Complex.real_smul]
    · simp only [bellVector, normalizedTwoLevels, basisTwin, Pi.smul_apply, Pi.add_apply,
        Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, smul_zero, add_zero, if_neg h0, if_neg h1, mul_zero]

private theorem tensor_units_same (n : ℕ) (a b : Fin (n+2)) (p q : Twin (n+2)) :
    localTensor (matrixUnit a b) (matrixUnit a b) p q =
      if p=(a,a) ∧ q=(b,b) then 1 else 0 := by
  simp only [localTensor, matrixUnit, Prod.ext_iff, Prod.fst, Prod.snd]
  by_cases h₁ : p.1=a <;> by_cases h₂ : p.2=a <;> by_cases h₃ : q.1=b <;> by_cases h₄ : q.2=b <;>
    simp [h₁,h₂,h₃,h₄]

/-- The advertised effect is the outer product of the normalized Bell vector. -/
theorem bellEffect_outer (n : ℕ) :
    bellEffect n = fun p q => bellVector n p * conj (bellVector n q) := by
  ext p q
  simp only [bellEffect, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, tensor_units_same,
    bellVector_apply]
  have h01 : ((0,0) : Twin (n+2)) ≠ (1,1) := by simp [Prod.ext_iff]
  by_cases hp : p=(0,0) <;> by_cases hp' : p=(1,1) <;>
    by_cases hq : q=(0,0) <;> by_cases hq' : q=(1,1)
  all_goals try (exfalso; exact h01 (by first | exact hp.symm.trans hp' | exact hq.symm.trans hq'))
  all_goals
    simp only [hp,hp',hq,hq', h01, h01.symm, true_and, false_and, and_true, and_false, if_true, if_false,
      add_zero, zero_add, mul_zero, zero_mul, mul_one, map_zero, Complex.conj_ofReal,
      ← pow_two, realSqrtTwoInv_sq, zero_pow (by norm_num : (2:ℕ) ≠ 0)]

theorem bellVector_normalized (n : ℕ) :
    (∑ p, conj (bellVector n p) * bellVector n p) = 1 := by
  have h01 : ((0,0) : Twin (n+2)) ≠ (1,1) := by simp [Prod.ext_iff]
  have ht (p : Twin (n+2)) :
      conj (bellVector n p) * bellVector n p =
        (if p=(0,0) then (1/2 : ℂ) else 0) + (if p=(1,1) then (1/2 : ℂ) else 0) := by
    by_cases h0 : p=(0,0)
    · subst p
      simp only [bellVector_apply, h01, eq_self_iff_true, if_true, if_false, mul_one, add_zero,
        Complex.conj_ofReal, ← pow_two, realSqrtTwoInv_sq]
    · by_cases h1 : p=(1,1)
      · subst p
        simp only [bellVector_apply, h01.symm, eq_self_iff_true, if_true, if_false, mul_one, zero_add,
          Complex.conj_ofReal, ← pow_two, realSqrtTwoInv_sq]
      · simp only [bellVector_apply, if_neg h0, if_neg h1, mul_zero, map_zero, add_zero]
  simp_rw [ht]
  norm_num [Finset.sum_add_distrib]

theorem bellEffect_posSemidef (n : ℕ) : (bellEffect n).PosSemidef := by
  let M : Matrix (Twin (n+2)) (Fin 1) ℂ := fun p _ => bellVector n p
  have he : bellEffect n = M * Mᴴ := by
    rw [bellEffect_outer]
    ext p q
    simp [Matrix.mul_apply, M]
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose M

theorem bellEffect_projection (n : ℕ) : bellEffect n * bellEffect n = bellEffect n := by
  rw [bellEffect_outer]
  ext p q
  rw [Matrix.mul_apply]
  change (∑ k, (bellVector n p * conj (bellVector n k)) *
    (bellVector n k * conj (bellVector n q))) = bellVector n p * conj (bellVector n q)
  calc
    _ = ∑ k, (bellVector n p * conj (bellVector n q)) *
      (conj (bellVector n k) * bellVector n k) := by
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by rw [← Finset.mul_sum, bellVector_normalized, mul_one]

theorem bellEffect_complement_posSemidef (n : ℕ) : (1 - bellEffect n).PosSemidef := by
  let Q := 1 - bellEffect n
  have hQ : Qᴴ = Q := Matrix.isHermitian_one.sub (bellEffect_posSemidef n).1
  have hQQ : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, bellEffect_projection]
    abel
  have hp := Matrix.posSemidef_conjTranspose_mul_self Q
  rwa [hQ,hQQ] at hp

/-- Product matrix on a combined finite index space, with its usual order. -/
noncomputable def tensorMatrix {I J : Type*} (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    Matrix (I × J) (I × J) ℂ := fun p q => A p.1 q.1 * B p.2 q.2

theorem tensorMatrix_mul {I J : Type*} [Fintype I] [Fintype J]
    (A C : Matrix I I ℂ) (B D : Matrix J J ℂ) :
    tensorMatrix A B * tensorMatrix C D = tensorMatrix (A*C) (B*D) := by
  ext p q
  simp only [Matrix.mul_apply, tensorMatrix, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem tensorMatrix_conjTranspose {I J : Type*}
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (tensorMatrix A B)ᴴ = tensorMatrix Aᴴ Bᴴ := by
  ext p q
  simp [tensorMatrix, Matrix.conjTranspose_apply, mul_comm]

theorem tensorMatrix_posSemidef {I J : Type*} [Fintype I] [Fintype J]
    {A : Matrix I I ℂ} {B : Matrix J J ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (tensorMatrix A B).PosSemidef := by
  obtain ⟨C, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hA
  obtain ⟨D, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp hB
  rw [← tensorMatrix_mul, ← tensorMatrix_conjTranspose]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem tensorMatrix_trace {I J : Type*} [Fintype I] [Fintype J]
    (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    (tensorMatrix A B).trace = A.trace * B.trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, tensorMatrix]
  simp_rw [Finset.sum_mul, Finset.mul_sum]

theorem localTensor_posSemidef {d : ℕ} {A B : Local d}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (localTensor A B).PosSemidef :=
  tensorMatrix_posSemidef hA hB

theorem partialTranspose₂_localTensor {d : ℕ} (A B : Local d) :
    partialTranspose₂ (localTensor A B) = localTensor A Bᵀ := rfl

theorem product_PPT {d : ℕ} {A B : Local d}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : (partialTranspose₂ (localTensor A B)).PosSemidef := by
  rw [partialTranspose₂_localTensor]
  exact localTensor_posSemidef hA hB.transpose

theorem localTensor_trace {d : ℕ} (A B : Local d) : (localTensor A B).trace = A.trace * B.trace :=
  tensorMatrix_trace A B

theorem localTensor_trace_one {d : ℕ} {A B : Local d} (hA : A.trace=1) (hB : B.trace=1) :
    (localTensor A B).trace = 1 := by rw [localTensor_trace,hA,hB,mul_one]

def twinReshuffle (d : ℕ) : Twin d × Twin d ≃ Twin d × Twin d where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem twinState_reshuffle {d : ℕ} (ρ : Bipartite d) :
    twinState ρ = (tensorMatrix ρ ρ).submatrix (twinReshuffle d) (twinReshuffle d) := rfl

theorem twinState_posSemidef {d : ℕ} {ρ : Bipartite d} (hρ : ρ.PosSemidef) :
    (twinState ρ).PosSemidef := by
  rw [twinState_reshuffle]
  exact (tensorMatrix_posSemidef hρ hρ).submatrix _

theorem twinState_trace {d : ℕ} (ρ : Bipartite d) : (twinState ρ).trace = ρ.trace * ρ.trace := by
  rw [twinState_reshuffle, ← tensorMatrix_trace ρ ρ]
  exact (twinReshuffle d).sum_comp (fun p => tensorMatrix ρ ρ p p)

end WernerThreshold

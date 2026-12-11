module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.PortCompatibility

public import QuantumFormalizations.Werner.QubitPauli
public import QuantumFormalizations.Werner.QubitSignGap
public import QuantumFormalizations.Werner.BlochOrientedCross
public import QuantumFormalizations.Werner.TwoCopyWitness

@[expose] public section

noncomputable section


namespace WernerThreshold
open Matrix
open scoped BigOperators Matrix ComplexOrder

noncomputable def rotatedPauliPair (F G : BlochFrame) (i : Fin 3) : Bipartite 2 :=
  localTensor (spin (blochFrameVector F i)) (spin (blochFrameVector G i))

noncomputable def rotatedBellEffect (F G : BlochFrame) (q : Fin 4) : Bipartite 2 :=
  (1/4 : ℂ) • (1 + ∑ i, (qubitBellSign q i : ℂ) • rotatedPauliPair F G i)

private theorem localTensor_I : localTensor (1 : Local 2) 1 = (1 : Bipartite 2) := by
  ext p q
  unfold localTensor
  simp only [Matrix.one_apply, Prod.ext_iff]
  split_ifs <;> simp_all

private theorem localTensor_scales (r s : ℂ) (A B : Local 2) :
    localTensor (r • A) (s • B) = (r*s) • localTensor A B := by
  ext p q
  simp only [localTensor, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem localTensor_product (A B C D : Local 2) :
    localTensor A B * localTensor C D = localTensor (A*C) (B*D) :=
  tensorMatrix_mul A C B D

private theorem spin_negative (u : Fin 3 → ℝ) : spin (-u) = -spin u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, Complex.ofReal_neg] <;> ring

theorem rotatedPauliPair_hermitian (F G : BlochFrame) (i : Fin 3) :
    (rotatedPauliPair F G i).IsHermitian := by
  change (tensorMatrix (spin (blochFrameVector F i)) (spin (blochFrameVector G i)))ᴴ = _
  rw [tensorMatrix_conjTranspose, (spin_hermitian _).eq, (spin_hermitian _).eq]
  rfl

theorem rotatedPauliPair_sq (F G : BlochFrame) (i : Fin 3) :
    rotatedPauliPair F G i * rotatedPauliPair F G i = 1 := by
  unfold rotatedPauliPair
  rw [localTensor_product, spin_sq _ (by simp [blochFrameVector_dot]),
    spin_sq _ (by simp [blochFrameVector_dot]), localTensor_I]

private theorem spin_frame_mul01 (F : BlochFrame) :
    spin (blochFrameVector F 0) * spin (blochFrameVector F 1) =
    Complex.I • spin (blochFrameVector F 2) := by
  rw [spin_mul, blochFrame_cross01]
  simp [blochFrameVector_dot]

private theorem spin_frame_mul10 (F : BlochFrame) :
    spin (blochFrameVector F 1) * spin (blochFrameVector F 0) =
    (-Complex.I) • spin (blochFrameVector F 2) := by
  rw [spin_mul, blochFrame_cross10, spin_negative]
  simp [blochFrameVector_dot]

private theorem rotatedPauliPair_mul01 (F G : BlochFrame) :
    rotatedPauliPair F G 0 * rotatedPauliPair F G 1 = -rotatedPauliPair F G 2 := by
  unfold rotatedPauliPair
  rw [localTensor_product, spin_frame_mul01, spin_frame_mul01, localTensor_scales,
    Complex.I_mul_I, neg_one_smul]

private theorem rotatedPauliPair_mul10 (F G : BlochFrame) :
    rotatedPauliPair F G 1 * rotatedPauliPair F G 0 = -rotatedPauliPair F G 2 := by
  unfold rotatedPauliPair
  rw [localTensor_product, spin_frame_mul10, spin_frame_mul10, localTensor_scales,
    neg_mul_neg, Complex.I_mul_I, neg_one_smul]

private theorem bell_sign_relation (q : Fin 4) :
    (qubitBellSign q 2 : ℂ) = -(qubitBellSign q 0 : ℂ) * (qubitBellSign q 1 : ℂ) := by
  fin_cases q <;> norm_num [qubitBellSign]

private theorem bell_sign_sq (q : Fin 4) (i : Fin 3) :
    (qubitBellSign q i : ℂ) * (qubitBellSign q i : ℂ) = 1 := by
  unfold qubitBellSign
  split_ifs <;> norm_num

private noncomputable def halfSpinProjection (K : Bipartite 2) (s : ℂ) : Bipartite 2 :=
  (1/2 : ℂ) • (1 + s • K)

private theorem halfSpinProjection_sq (K : Bipartite 2) (s : ℂ)
    (hs : s*s=1) (hK : K*K=1) :
    halfSpinProjection K s * halfSpinProjection K s = halfSpinProjection K s := by
  unfold halfSpinProjection
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one, hK, smul_smul, hs, one_smul]
  ext p q
  simp [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring_nf
  rw [show s^2 = 1 by simpa only [pow_two] using hs]
  ring

private theorem halfSpinProjection_commute (K L : Bipartite 2) (s t : ℂ)
    (h : K*L=L*K) : Commute (halfSpinProjection K s) (halfSpinProjection L t) := by
  change _ * _ = _ * _
  unfold halfSpinProjection
  simp only [Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul, one_mul, mul_one, smul_smul]
  rw [h]
  ext p q
  simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

private theorem rotatedBell_as_product (F G : BlochFrame) (q : Fin 4) :
    rotatedBellEffect F G q =
      halfSpinProjection (rotatedPauliPair F G 0) (qubitBellSign q 0) *
      halfSpinProjection (rotatedPauliPair F G 1) (qubitBellSign q 1) := by
  unfold rotatedBellEffect halfSpinProjection
  simp only [Fin.sum_univ_three, Matrix.smul_mul, Matrix.mul_smul, mul_add, add_mul,
    one_mul, mul_one, rotatedPauliPair_mul01, bell_sign_relation]
  ext p q
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul]
  ring

theorem rotatedBellEffect_projection (F G : BlochFrame) (q : Fin 4) :
    rotatedBellEffect F G q * rotatedBellEffect F G q = rotatedBellEffect F G q := by
  rw [rotatedBell_as_product]
  let A := halfSpinProjection (rotatedPauliPair F G 0) (qubitBellSign q 0)
  let B := halfSpinProjection (rotatedPauliPair F G 1) (qubitBellSign q 1)
  have hcomm : Commute A B :=
    halfSpinProjection_commute _ _ _ _ ((rotatedPauliPair_mul01 F G).trans
      (rotatedPauliPair_mul10 F G).symm)
  have hA : A*A=A := halfSpinProjection_sq _ _ (bell_sign_sq q 0) (rotatedPauliPair_sq F G 0)
  have hB : B*B=B := halfSpinProjection_sq _ _ (bell_sign_sq q 1) (rotatedPauliPair_sq F G 1)
  change (A*B)*(A*B) = A*B
  calc
    (A*B)*(A*B) = A*(B*A)*B := by noncomm_ring
    _ = (A*A)*(B*B) := by rw [← hcomm.eq]; noncomm_ring
    _ = _ := by rw [hA,hB]

theorem rotatedBellEffect_hermitian (F G : BlochFrame) (q : Fin 4) :
    (rotatedBellEffect F G q).IsHermitian := by
  change (rotatedBellEffect F G q)ᴴ = _
  unfold rotatedBellEffect
  simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum,
    (rotatedPauliPair_hermitian _ _ _).eq, Complex.star_def]

theorem rotatedBellEffect_posSemidef (F G : BlochFrame) (q : Fin 4) :
    (rotatedBellEffect F G q).PosSemidef := by
  have H := Matrix.posSemidef_conjTranspose_mul_self (rotatedBellEffect F G q)
  rwa [(rotatedBellEffect_hermitian F G q).eq, rotatedBellEffect_projection F G q] at H

private theorem halfSpinProjection_orthogonal (K : Bipartite 2) (s t : ℂ)
    (hst : s*t=-1) (hsum : s+t=0) (hK : K*K=1) :
    halfSpinProjection K s * halfSpinProjection K t = 0 := by
  unfold halfSpinProjection
  simp only [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, one_mul, mul_one, hK, smul_smul]
  ext p q
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply, smul_eq_mul]
  linear_combination (1 : Bipartite 2) p q * hst / 4 + K p q * hsum / 4

private theorem bell_sign_patterns_distinct (q r : Fin 4) (hqr : q ≠ r) :
    (qubitBellSign q 0 : ℂ) = -(qubitBellSign r 0 : ℂ) ∨
    (qubitBellSign q 1 : ℂ) = -(qubitBellSign r 1 : ℂ) := by
  fin_cases q <;> fin_cases r <;> first | contradiction | norm_num [qubitBellSign]

theorem rotatedBellEffect_orthogonal (F G : BlochFrame) {q r : Fin 4} (hqr : q ≠ r) :
    rotatedBellEffect F G q * rotatedBellEffect F G r = 0 := by
  rw [rotatedBell_as_product, rotatedBell_as_product]
  let K := rotatedPauliPair F G 0
  let L := rotatedPauliPair F G 1
  let A (a : Fin 4) := halfSpinProjection K (qubitBellSign a 0)
  let B (a : Fin 4) := halfSpinProjection L (qubitBellSign a 1)
  have hcomm : Commute (A r) (B q) :=
    halfSpinProjection_commute _ _ _ _ ((rotatedPauliPair_mul01 F G).trans
      (rotatedPauliPair_mul10 F G).symm)
  change (A q * B q) * (A r * B r) = _
  calc
    _ = A q * (B q * A r) * B r := by noncomm_ring
    _ = (A q * A r) * (B q * B r) := by rw [← hcomm.eq]; noncomm_ring
    _ = _ := by
      rcases bell_sign_patterns_distinct q r hqr with h | h
      · have hz : A q * A r = 0 := by
          apply halfSpinProjection_orthogonal _ _ _ _ _ (rotatedPauliPair_sq F G 0)
          · rw [h, neg_mul, bell_sign_sq]
          · rw [h, neg_add_cancel]
        rw [hz, zero_mul]
      · have hz : B q * B r = 0 := by
          apply halfSpinProjection_orthogonal _ _ _ _ _ (rotatedPauliPair_sq F G 1)
          · rw [h, neg_mul, bell_sign_sq]
          · rw [h, neg_add_cancel]
        rw [hz, mul_zero]

private theorem bell_sign_last0 : qubitBellSign (3 : Fin 4) 0 = 1 := rfl
private theorem bell_sign_last1 : qubitBellSign (3 : Fin 4) 1 = 1 := rfl
private theorem bell_sign_last2 : qubitBellSign (3 : Fin 4) 2 = -1 := rfl

theorem rotatedBellEffect_sum (F G : BlochFrame) : ∑ q, rotatedBellEffect F G q = 1 := by
  ext p q
  simp only [Matrix.sum_apply, rotatedBellEffect, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [bell_sign_last0, bell_sign_last1, bell_sign_last2]
  norm_num [qubitBellSign]
  ring

theorem rotatedBellEffect_signed_sum (F G : BlochFrame) (i : Fin 3) :
    (∑ q, (qubitBellSign q i : ℂ) • rotatedBellEffect F G q) = rotatedPauliPair F G i := by
  ext p q
  fin_cases i <;>
    simp only [Matrix.sum_apply, rotatedBellEffect, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Fin.sum_univ_four, Fin.sum_univ_three, bell_sign_last0, bell_sign_last1, bell_sign_last2] <;>
    norm_num [qubitBellSign, show (3 : Fin 4).val = 3 from rfl] <;> ring

private theorem spin_conditional_critical (u : Fin 3 → ℝ) :
    conditional (spin u) (state 2 (critical 2)) = (-1/4 : ℂ) • spin u := by
  rw [conditional_critical (by decide : 2 ≤ 2), spin_trace]
  ext i j
  norm_num [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul] <;> ring

theorem rotatedPauliPair_conditional_critical (F G : BlochFrame) (i : Fin 3) :
    twinConditional (rotatedPauliPair F G i) (twinState (state 2 (critical 2))) =
      (1/16 : ℂ) • rotatedPauliPair F G i := by
  unfold rotatedPauliPair
  rw [twinConditional_tensor, spin_conditional_critical, spin_conditional_critical, localTensor_scales]
  norm_num

noncomputable def rotatedBellAxisScore (F G : BlochFrame) (i : Fin 3) : ℂ :=
  ∑ q, (qubitBellSign q i : ℂ) *
    (rotatedPauliPair F G i *
      twinConditional (rotatedBellEffect F G q) (twinState (state 2 (critical 2)))).trace

noncomputable def rotatedBellScore (F G : BlochFrame) : ℂ :=
  ∑ i, rotatedBellAxisScore F G i

private noncomputable def traceConditionalLinear (K : Bipartite 2) (ρ : TwinState 2) :
    Bipartite 2 →ₗ[ℂ] ℂ where
  toFun M := (K * twinConditional M ρ).trace
  map_add' M N := by rw [twinConditional_add, Matrix.mul_add, Matrix.trace_add]
  map_smul' c M := by rw [twinConditional_smul, Matrix.mul_smul, Matrix.trace_smul, RingHom.id_apply]

theorem rotatedBell_axisScore_eq (F G : BlochFrame) (i : Fin 3) :
    rotatedBellAxisScore F G i = 1/4 := by
  let K := rotatedPauliPair F G i
  let ρ := twinState (state 2 (critical 2))
  let L := traceConditionalLinear K ρ
  change (∑ q, (qubitBellSign q i : ℂ) * L (rotatedBellEffect F G q)) = _
  have H := map_sum L (fun q : Fin 4 =>
      (qubitBellSign q i : ℂ) • rotatedBellEffect F G q) Finset.univ
  rw [rotatedBellEffect_signed_sum] at H
  simp only [map_smul, smul_eq_mul] at H
  rw [← H]
  change (K * twinConditional K ρ).trace = _
  rw [rotatedPauliPair_conditional_critical F G i, Matrix.mul_smul, Matrix.trace_smul,
    rotatedPauliPair_sq F G i, Matrix.trace_one]
  norm_num [Fintype.card_prod, Fintype.card_fin, smul_eq_mul]

/-- Physical target of the Bell score at the two-copy qubit critical point. -/
theorem rotatedBell_observedScore (F G : BlochFrame) :
    rotatedBellScore F G = (3/4 : ℂ) := by
  unfold rotatedBellScore
  simp_rw [rotatedBell_axisScore_eq]
  norm_num [Fin.sum_univ_three]

theorem rotatedBell_observedScore_real (F G : BlochFrame) :
    (rotatedBellScore F G).re = (3/4 : ℝ) := by
  rw [rotatedBell_observedScore]
  norm_num

private theorem trace_two_hermitian_mul_selfConj {A B : Local 2}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    star ((A*B).trace) = (A*B).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hB.eq, hA.eq, Matrix.trace_mul_comm]

theorem rotatedPauliPair_hiddenScore (F G : BlochFrame) (i : Fin 3)
    (A B : Local 2) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (rotatedPauliPair F G i * localTensor A B).trace.re =
      (blochFrameVector F i ⬝ᵥ blochCoord A) *
        (blochFrameVector G i ⬝ᵥ blochCoord B) := by
  unfold rotatedPauliPair
  rw [localTensor_product, localTensor_trace, Complex.mul_re,
    spin_trace_state _ _ hA, spin_trace_state _ _ hB]
  have hz := congrArg Complex.im (trace_two_hermitian_mul_selfConj (spin_hermitian (blochFrameVector F i)) hA)
  simp only [Complex.star_def, Complex.conj_im] at hz
  have h0 : (spin (blochFrameVector F i) * A).trace.im = 0 := by linarith
  rw [h0, zero_mul, sub_zero]

theorem rotatedPauliPair_hiddenScore_blochProduct (F G : BlochFrame) (i : Fin 3)
    (A B : Local 2) (hA : A.IsHermitian) (hB : B.IsHermitian) (r : BlochPair)
    (hL : (fun j => r.1.val j) = blochCoord A)
    (hR : (fun j => r.2.val j) = blochCoord B) :
    (rotatedPauliPair F G i * localTensor A B).trace.re = blochProduct F G r i := by
  rw [rotatedPauliPair_hiddenScore F G i A B hA hB, blochProduct,
    blochFrame_coordinate_dot, blochFrame_coordinate_dot, hL,hR]

open MeasureTheory Filter Set

/-- Transfer physical trace observations to the weighted Bell score on any hidden space.
The assumptions are individual trace observations and integrability, with no use of a
choice of phase of the hidden pure state. -/
theorem rotatedBell_modelBellScore {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (F G : BlochFrame) (r : X → BlochPair) (w : X → Fin 4 → ℝ)
    (hint : ∀ q i, Integrable (fun x => w x q * blochProduct F G (r x) i) μ)
    (hObs : ∀ q i,
      (rotatedPauliPair F G i *
        twinConditional (rotatedBellEffect F G q) (twinState (state 2 (critical 2)))).trace.re =
      ∫ x, w x q * blochProduct F G (r x) i ∂μ) :
    (∫ x, qubitWeightedBellScore (w x) (blochProduct F G (r x)) ∂μ) = 3/4 := by
  let f (q : Fin 4) (i : Fin 3) (x : X) := w x q * blochProduct F G (r x) i
  have hf (q : Fin 4) (i : Fin 3) : Integrable (fun x => qubitBellSign q i * f q i x) μ :=
    (hint q i).const_mul _
  have expand (x : X) :
      qubitWeightedBellScore (w x) (blochProduct F G (r x)) =
        ∑ q, ∑ i, qubitBellSign q i * f q i x := by
    unfold qubitWeightedBellScore qubitBellScore
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    ring
  simp_rw [expand]
  rw [integral_finset_sum _ (fun q _ => integrable_finset_sum _ (fun i _ => hf q i))]
  simp_rw [integral_finset_sum _ (fun i _ => hf _ i), integral_const_mul]
  simp_rw [f, ← hObs]
  rw [Finset.sum_comm]
  have H := rotatedBell_observedScore_real F G
  unfold rotatedBellScore rotatedBellAxisScore at H
  simp_rw [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at H
  exact H

theorem rotatedBell_modelBellScore_prob {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ]
    (F G : BlochFrame) (r : X → BlochPair) (hr : Measurable r)
    (w : X → Fin 4 → ℝ) (hm : ∀ q, Measurable (fun x => w x q))
    (hw : ∀ᵐ x ∂μ, (∀ q, 0 ≤ w x q) ∧ ∑ q, w x q = 1)
    (hObs : ∀ q i,
      (rotatedPauliPair F G i *
        twinConditional (rotatedBellEffect F G q) (twinState (state 2 (critical 2)))).trace.re =
      ∫ x, w x q * blochProduct F G (r x) i ∂μ) :
    (∫ x, qubitWeightedBellScore (w x) (blochProduct F G (r x)) ∂μ) = 3/4 := by
  refine rotatedBell_modelBellScore μ F G r w (fun q i => ?_) hObs
  let t : BlochPair → ℝ := fun y => blochProduct F G y i
  have ht : Continuous t := continuous_blochProduct F G i
  have hti : Integrable (t ∘ r) μ := by
    letI : IsProbabilityMeasure (μ.map r) := isProbabilityMeasure_map hr.aemeasurable
    exact (integrable_map_measure ht.aestronglyMeasurable hr.aemeasurable).mp
      (ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  apply hti.norm.mono'
    ((hm q).mul (ht.measurable.comp hr)).aestronglyMeasurable
  filter_upwards [hw] with x hx
  have h0 : 0 ≤ w x q := hx.1 q
  have h1 : w x q ≤ 1 := by
    rw [← hx.2]
    exact Finset.single_le_sum (fun j _ => hx.1 j) (Finset.mem_univ _)
  change ‖w x q * t (r x)‖ ≤ ‖t (r x)‖
  rw [norm_mul, Real.norm_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

end WernerThreshold

module

public import QuantumFormalizations.Werner.AxisKick

@[expose] public section

noncomputable section


namespace WernerThreshold
open MeasureTheory Set
open scoped ENNReal BigOperators ComplexConjugate

/-- Every unit direction can be the first vector of a complex orthonormal basis. -/
theorem exists_basis_first {n : ℕ} (u : CSpace (n+1)) (hu : ‖u‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (n+1)) ℂ (CSpace (n+1)), b 0 = u := by
  have H : Orthonormal ℂ (({(0 : Fin (n+1))} : Set (Fin (n+1))).restrict
      (fun _ : Fin (n+1) => u)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : Fin (n+1)) = 0 := i.property
    have hj : (j : Fin (n+1)) = 0 := j.property
    have he : i = j := Subtype.ext (hi.trans hj.symm)
    rw [if_pos he]
    change @inner ℂ _ _ u u = 1
    rw [inner_self_eq_norm_sq_to_K, hu]
    simp
  have hdim : Module.finrank ℂ (CSpace (n+1)) = Fintype.card (Fin (n+1)) := by simp [CSpace]
  obtain ⟨b, hb⟩ := H.exists_orthonormalBasis_extension_of_card_eq hdim
  exact ⟨b, hb 0 (Set.mem_singleton 0)⟩

noncomputable def basisCoordinates {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ (CSpace d)) :
    (Fin d → ℂ) ≃L[ℂ] (Fin d → ℂ) :=
  let e := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)
  ((e.symm.trans b.repr.toContinuousLinearEquiv).trans e)

theorem basisCoordinates_apply {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ (CSpace d))
    (j : Fin d) (z : Fin d → ℂ) :
    basisCoordinates b z j = amplitude (gaussianCartesian d (b j)) z := by
  change b.repr ((gaussianCartesian d).symm z) j = _
  rw [b.repr_apply_apply, PiLp.inner_apply]
  unfold amplitude
  apply Finset.sum_congr rfl
  intro i _
  rw [RCLike.inner_apply]
  change z i * conj ((gaussianCartesian d) (b j) i) = _
  ac_rfl

private noncomputable def restrictIsometryToReal {d : ℕ}
    (f : CSpace d ≃ₗᵢ[ℂ] CSpace d) : CSpace d ≃ₗᵢ[ℝ] CSpace d :=
  { f.toLinearEquiv.restrictScalars ℝ with norm_map' := f.norm_map }

theorem basisCoordinates_gaussian {d : ℕ} (b : OrthonormalBasis (Fin d) ℂ (CSpace d)) :
    (standardGaussian d).map (basisCoordinates b) = standardGaussian d :=
  standardGaussian_isometry (restrictIsometryToReal b.repr)

noncomputable def signedKick {d : ℕ} (h ε : ℝ) (u z : Fin d → ℂ) :=
  z + (ε : ℂ) • kickDisplacement h u z

theorem measured_signedKick {d : ℕ} (h ε : ℝ) (u : Fin d → ℂ) :
    Measurable (signedKick h ε u) := by
  unfold signedKick
  exact measurable_id.add ((measurable_kickDisplacement h u).const_smul (ε : ℂ))

private theorem basis_signedKick {n : ℕ} (h ε : ℝ)
    (b : OrthonormalBasis (Fin (n+1)) ℂ (CSpace (n+1))) (z : Fin (n+1) → ℂ) :
    basisCoordinates b (signedKick h ε (gaussianCartesian (n+1) (b 0)) z) =
      axisKick h ε (basisCoordinates b z) := by
  have hz := basisCoordinates_apply b 0 z
  unfold signedKick kickDisplacement
  simp only [map_add, map_smul]
  have hu (i : Fin (n+1)) :
      basisCoordinates b (gaussianCartesian (n+1) (b 0)) i =
        (if i=0 then (1 : ℂ) else 0) := by
    change b.repr (b 0) i = _
    rw [b.repr_apply_apply, orthonormal_iff_ite.mp b.orthonormal]
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [hu, axisKick_zero, scalarKick, ← hz]
  · simp [hu, axisKick_succ]

/-- Exact Gaussian upper-tail law along an arbitrary complex unit vector. -/
theorem signedKick_gaussian_tail {n : ℕ} (h : ℝ) (hh : 0 ≤ h) (ε : ℝ) (hε : ε^2 = 1)
    (u : Fin (n+1) → ℂ) (hu : amplitude u u = 1) :
    ENNReal.ofReal (Real.exp (-h)) • (standardGaussian (n+1)).map (signedKick h ε u) =
      (standardGaussian (n+1)).restrict {z | h ≤ Complex.normSq (amplitude u z)} := by
  let v := (gaussianCartesian (n+1)).symm u
  have hv₁ : @inner ℂ _ _ v v = amplitude u u := by
    rw [PiLp.inner_apply]
    unfold amplitude
    apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.inner_apply]
    change u i * conj (u i) = _
    ac_rfl
  have hv : ‖v‖ = 1 := by
    rw [hu, inner_self_eq_norm_sq_to_K] at hv₁
    have hvreal := congrArg Complex.re hv₁
    change ((((‖v‖ : ℝ) : ℂ)^2).re) = 1 at hvreal
    rw [← Complex.ofReal_pow, Complex.ofReal_re] at hvreal
    nlinarith [norm_nonneg v]
  obtain ⟨b,hb⟩ := exists_basis_first v hv
  let e := basisCoordinates b
  have hm : Measurable (e : (Fin (n+1) → ℂ) → (Fin (n+1) → ℂ)) := e.continuous.measurable
  have hm' : Measurable (e.symm : (Fin (n+1) → ℂ) → (Fin (n+1) → ℂ)) := e.symm.continuous.measurable
  have he := basisCoordinates_gaussian b
  have hu' : gaussianCartesian (n+1) (b 0) = u := by rw [hb]; exact (gaussianCartesian _).apply_symm_apply u
  have hcoord (z : Fin (n+1) → ℂ) : e z 0 = amplitude u z := by
    simpa only [hu'] using basisCoordinates_apply b 0 z
  have hk : signedKick h ε u = e.symm ∘ (axisKick h ε ∘ e) := by
    funext z
    apply e.injective
    have hz := basis_signedKick h ε b z
    simpa only [hu', Function.comp_apply, e.apply_symm_apply] using hz
  have haxis := axisKick_measurable (n := n) h ε
  rw [hk, ← Measure.map_map hm' (haxis.comp hm), ← Measure.map_map haxis hm]
  change _ • ((((standardGaussian (n+1)).map e).map (axisKick h ε)).map e.symm) = _
  rw [he, ← Measure.map_smul _ hm'.aemeasurable, axisKick_gaussian_tail h hh ε hε]
  conv_lhs => rw [← he]
  have hcut : MeasurableSet {z : Fin (n+1) → ℂ | h ≤ Complex.normSq (z 0)} := by
    have hg : Measurable (fun z : Fin (n+1) → ℂ => ‖z 0‖^2) := by fun_prop
    change MeasurableSet ((fun z : Fin (n+1) → ℂ => Complex.normSq (z 0)) ⁻¹' Ici h)
    exact measurableSet_Ici.preimage (by simpa [Complex.sq_norm] using hg)
  rw [Measure.restrict_map hm hcut, Measure.map_map hm' hm]
  have hi : e.symm ∘ e = id := funext e.symm_apply_apply
  rw [hi, Measure.map_id]
  congr 1
  ext z
  change (e z ∈ {w : Fin (n+1) → ℂ | h ≤ Complex.normSq (w 0)}) ↔ _
  simp [hcoord]

end WernerThreshold


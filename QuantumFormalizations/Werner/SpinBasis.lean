module

public import QuantumFormalizations.Werner.QubitPauli
public import QuantumFormalizations.Werner.DensityStrictness

/-! A spin PVM is an orthonormal basis PVM; the minimum hidden probability
of its two outcomes is (1−|Bloch projection|)/2. -/

@[expose] public section

noncomputable section
open MeasureTheory Matrix Set Filter
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
namespace WernerThreshold
open WernerProjective

theorem spectralVector_mulVec {d : ℕ} (A : Local d) (hA : A.PosSemidef) (k : Fin d) :
    A *ᵥ spectralVector hA k = ((hA.1.eigenvalues k : ℝ):ℂ) • spectralVector hA k := by
  have he : spectralVector hA k = ⇑(hA.1.eigenvectorBasis k) :=
    funext fun i => Matrix.IsHermitian.eigenvectorUnitary_apply _ i k
  rw [he]
  funext i
  have H := congrFun (hA.1.mulVec_eigenvectorBasis k) i
  change _ = ((hA.1.eigenvalues k : ℝ) : ℂ) * (hA.1.eigenvectorBasis k) i
  simpa only [Pi.smul_apply, Complex.real_smul] using H

theorem projection_eigen_zero_or_one {d : ℕ} (A : Local d) (hA : A.PosSemidef)
    (hp : A*A=A) (k : Fin d) :
    hA.1.eigenvalues k = 0 ∨ hA.1.eigenvalues k = 1 := by
  let f := spectralVector hA k
  let c := (hA.1.eigenvalues k : ℂ)
  have hf : f≠0 := by
    intro h
    have he := spectralVector_sum_normSq A hA k
    change (∑ i, Complex.normSq (f i))=1 at he
    simp [h] at he
  have v1 : A *ᵥ f = c • f := spectralVector_mulVec A hA k
  have he : (c*c) • f = c • f := by
    calc
      _ = A *ᵥ (A *ᵥ f) := by rw [v1, mulVec_smul, v1, smul_smul]
      _ = _ := by rw [Matrix.mulVec_mulVec, hp, v1]
  have hzero : (c*c-c) • f = 0 := by rw [sub_smul, he, sub_self]
  have hc : c*c-c=0 := (smul_eq_zero.mp hzero).resolve_right hf
  have hp' : c*(c-1)=0 := by linear_combination hc
  rcases mul_eq_zero.mp hp' with hz | ho
  · exact Or.inl (by simpa [c] using congrArg Complex.re hz)
  · right
    have h := sub_eq_zero.mp ho
    simpa [c] using congrArg Complex.re h

theorem trace_one_projection_is_column {d : ℕ} (A : Local d) (hA : A.PosSemidef)
    (hp : A*A=A) (ht : A.trace=1) :
    ∃ U : UnitaryMatrices d, ∃ a, A=basisProjector U a := by
  have hex : ∃ a, hA.1.eigenvalues a=1 := by
    by_contra! h
    have he a : hA.1.eigenvalues a=0 := (projection_eigen_zero_or_one A hA hp a).resolve_right (h a)
    have hf := trace_one_sum_eigenvalues A hA ht
    simp_rw [he, Finset.sum_const_zero] at hf
    norm_num at hf
  obtain ⟨a,ha⟩ := hex
  have ho (i) (hi : i≠a) : hA.1.eigenvalues i=0 := by
    refine (projection_eigen_zero_or_one A hA hp i).resolve_right ?_
    intro hie
    have hle : (∑ j ∈ ({a,i}:Finset (Fin d)), hA.1.eigenvalues j) ≤ (∑ j, hA.1.eigenvalues j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _ => hA.eigenvalues_nonneg k)
    rw [trace_one_sum_eigenvalues A hA ht] at hle
    simp [hi,Ne.symm hi,ha,hie] at hle
    norm_num at hle
  refine ⟨hA.1.eigenvectorUnitary,a,?_⟩
  ext i j
  rw [spectralVector_entries hA, Finset.sum_eq_single a]
  · simp [ha, basisProjector, outer, unitaryColumn, spectralVector]
  · intro b _ hb
    simp [ho b hb]
  · simp

theorem spinEffect_diag (u : Fin 3 → ℝ) (a : Fin 2) (A : Local 2)
    (hA : A.IsHermitian) (htr : A.trace=1) :
    (Matrix.trace (spinEffect u a * A)).re =
      (1+(if a=0 then 1 else -1)*dotProduct u (blochCoord A))/2 := by
  by_cases h : a=0 <;>
    simp [spinEffect,h,Matrix.add_mul,Matrix.smul_mul,Matrix.trace_smul,Matrix.trace_add,
      htr,Complex.mul_re,Complex.add_re,spin_trace_state u A hA] <;> ring

theorem basisMinimum_spin_abs (u : Fin 3 → ℝ) (hu : dotProduct u u=1) :
    ∃ U : UnitaryMatrices 2, ∀ A : Local 2, A.IsHermitian → A.trace=1 →
      sharedBasisMinimum A U = (1-|dotProduct u (blochCoord A)|)/2 := by
  obtain ⟨U,a,ha⟩ := trace_one_projection_is_column (spinEffect u 0) (spinEffect_posSemidef u hu 0)
    (spinEffect_projection u hu 0) (spinEffect_trace u 0)
  let b : Fin 2 := if a=0 then 1 else 0
  have hsum : basisProjector U a + basisProjector U b = 1 := by
    have he := basisProjector_sum U
    fin_cases a <;> simp [b, Fin.sum_univ_two] at * <;> simpa [add_comm] using he
  have hb : spinEffect u 1 = basisProjector U b := by
    have h := spinEffect_sum u
    rw [Fin.sum_univ_two, ha] at h
    exact add_left_cancel (h.trans hsum.symm)
  refine ⟨U,fun A hA ht => ?_⟩
  have hba (k : Fin 2) : basisDiagonal U A k = (Matrix.trace (basisProjector U k*A)).re := by
    rw [basisDiagonal, basisProjector, trace_outer_mul]
  have hre0 : basisDiagonal U A a = (1+dotProduct u (blochCoord A))/2 := by
    rw [hba, ← ha, spinEffect_diag u 0 A hA ht]
    simp
  have hre1 : basisDiagonal U A b = (1-dotProduct u (blochCoord A))/2 := by
    rw [hba, ← hb, spinEffect_diag u 1 A hA ht]
    simp [sub_eq_add_neg]
  have hmin : sharedBasisMinimum A U = min (basisDiagonal U A a) (basisDiagonal U A b) := by
    apply le_antisymm
    · exact le_min (Finset.inf'_le _ (Finset.mem_univ a)) (Finset.inf'_le _ (Finset.mem_univ b))
    · unfold sharedBasisMinimum leastRawExp
      apply Finset.le_inf' _ _
      intro i _
      have hei : i=a ∨ i=b := by fin_cases a <;> fin_cases i <;> simp [b]
      rcases hei with h | h
      · rw [h]
        exact min_le_left _ _
      · rw [h]
        exact min_le_right _ _
  rw [hmin,hre0,hre1]
  by_cases hz : 0 ≤ dotProduct u (blochCoord A)
  · rw [abs_of_nonneg hz, min_eq_right (by linarith)]
  · rw [abs_of_nonpos (le_of_not_ge hz), min_eq_left (by linarith)]
    ring

#print axioms WernerThreshold.basisMinimum_spin_abs
end WernerThreshold

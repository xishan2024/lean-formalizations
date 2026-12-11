module

public import Mathlib.Analysis.Matrix.PosDef

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic
public import QuantumFormalizations.Werner.Algebra
public import Mathlib.LinearAlgebra.Eigenspace.Basic

@[expose] public section

noncomputable section


namespace WernerThreshold
open scoped BigOperators RealInnerProductSpace ComplexConjugate ComplexOrder Matrix

abbrev SimplexAmbient (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))

noncomputable def simplexUniform (d : ℕ) : SimplexAmbient d :=
  (WithLp.equiv 2 (Fin (d+1) → ℝ)).symm (fun _ => (Real.sqrt ((d+1 : ℕ) : ℝ))⁻¹)

private theorem simplexUniform_entry (d : ℕ) (a : Fin (d+1)) :
    simplexUniform d a = (Real.sqrt ((d+1 : ℕ) : ℝ))⁻¹ := rfl

private theorem simplexUniform_mul (d : ℕ) (a b : Fin (d+1)) :
    simplexUniform d a * simplexUniform d b = (((d+1 : ℕ) : ℝ))⁻¹ := by
  rw [simplexUniform_entry, simplexUniform_entry, ← pow_two, inv_pow, Real.sq_sqrt (by positivity)]

private theorem simplexUniform_norm (d : ℕ) : ‖simplexUniform d‖=1 := by
  have hsq : ‖simplexUniform d‖^2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    simp only [Real.norm_eq_abs, sq_abs]
    simp_rw [pow_two, simplexUniform_mul]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  nlinarith [norm_nonneg (simplexUniform d)]

theorem simplex_basis_exists (d : ℕ) :
    ∃ b : OrthonormalBasis (Fin (d+1)) ℝ (SimplexAmbient d), b 0 = simplexUniform d := by
  have H : Orthonormal ℝ (({(0 : Fin (d+1))} : Set (Fin (d+1))).restrict
      (fun _ : Fin (d+1) => simplexUniform d)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.val = 0 := i.property
    have hj : j.val = 0 := j.property
    rw [if_pos (Subtype.ext (hi.trans hj.symm))]
    change ⟪simplexUniform d,simplexUniform d⟫ = 1
    rw [real_inner_self_eq_norm_sq, simplexUniform_norm]
    norm_num
  have hdim : Module.finrank ℝ (SimplexAmbient d) = Fintype.card (Fin (d+1)) := by simp
  obtain ⟨b,hb⟩ := H.exists_orthonormalBasis_extension_of_card_eq hdim
  exact ⟨b, hb 0 (Set.mem_singleton 0)⟩

noncomputable def simplexBasis (d : ℕ) : OrthonormalBasis (Fin (d+1)) ℝ (SimplexAmbient d) :=
  (simplex_basis_exists d).choose

private theorem simplexBasis_first (d : ℕ) : simplexBasis d 0 = simplexUniform d :=
  (simplex_basis_exists d).choose_spec

private theorem simplexBasis_col_sum (d : ℕ) (a b : Fin (d+1)) :
    (∑ i : Fin (d+1), simplexBasis d i a * simplexBasis d i b) = if a=b then 1 else 0 := by
  let e := simplexBasis d
  let sa : SimplexAmbient d := EuclideanSpace.single a 1
  let sb : SimplexAmbient d := EuclideanSpace.single b 1
  have ha (i : Fin (d+1)) : e.repr sa i = e i a := by
    rw [e.repr_apply_apply, real_inner_comm]
    simp [sa, EuclideanSpace.inner_single_left]
  have hb (i : Fin (d+1)) : e.repr sb i = e i b := by
    rw [e.repr_apply_apply, real_inner_comm]
    simp [sb, EuclideanSpace.inner_single_left]
  have hh := e.repr.inner_map_map sa sb
  rw [PiLp.inner_apply] at hh
  simp only [RCLike.inner_apply, RCLike.conj_to_real] at hh
  simp_rw [ha,hb,mul_comm] at hh
  have hh' : (∑ i : Fin (d+1), e i a * e i b) = ⟪sa,sb⟫ := by
    simpa only [mul_comm] using hh
  rw [hh']
  simp [sa,sb, EuclideanSpace.inner_single_left, PiLp.single_apply, eq_comm]

private theorem simplexBasis_row_sum (d : ℕ) (i j : Fin (d+1)) :
    (∑ a, simplexBasis d i a * simplexBasis d j a) = if i=j then 1 else 0 := by
  have H := orthonormal_iff_ite.mp (simplexBasis d).orthonormal i j
  rw [PiLp.inner_apply] at H
  simpa only [RCLike.inner_apply, RCLike.conj_to_real, mul_comm] using H

/-- Real regular simplex vertex: project a coordinate basis vector to the
orthogonal complement of the constant direction, then normalize. -/
noncomputable def simplexRay (d : ℕ) (a : Fin (d+1)) (i : Fin d) : ℝ :=
  Real.sqrt (((d+1 : ℕ) : ℝ)/(d : ℝ)) * simplexBasis d i.succ a

theorem simplexRay_pairwise (d : ℕ) (hd : 0 < d) (a b : Fin (d+1)) :
    (∑ i, simplexRay d a i * simplexRay d b i) =
      if a=b then 1 else -(d:ℝ)⁻¹ := by
  have h := simplexBasis_col_sum d a b
  rw [Fin.sum_univ_succ, simplexBasis_first, simplexUniform_mul] at h
  have hs : Real.sqrt (((d+1 : ℕ) : ℝ)/(d : ℝ))^2 = (((d+1 : ℕ) : ℝ)/(d : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hf : (∑ i, simplexRay d a i * simplexRay d b i) =
      (Real.sqrt (((d+1 : ℕ) : ℝ)/(d : ℝ)))^2 *
        ∑ i : Fin d, simplexBasis d i.succ a * simplexBasis d i.succ b := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold simplexRay
    ring
  rw [hf, hs, eq_sub_of_add_eq' h]
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd'' : ((d+1 : ℕ) : ℝ) ≠ 0 := by positivity
  by_cases he : a=b <;> simp only [he, if_true, if_false] <;> field_simp <;> push_cast <;> ring

theorem simplexRay_tight (d : ℕ) (i j : Fin d) :
    (∑ a, simplexRay d a i * simplexRay d a j) =
      (((d+1 : ℕ) : ℝ)/(d : ℝ)) * (if i=j then 1 else 0) := by
  have H := simplexBasis_row_sum d i.succ j.succ
  have hs : Real.sqrt (((d+1 : ℕ) : ℝ)/(d : ℝ))^2 = (((d+1 : ℕ) : ℝ)/(d : ℝ)) :=
    Real.sq_sqrt (by positivity)
  calc
    _ = (Real.sqrt (((d+1 : ℕ) : ℝ)/(d : ℝ)))^2 *
        ∑ a, simplexBasis d i.succ a * simplexBasis d j.succ a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      unfold simplexRay
      ring
    _ = _ := by rw [hs,H]; simp

end WernerThreshold

namespace WernerThreshold
open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder Matrix

noncomputable def simplexKet (d : ℕ) (a : Fin (d+1)) : Fin d → ℂ :=
  fun i => simplexRay d a i

theorem simplexKet_overlap (d : ℕ) (hd : 0 < d) (a b : Fin (d+1)) :
    dotProduct (star (simplexKet d a)) (simplexKet d b) =
      if a=b then 1 else -(d:ℂ)⁻¹ := by
  have H := congrArg Complex.ofReal (simplexRay_pairwise d hd a b)
  rw [Complex.ofReal_sum] at H
  by_cases h : a=b <;> simpa [dotProduct, simplexKet, Pi.star_apply, Complex.star_def, h,
    ← Complex.ofReal_mul] using H

noncomputable def simplexProjector (d : ℕ) (a : Fin (d+1)) : Local d :=
  outer (simplexKet d a)

noncomputable def simplexEffect (d : ℕ) (a : Fin (d+1)) : Local d :=
  ((d : ℂ)/((d+1 : ℕ) : ℂ)) • simplexProjector d a

theorem simplexProjector_trace (d : ℕ) (hd : 0 < d) (a : Fin (d+1)) :
    (simplexProjector d a).trace = 1 := by
  have H := simplexKet_overlap d hd a a
  simpa [simplexProjector, outer, Matrix.trace, Matrix.diag, dotProduct, Pi.star_apply,
    Complex.star_def, mul_comm] using H

theorem simplexProjector_mulVec (d : ℕ) (a : Fin (d+1)) (x : Fin d → ℂ) :
    simplexProjector d a *ᵥ x =
      dotProduct (star (simplexKet d a)) x • simplexKet d a := by
  funext i
  simp only [Matrix.mulVec, dotProduct, simplexProjector, outer, Pi.star_apply, Complex.star_def,
    Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem simplexProjector_projection (d : ℕ) (hd : 0 < d) (a : Fin (d+1)) :
    simplexProjector d a * simplexProjector d a = simplexProjector d a := by
  ext i j
  simp only [Matrix.mul_apply, simplexProjector, outer]
  calc
    _ = (simplexKet d a i * conj (simplexKet d a j)) *
        dotProduct (star (simplexKet d a)) (simplexKet d a) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = _ := by simp [simplexKet_overlap d hd]

theorem simplexProjector_posSemidef (d : ℕ) (a : Fin (d+1)) :
    (simplexProjector d a).PosSemidef := by
  let C : Matrix (Fin d) (Fin 1) ℂ := fun i _ => simplexKet d a i
  have h : simplexProjector d a = C*Cᴴ := by
    ext i j
    change simplexKet d a i * conj (simplexKet d a j) = (C*Cᴴ) i j
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
    rfl
  rw [h]
  exact Matrix.posSemidef_self_mul_conjTranspose C

theorem simplexEffect_posSemidef (d : ℕ) (a : Fin (d+1)) :
    (simplexEffect d a).PosSemidef := by
  let c : ℝ := (d:ℝ)/((d+1 : ℕ) : ℝ)
  let r : ℝ := Real.sqrt c
  let C : Matrix (Fin d) (Fin 1) ℂ := fun i _ => (r:ℂ) * simplexKet d a i
  have hc : 0 ≤ c := by unfold c; positivity
  have hr : (r:ℂ)^2 = (d:ℂ)/((d+1 : ℕ):ℂ) := by
    rw [← Complex.ofReal_pow, show r^2=c by exact Real.sq_sqrt hc]
    simp [c, Complex.ofReal_div]
  have h : C*Cᴴ = simplexEffect d a := by
    ext i j
    change (C*Cᴴ) i j = _
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
    simp only [C,
      Complex.star_def, map_mul, Complex.conj_ofReal, simplexEffect, simplexProjector, outer,
      Matrix.smul_apply, smul_eq_mul]
    rw [← hr]
    ring
  rw [←h]
  exact Matrix.posSemidef_self_mul_conjTranspose C

theorem simplexEffect_total (d : ℕ) (hd : 0 < d) :
    (∑ a, simplexEffect d a) = 1 := by
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hd1 : ((d+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show d+1≠0 by omega)
  ext i j
  simp only [Matrix.sum_apply, simplexEffect, simplexProjector, outer, Matrix.smul_apply,
    smul_eq_mul, simplexKet, Complex.conj_ofReal, Matrix.one_apply]
  rw [← Finset.mul_sum]
  have h := congrArg Complex.ofReal (simplexRay_tight d i j)
  rw [Complex.ofReal_sum] at h
  by_cases he : i=j
  · have hsum : (∑ a, (simplexRay d a i:ℂ)*(simplexRay d a j:ℂ)) =
        ((d+1:ℕ):ℂ)/(d:ℂ) := by simpa [he, ← Complex.ofReal_mul] using h
    rw [hsum, if_pos he]
    field_simp
  · have hsum : (∑ a, (simplexRay d a i:ℂ)*(simplexRay d a j:ℂ)) = 0 := by
      simpa [he, ← Complex.ofReal_mul] using h
    rw [hsum, mul_zero, if_neg he]

theorem simplexEffect_critical_probability (d : ℕ) (hd : 2 ≤ d) (a : Fin (d+1)) :
    (conditional (simplexEffect d a) (state d (critical d))).trace =
      1/((d+1 : ℕ) : ℂ) := by
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast (show d≠0 by omega)
  have hd1 : ((d+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show d+1≠0 by omega)
  rw [conditional_critical hd, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, simplexEffect, Matrix.trace_smul,
    simplexProjector_trace _ (by omega)]
  simp only [smul_eq_mul, mul_one]
  field_simp <;> ring <;> simp

noncomputable def simplexCriticalNormalized (d : ℕ) (a : Fin (d+1)) : Local d :=
  ((d+1 : ℕ) : ℂ) • conditional (simplexEffect d a) (state d (critical d))

/-- The normalized conditional state has its 1/d² eigenvalue on the simplex
ray and the (d+1)/d² eigenvalue on its orthogonal complement. -/
theorem simplexCriticalNormalized_spectral_split (d : ℕ) (hd : 2 ≤ d) (a : Fin (d+1)) :
    simplexCriticalNormalized d a =
      (1/(d:ℂ)^2) • simplexProjector d a +
      ((((d+1 : ℕ) : ℂ))/(d:ℂ)^2) • (1-simplexProjector d a) := by
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast (show d≠0 by omega)
  have hd1 : ((d+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show d+1≠0 by omega)
  rw [simplexCriticalNormalized, conditional_critical hd, simplexEffect,
    Matrix.trace_smul, simplexProjector_trace _ (by omega)]
  ext i j
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,mul_one]
  field_simp <;> push_cast <;> ring

theorem simplexCriticalNormalized_eigen_self (d : ℕ) (hd : 2 ≤ d) (a : Fin (d+1)) :
    simplexCriticalNormalized d a *ᵥ simplexKet d a =
      (1/(d:ℂ)^2) • simplexKet d a := by
  rw [simplexCriticalNormalized_spectral_split d hd, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.sub_mulVec, simplexProjector_mulVec,
    simplexKet_overlap d (by omega), if_pos rfl, one_smul, Matrix.one_mulVec, sub_self, smul_zero, add_zero]

theorem simplexCriticalNormalized_eigen_orth (d : ℕ) (hd : 2 ≤ d) (a : Fin (d+1))
    (x : Fin d → ℂ) (hx : dotProduct (star (simplexKet d a)) x = 0) :
    simplexCriticalNormalized d a *ᵥ x =
      ((((d+1 : ℕ) : ℂ))/(d:ℂ)^2) • x := by
  rw [simplexCriticalNormalized_spectral_split d hd, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.sub_mulVec, simplexProjector_mulVec, hx,
    zero_smul, smul_zero, Matrix.one_mulVec, sub_zero, zero_add]

theorem simplexQutrit_probability (a : Fin 4) :
    (conditional (simplexEffect 3 a) (state 3 (critical 3))).trace = (1/4 : ℂ) := by
  simpa using simplexEffect_critical_probability 3 (by decide) a

theorem simplexQutrit_spectrum (a : Fin 4) :
    simplexCriticalNormalized 3 a =
      (1/9 : ℂ) • simplexProjector 3 a + (4/9 : ℂ) • (1-simplexProjector 3 a) := by
  have H := simplexCriticalNormalized_spectral_split 3 (by decide) a
  norm_num at H ⊢
  exact H

theorem simplexKet_ne_zero (d : ℕ) (hd : 0 < d) (a : Fin (d+1)) :
    simplexKet d a ≠ 0 := by
  intro h
  have H := simplexKet_overlap d hd a a
  simp [h] at H

theorem simplexProjector_range (d : ℕ) (hd : 0 < d) (a : Fin (d+1)) :
    LinearMap.range (simplexProjector d a).mulVecLin = ℂ ∙ simplexKet d a := by
  apply le_antisymm
  · rintro x ⟨y,rfl⟩
    rw [Matrix.mulVecLin_apply, simplexProjector_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  · apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    refine ⟨simplexKet d a,?_⟩
    rw [Matrix.mulVecLin_apply, simplexProjector_mulVec, simplexKet_overlap d hd, if_pos rfl, one_smul]

theorem simplexEffect_range (d : ℕ) (hd : 0 < d) (a : Fin (d+1)) :
    LinearMap.range (simplexEffect d a).mulVecLin = ℂ ∙ simplexKet d a := by
  have hn : ((d:ℂ)/((d+1:ℕ):ℂ)) ≠ 0 := div_ne_zero (by exact_mod_cast hd.ne')
    (by exact_mod_cast (show d+1≠0 by omega))
  apply le_antisymm
  · rintro x ⟨y,rfl⟩
    rw [Matrix.mulVecLin_apply, simplexEffect, Matrix.smul_mulVec, simplexProjector_mulVec]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  · apply Submodule.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    refine ⟨((d:ℂ)/((d+1:ℕ):ℂ))⁻¹ • simplexKet d a, ?_⟩
    rw [Matrix.mulVecLin_apply, simplexEffect, Matrix.smul_mulVec, Matrix.mulVec_smul,
      simplexProjector_mulVec, simplexKet_overlap d hd, if_pos rfl, one_smul,
      smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem simplexEffect_rank_one (d : ℕ) (hd : 0 < d) (a : Fin (d+1)) :
    Module.finrank ℂ (LinearMap.range (simplexEffect d a).mulVecLin) = 1 := by
  rw [simplexEffect_range d hd, finrank_span_singleton (simplexKet_ne_zero d hd a)]

theorem simplexProjector_orthogonal_dimension (d : ℕ) (hd : 0 < d) (a : Fin (d+1)) :
    Module.finrank ℂ (LinearMap.ker (simplexProjector d a).mulVecLin) = d-1 := by
  have H := LinearMap.finrank_range_add_finrank_ker (simplexProjector d a).mulVecLin
  rw [simplexProjector_range d hd, finrank_span_singleton (simplexKet_ne_zero d hd a)] at H
  simp at H
  omega

theorem simplexCriticalNormalized_eigenspaces (d : ℕ) (hd : 2 ≤ d) (a : Fin (d+1)) :
    Module.End.eigenspace (simplexCriticalNormalized d a).mulVecLin (1/(d:ℂ)^2) =
      LinearMap.range (simplexProjector d a).mulVecLin ∧
    Module.End.eigenspace (simplexCriticalNormalized d a).mulVecLin
      (((d+1 : ℕ):ℂ)/(d:ℂ)^2) = LinearMap.ker (simplexProjector d a).mulVecLin := by
  let P := simplexProjector d a
  let S := simplexCriticalNormalized d a
  let α : ℂ := 1/(d:ℂ)^2
  let β : ℂ := ((d+1 : ℕ):ℂ)/(d:ℂ)^2
  have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast (show d≠0 by omega)
  have hne : α ≠ β := by
    intro H
    unfold α β at H
    have hh : (1:ℂ) = (d+1 : ℕ) :=
      (div_left_inj' (pow_ne_zero 2 hd0)).mp H
    apply hd0
    push_cast at hh
    linear_combination -hh
  have hP (x : Fin d → ℂ) : P *ᵥ (P *ᵥ x) = P *ᵥ x := by
    rw [Matrix.mulVec_mulVec]
    exact congrArg (fun M : Local d => M *ᵥ x) (simplexProjector_projection d (by omega) a)
  have hsplit (x : Fin d → ℂ) : S *ᵥ x = α • (P *ᵥ x) + β • (x-P*ᵥ x) := by
    unfold S
    rw [simplexCriticalNormalized_spectral_split d hd a, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
  constructor
  · change Module.End.eigenspace S.mulVecLin α = LinearMap.range P.mulVecLin
    ext x
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]
    constructor
    · intro hx
      have H : (β-α) • (x-P*ᵥx) = 0 := by
        calc
          _ = S *ᵥ x - α • x := by rw [hsplit]; module
          _ = _ := by rw [hx, sub_self]
      have Hx : x-P*ᵥx = 0 :=
        (smul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hne.symm)
      exact ⟨x, (sub_eq_zero.mp Hx).symm⟩
    · rintro ⟨y,rfl⟩
      change S *ᵥ (P *ᵥ y) = α • (P *ᵥ y)
      rw [hsplit, hP, sub_self, smul_zero, add_zero]
  · change Module.End.eigenspace S.mulVecLin β = LinearMap.ker P.mulVecLin
    ext x
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply, LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hx
      have H : (α-β) • (P*ᵥx) = 0 := by
        calc
          _ = S *ᵥ x - β • x := by rw [hsplit]; module
          _ = _ := by rw [hx, sub_self]
      exact (smul_eq_zero.mp H).resolve_left (sub_ne_zero.mpr hne)
    · intro hx
      rw [hsplit, hx, smul_zero, sub_zero, zero_add]

theorem simplexQutrit_multiplicities (a : Fin 4) :
    Module.finrank ℂ (Module.End.eigenspace (simplexCriticalNormalized 3 a).mulVecLin (1/9 : ℂ)) = 1 ∧
    Module.finrank ℂ (Module.End.eigenspace (simplexCriticalNormalized 3 a).mulVecLin (4/9 : ℂ)) = 2 := by
  obtain ⟨h1,h2⟩ := simplexCriticalNormalized_eigenspaces 3 (by decide) a
  norm_num at h1 h2
  rw [h1,h2,simplexProjector_range 3 (by decide), finrank_span_singleton (simplexKet_ne_zero 3 (by decide) a),
    simplexProjector_orthogonal_dimension 3 (by decide)]
  norm_num

end WernerThreshold

namespace WernerThreshold
open Matrix
open scoped BigOperators ComplexConjugate ComplexOrder Matrix

private theorem simplex_some_positive {J : Type*} [Fintype J] (f : J → ℝ)
    (hf : ∑ j, f j = 1) : ∃ j, 0 < f j := by
  by_contra! h
  have H : ∑ j, f j ≤ 0 := Finset.sum_nonpos (fun j _ => h j)
  rw [hf] at H
  norm_num at H

private noncomputable def simplexQuadratic (x : Fin d → ℂ) : Local d →ₗ[ℂ] ℂ where
  toFun A := star x ⬝ᵥ (A *ᵥ x)
  map_add' A B := by rw [Matrix.add_mulVec, dotProduct_add]
  map_smul' c A := by rw [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply]

private theorem simplexKernel_in_each_positive {d : ℕ} {T : Type*} [Fintype T]
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t)
    (Q : T → Local d) (hQ : ∀ t, (Q t).PosSemidef)
    (a : Fin (d+1))
    (heq : simplexEffect d a = ∑ t, (w t:ℂ) • Q t)
    (t : T) (ht : 0 < w t) (x : Fin d → ℂ) (hx : simplexProjector d a *ᵥ x = 0) :
    Q t *ᵥ x = 0 := by
  have he : simplexEffect d a *ᵥ x = 0 := by
    rw [simplexEffect, Matrix.smul_mulVec, hx, smul_zero]
  have H := congrArg (simplexQuadratic x) heq
  have h0 : simplexQuadratic x (simplexEffect d a) = 0 := by
    change star x ⬝ᵥ (simplexEffect d a *ᵥ x) = 0
    rw [he, dotProduct_zero]
  rw [h0, map_sum] at H
  simp only [map_smul, smul_eq_mul] at H
  have HR := congrArg Complex.re H
  simp only [Complex.zero_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at HR
  have hnonneg (j : T) : 0 ≤ w j * (simplexQuadratic x (Q j)).re :=
    mul_nonneg (hw j) ((hQ j).re_dotProduct_nonneg x)
  have hle : w t * (simplexQuadratic x (Q t)).re ≤ 0 := by
    rw [HR]
    exact Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ _)
  have hz : (simplexQuadratic x (Q t)).re = 0 := by
    apply le_antisymm _ ((hQ t).re_dotProduct_nonneg x)
    by_contra! hbad
    exact (not_lt_of_ge hle) (mul_pos ht hbad)
  have him : (simplexQuadratic x (Q t)).im = 0 :=
    ((RCLike.nonneg_iff (K:=ℂ)).mp ((hQ t).dotProduct_mulVec_nonneg x)).2
  apply ((hQ t).dotProduct_mulVec_zero_iff (x := x)).mp
  exact Complex.ext hz him

private theorem simplex_support_projectors {d : ℕ} (hd : 0 < d) {T : Type*} [Fintype T]
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t)
    (Q : T → Local d) (hQ : ∀ t, (Q t).PosSemidef)
    (a : Fin (d+1))
    (heq : simplexEffect d a = ∑ t, (w t:ℂ) • Q t)
    (t : T) (ht : 0 < w t) :
    Q t = Q t * simplexProjector d a ∧ Q t = simplexProjector d a * Q t := by
  let P := simplexProjector d a
  have hnull : Q t * (1-P) = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
    apply simplexKernel_in_each_positive w hw Q hQ a heq t ht
    change P *ᵥ ((1-P) *ᵥ (Pi.single i 1)) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one,
      simplexProjector_projection d hd a, sub_self, Matrix.zero_mulVec]
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hnull
  refine ⟨hnull,?_⟩
  have H := congrArg Matrix.conjTranspose hnull
  rwa [Matrix.conjTranspose_mul, (simplexProjector_posSemidef d a).1.eq, (hQ t).1.eq] at H

private theorem supported_projector_hits_ray {d : ℕ} (hd : 0 < d) (a : Fin (d+1)) (Q : Local d)
    (h0 : Q ≠ 0) (hId : Q*Q=Q)
    (hR : Q=Q*simplexProjector d a) (hL : Q=simplexProjector d a*Q) :
    Q *ᵥ simplexKet d a = simplexKet d a := by
  let v := simplexKet d a
  have hvnz : v ≠ 0 := simplexKet_ne_zero d hd a
  have hqv : Q *ᵥ v ≠ 0 := by
    intro hz
    apply h0
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [Matrix.zero_mulVec]
    conv_lhs => rw [hR]
    rw [← Matrix.mulVec_mulVec, simplexProjector_mulVec, Matrix.mulVec_smul]
    change _ • (Q *ᵥ v) = _
    rw [hz, smul_zero]
  have hV : Q *ᵥ v = dotProduct (star v) (Q *ᵥ v) • v := by
    conv_lhs => rw [hL]
    rw [← Matrix.mulVec_mulVec, simplexProjector_mulVec]
  let c := dotProduct (star v) (Q *ᵥ v)
  have hc : c ≠ 0 := by
    intro hz
    apply hqv
    rw [hV]
    change c • v = _
    rw [hz, zero_smul]
  have HE : Q *ᵥ (Q *ᵥ v) = Q *ᵥ v := by rw [Matrix.mulVec_mulVec, hId]
  conv_lhs at HE => rw [hV]
  rw [Matrix.mulVec_smul] at HE
  change c • (Q *ᵥ v) = _ at HE
  have hc1 : c = 1 := by
    have H : (c-1) • (Q *ᵥ v) = 0 := by rw [sub_smul, one_smul, HE, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp H).resolve_right hqv)
  change Q *ᵥ v = _
  rw [hV]
  change c • v = v
  rw [hc1, one_smul]

/-- For d≥2 the simplex POVM is not a finite convex mixture of PVMs.
The same output alphabet allows zero outcomes and deterministic relabeling. -/
theorem simplexEffect_not_convex_pvm {d : ℕ} (hd : 2 ≤ d) {T : Type*} [Fintype T]
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (Q : T → Fin (d+1) → Local d)
    (hpos : ∀ t a, (Q t a).PosSemidef)
    (hproj : ∀ t a, Q t a * Q t a = Q t a)
    (hOrth : ∀ t a b, a≠b → Q t a * Q t b = 0)
    (hTotal : ∀ t, ∑ a, Q t a = 1)
    (hDecomp : ∀ a, simplexEffect d a = ∑ t, (w t:ℂ) • Q t a) :
    False := by
  classical
  have hp : ∃ t, 0 < w t := by
    by_contra! h
    have H : ∑ t, w t ≤ 0 := Finset.sum_nonpos (fun t _ => h t)
    rw [hw1] at H
    norm_num at H
  obtain ⟨t,ht⟩ := hp
  have hSide (a : Fin (d+1)) : Q t a = Q t a * simplexProjector d a ∧
      Q t a = simplexProjector d a * Q t a :=
    simplex_support_projectors (by omega) w hw (fun t => Q t a) (fun t => hpos t a) a
      (hDecomp a) t ht
  have hNotTwo (a b : Fin (d+1)) (hab : a≠b) (ha : Q t a ≠ 0) (hb : Q t b ≠ 0) : False := by
    have haV := supported_projector_hits_ray (by omega) a (Q t a) ha (hproj t a) (hSide a).1 (hSide a).2
    have hbV := supported_projector_hits_ray (by omega) b (Q t b) hb (hproj t b) (hSide b).1 (hSide b).2
    have hz : Q t a *ᵥ simplexKet d b = 0 := by
      conv_lhs => rw [← hbV]
      rw [Matrix.mulVec_mulVec, hOrth t a b hab, Matrix.zero_mulVec]
    conv_lhs at hz => rw [(hSide a).1]
    rw [← Matrix.mulVec_mulVec, simplexProjector_mulVec, simplexKet_overlap d (by omega),
      if_neg hab, Matrix.mulVec_smul, haV] at hz
    have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast (show d≠0 by omega)
    exact ((smul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr (inv_ne_zero hd0)))
      |> simplexKet_ne_zero d (by omega) a
  have hI : (1 : Local d) ≠ 0 := by
    intro h
    have H := congrArg Matrix.trace h
    rw [Matrix.trace_one, Matrix.trace_zero, Fintype.card_fin] at H
    exact (by exact_mod_cast (show d ≠ 0 by omega) : (d:ℂ) ≠ 0) H
  have hNonzero : ∃ a, Q t a ≠ 0 := by
    by_contra! hn
    apply hI
    rw [← hTotal t]
    exact Finset.sum_eq_zero (fun a _ => hn a)
  obtain ⟨a,ha⟩ := hNonzero
  have hQa : Q t a = 1 := by
    rw [← hTotal t, Finset.sum_eq_single a]
    · intro b _ hb
      by_contra hn
      exact hNotTwo a b hb.symm ha hn
    · simp
  have H := (hSide a).1
  rw [hQa, one_mul] at H
  have HE := congrArg Matrix.trace H
  rw [Matrix.trace_one, Fintype.card_fin, simplexProjector_trace d (by omega)] at HE
  have hd1 : d ≠ 1 := by omega
  exact hd1 (by exact_mod_cast HE)

/-- The simplex POVM is not obtainable even by taking a finite random
choice of PVM followed by an arbitrary finite stochastic relabeling. -/
theorem simplexEffect_not_pvm_postprocess_mixture {d : ℕ} (hd : 2 ≤ d)
    {T B : Type*} [Fintype T] [Fintype B]
    (w : T → ℝ) (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (Q : T → B → Local d)
    (hpos : ∀ t b, (Q t b).PosSemidef)
    (hproj : ∀ t b, Q t b * Q t b = Q t b)
    (hOrth : ∀ t b c, b≠c → Q t b * Q t c = 0)
    (hTotal : ∀ t, ∑ b, Q t b = 1)
    (p : T → B → Fin (d+1) → ℝ)
    (hp : ∀ t b a, 0 ≤ p t b a) (hp1 : ∀ t b, ∑ a, p t b a = 1)
    (hDecomp : ∀ a, simplexEffect d a = ∑ t, ∑ b, ((w t * p t b a : ℝ):ℂ) • Q t b) :
    False := by
  classical
  obtain ⟨t,ht⟩ := simplex_some_positive w hw1
  have hSide (b : B) :
      ∃ a : Fin (d+1), Q t b = Q t b * simplexProjector d a ∧
        Q t b = simplexProjector d a * Q t b := by
    obtain ⟨a,ha⟩ := simplex_some_positive (p t b) (hp1 t b)
    let W (j : T×B) := w j.1*p j.1 j.2 a
    let R (j : T×B) := Q j.1 j.2
    have H : simplexEffect d a = ∑ j, (W j:ℂ) • R j := by
      rw [Fintype.sum_prod_type]
      exact hDecomp a
    exact ⟨a, simplex_support_projectors (by omega) W
      (fun j => mul_nonneg (hw j.1) (hp j.1 j.2 a)) R (fun j => hpos j.1 j.2) a H
      (t,b) (mul_pos ht ha)⟩
  have hNotTwo (b c : B) (hbc : b≠c) (hb : Q t b ≠ 0) (hc : Q t c ≠ 0) : False := by
    obtain ⟨a,hR,hL⟩ := hSide b
    obtain ⟨e,hR',hL'⟩ := hSide c
    have hBa := supported_projector_hits_ray (by omega) a (Q t b) hb (hproj t b) hR hL
    have hCe := supported_projector_hits_ray (by omega) e (Q t c) hc (hproj t c) hR' hL'
    have H : Q t b *ᵥ simplexKet d e = 0 := by
      conv_lhs => rw [← hCe]
      rw [Matrix.mulVec_mulVec, hOrth t b c hbc, Matrix.zero_mulVec]
    conv_lhs at H => rw [hR]
    rw [← Matrix.mulVec_mulVec, simplexProjector_mulVec, simplexKet_overlap d (by omega),
      Matrix.mulVec_smul, hBa] at H
    have hd0 : (d:ℂ) ≠ 0 := by exact_mod_cast (show d≠0 by omega)
    have hnz : (if a=e then (1:ℂ) else -(d:ℂ)⁻¹) ≠ 0 := by
      by_cases hh : a=e <;> simp [hh,hd0]
    exact simplexKet_ne_zero d (by omega) a ((smul_eq_zero.mp H).resolve_left hnz)
  have hI : (1 : Local d) ≠ 0 := by
    intro h
    have H := congrArg Matrix.trace h
    rw [Matrix.trace_one, Matrix.trace_zero, Fintype.card_fin] at H
    exact (by exact_mod_cast (show d ≠ 0 by omega) : (d:ℂ) ≠ 0) H
  have hNonzero : ∃ b, Q t b ≠ 0 := by
    by_contra! hn
    apply hI
    rw [← hTotal t]
    exact Finset.sum_eq_zero (fun b _ => hn b)
  obtain ⟨b,hb⟩ := hNonzero
  have hQb : Q t b = 1 := by
    rw [← hTotal t, Finset.sum_eq_single b]
    · intro c _ hc
      by_contra hh
      exact hNotTwo b c hc.symm hb hh
    · simp
  obtain ⟨a,H,_⟩ := hSide b
  rw [hQb, one_mul] at H
  have HE := congrArg Matrix.trace H
  rw [Matrix.trace_one, Fintype.card_fin, simplexProjector_trace d (by omega)] at HE
  exact (by omega : d ≠ 1) (by exact_mod_cast HE)

end WernerThreshold

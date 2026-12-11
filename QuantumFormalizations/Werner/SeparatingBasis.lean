module

public import QuantumFormalizations.Werner.ProjectiveMatrices

/-! Two orthogonal pure states have a basis where their minimizing
outcomes are disjoint. -/

@[expose] public section

noncomputable section
open Matrix Set
open scoped BigOperators Matrix ComplexConjugate
namespace WernerThreshold
open WernerProjective

def coordinateEuclidean {d : ℕ} (v : Fin d → ℂ) : CSpace d :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin d => ℂ)).symm v

theorem coordinateEuclidean_inner {d : ℕ} (v w : Fin d → ℂ) :
    @inner ℂ _ _ (coordinateEuclidean v) (coordinateEuclidean w) = dotProduct (star v) w := by
  simp only [PiLp.inner_apply, RCLike.inner_apply', dotProduct, Pi.star_apply, Complex.star_def]
  rfl

theorem coordinateEuclidean_self {d : ℕ} (v : Fin d → ℂ)
    (hv : (∑ i, Complex.normSq (v i)) = 1) :
    @inner ℂ _ _ (coordinateEuclidean v) (coordinateEuclidean v) = 1 := by
  rw [coordinateEuclidean_inner]
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  simp_rw [mul_comm (conj _), Complex.mul_conj, ← Complex.ofReal_sum, hv, Complex.ofReal_one]

theorem basis_with_orthogonal_columns {d : ℕ} (a b : Fin d) (hab : a ≠ b)
    (v w : Fin d → ℂ)
    (hv : (∑ i, Complex.normSq (v i))=1) (hw : (∑ i, Complex.normSq (w i))=1)
    (hvW : dotProduct (star v) w = 0) :
    ∃ U : UnitaryMatrices d, unitaryColumn U a = v ∧ unitaryColumn U b = w := by
  let S : Set (Fin d) := {a,b}
  let f (i : Fin d) := if i=a then coordinateEuclidean v else coordinateEuclidean w
  have hV : Orthonormal ℂ (S.restrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : Fin d) = a ∨ (i : Fin d) = b := by simpa only [S, Set.mem_insert_iff, Set.mem_singleton_iff] using i.property
    have hj : (j : Fin d) = a ∨ (j : Fin d) = b := by simpa only [S, Set.mem_insert_iff, Set.mem_singleton_iff] using j.property
    have hEq : (i = j) ↔ ((i : Fin d) = (j : Fin d)) := Subtype.ext_iff
    have hzero : @inner ℂ _ _ (coordinateEuclidean v) (coordinateEuclidean w) = 0 :=
      (coordinateEuclidean_inner v w).trans hvW
    have hzero' : @inner ℂ _ _ (coordinateEuclidean w) (coordinateEuclidean v) = 0 := by
      rw [← inner_conj_symm, hzero, map_zero]
    change @inner ℂ _ _ (f i) (f j) = _
    rcases hi with hi | hi <;> rcases hj with hj | hj <;>
      simp only [f, hEq, hi, hj, hab, Ne.symm hab, ite_true, ite_false, coordinateEuclidean_self v hv,
        coordinateEuclidean_self w hw, hzero, hzero']
  have hdim : Module.finrank ℂ (CSpace d) = Fintype.card (Fin d) := by simp [CSpace]
  obtain ⟨B,hB⟩ := hV.exists_orthonormalBasis_extension_of_card_eq hdim
  let A := EuclideanSpace.basisFun (Fin d) ℂ
  let U : UnitaryMatrices d := ⟨A.toBasis.toMatrix B, A.toMatrix_orthonormalBasis_mem_unitary B⟩
  have ha : B a = coordinateEuclidean v := by simpa [f] using hB a (by simp [S])
  have hb : B b = coordinateEuclidean w := by simpa [f, Ne.symm hab] using hB b (by simp [S])
  refine ⟨U, ?_, ?_⟩
  · ext i
    change A.toBasis.toMatrix B i a = v i
    rw [Module.Basis.toMatrix_apply]
    change (B a) i = v i
    rw [ha]
    rfl
  · ext i
    change A.toBasis.toMatrix B i b = w i
    rw [Module.Basis.toMatrix_apply]
    change (B b) i = w i
    rw [hb]
    rfl

theorem unitary_inverse_column {d : ℕ} (U : UnitaryMatrices d) (i : Fin d) :
    (↑U⁻¹ : Local d) *ᵥ unitaryColumn U i = Pi.single i 1 := by
  have hcol : unitaryColumn U i = (U : Local d) *ᵥ Pi.single i 1 := by
    rw [Matrix.mulVec_single_one]
    rfl
  rw [hcol, Matrix.mulVec_mulVec]
  have H : (↑U⁻¹ : Local d) * (U : Local d) = 1 := Matrix.UnitaryGroup.star_mul_self U
  rw [H, Matrix.one_mulVec]

def flatTail (n : ℕ) : Fin (n+2) → ℂ :=
  fun i => if i=0 then 0 else (Real.sqrt (1/((n+1:ℕ):ℝ)) : ℂ)

theorem flatTail_nonzero_of_ne {n : ℕ} {i : Fin (n+2)} (hi : i≠0) : flatTail n i ≠ 0 := by
  simp only [flatTail, if_neg hi, Complex.ofReal_ne_zero]
  positivity

theorem flatTail_normSq (n : ℕ) : (∑ i, Complex.normSq (flatTail n i)) = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [flatTail, if_pos rfl, ite_true, Complex.normSq_zero, zero_add, Fin.succ_ne_zero, if_false,
    Complex.normSq_ofReal, Real.sq_sqrt (by positivity : 0 ≤ 1/((n+1:ℕ):ℝ)),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Real.mul_self_sqrt (by positivity)]
  field_simp

theorem exists_disjoint_min_basis {n : ℕ} (v w : Fin (n+2) → ℂ)
    (hv : (∑ i, Complex.normSq (v i))=1) (hw : (∑ i, Complex.normSq (w i))=1)
    (hvW : dotProduct (star v) w=0) :
    ∃ U : UnitaryMatrices (n+2), ∀ i,
      (leastRawExp (n+1) (pureBasisDiagonal (n+1) U v) < pureBasisDiagonal (n+1) U v i) ∨
      (leastRawExp (n+1) (pureBasisDiagonal (n+1) U w) < pureBasisDiagonal (n+1) U w i) := by
  let e : Fin (n+2) → ℂ := Pi.single 0 1
  have he : (∑ i, Complex.normSq (e i)) = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp [e]
    · intro i _ hi
      simp [e, Pi.single_eq_of_ne hi]
    · simp
  have hz : dotProduct (star (flatTail n)) e = 0 := by
    rw [dotProduct_single_one, Pi.star_apply]
    simp [flatTail]
  obtain ⟨V,hVv,hVw⟩ := basis_with_orthogonal_columns (0 : Fin (n+2)) 1 Fin.zero_ne_one'
    (flatTail n) e (flatTail_normSq n) he hz
  obtain ⟨W,hWv,hWw⟩ := basis_with_orthogonal_columns (0 : Fin (n+2)) 1 Fin.zero_ne_one'
    v w hv hw hvW
  let U := W * V⁻¹
  have hcol (i : Fin (n+2)) : (↑U⁻¹ : Local (n+2)) *ᵥ unitaryColumn W i = unitaryColumn V i := by
    rw [show U⁻¹ = V * W⁻¹ by simp [U]]
    change ((V : Local (n+2)) * (↑W⁻¹ : Local (n+2))) *ᵥ unitaryColumn W i = _
    rw [← Matrix.mulVec_mulVec, unitary_inverse_column, mulVec_single_one]
    rfl
  have hvv := hcol 0
  rw [hWv,hVv] at hvv
  have hww := hcol 1
  rw [hWw,hVw] at hww
  have hdv i : pureBasisDiagonal (n+1) U v i = Complex.normSq (flatTail n i) := by
    unfold pureBasisDiagonal
    rw [hvv]
  have hdw i : pureBasisDiagonal (n+1) U w i = Complex.normSq (e i) := by
    unfold pureBasisDiagonal
    rw [hww]
  refine ⟨U,fun i => ?_⟩
  by_cases hi : i=0
  · right
    subst i
    have hm : leastRawExp (n+1) (pureBasisDiagonal (n+1) U w) ≤ 0 := by
      calc
        _ ≤ pureBasisDiagonal (n+1) U w 1 := Finset.inf'_le _ (Finset.mem_univ _)
        _ = 0 := by rw [hdw]; simp [e, Pi.single_eq_of_ne (Fin.zero_ne_one' (n:=n+1)).symm]
    rw [hdw]
    exact hm.trans_lt (by simp [e])
  · left
    have hm : leastRawExp (n+1) (pureBasisDiagonal (n+1) U v) ≤ 0 := by
      calc
        _ ≤ pureBasisDiagonal (n+1) U v 0 := Finset.inf'_le _ (Finset.mem_univ _)
        _ = 0 := by rw [hdv]; simp [flatTail]
    rw [hdv]
    exact hm.trans_lt (Complex.normSq_pos.mpr (flatTail_nonzero_of_ne hi))

#print axioms WernerThreshold.exists_disjoint_min_basis
end WernerThreshold

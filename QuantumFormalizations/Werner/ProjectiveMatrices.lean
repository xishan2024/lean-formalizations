module

public import QuantumFormalizations.Werner.ProjectiveInequality
public import QuantumFormalizations.Werner.ComplexPolarization
public import QuantumFormalizations.Werner.Algebra
public import QuantumFormalizations.Werner.SpectralPOVM

/-! Rank-one basis projectors and the physical hidden-state diagonals. -/

@[expose] public section

noncomputable section
open MeasureTheory Matrix
open scoped BigOperators ComplexConjugate Matrix ComplexOrder
namespace WernerThreshold
open WernerProjective

variable {d : ℕ}

def unitaryColumn (U : UnitaryMatrices d) (i : Fin d) : Fin d → ℂ :=
  fun j => (U : Matrix (Fin d) (Fin d) ℂ) j i

def basisProjector (U : UnitaryMatrices d) (i : Fin d) : Local d :=
  outer (unitaryColumn U i)

theorem unitaryColumn_normalized (U : UnitaryMatrices d) (i : Fin d) :
    (∑ j, conj (unitaryColumn U i j) * unitaryColumn U i j) = 1 := by
  have H := congrArg (fun M : Local d => M i i) (Unitary.coe_star_mul_self U)
  have H' : ((star (U : Local d)) * (U : Local d)) i i = (1 : Local d) i i := H
  rw [Matrix.mul_apply] at H'
  simpa [unitaryColumn] using H'

theorem basisProjector_trace (U : UnitaryMatrices d) (i : Fin d) :
    (basisProjector U i).trace = 1 := by
  simpa only [Matrix.trace, Matrix.diag, basisProjector, outer, mul_comm] using
    unitaryColumn_normalized U i

theorem basisProjector_idempotent (U : UnitaryMatrices d) (i : Fin d) :
    basisProjector U i * basisProjector U i = basisProjector U i := by
  let v := unitaryColumn U i
  ext a b
  change (∑ k, (v a * conj (v k)) * (v k * conj (v b))) = v a * conj (v b)
  calc
    _ = ∑ k, (v a * conj (v b)) * (conj (v k) * v k) :=
      Finset.sum_congr rfl (fun k _ => by ring)
    _ = _ := by rw [← Finset.mul_sum, unitaryColumn_normalized, mul_one]

theorem outer_posSemidef (v : Fin d → ℂ) : (outer v).PosSemidef := by
  let M : Matrix (Fin d) (Fin 1) ℂ := fun i _ => v i
  have he : outer v = M * M.conjTranspose := by
    ext i j
    change outer v i j = (M*Mᴴ) i j
    rw [Matrix.mul_apply, Fintype.sum_unique, Matrix.conjTranspose_apply]
    rfl
  rw [he]
  exact Matrix.posSemidef_self_mul_conjTranspose M

theorem basisProjector_sum (U : UnitaryMatrices d) : (∑ i, basisProjector U i) = 1 := by
  have H : ((U : Local d) * star (U : Local d)) = 1 := Unitary.coe_mul_star_self U
  ext a b
  rw [Matrix.sum_apply, ← H, Matrix.mul_apply]
  rfl

theorem trace_outer_mul (v : Fin d → ℂ) (A : Local d) :
    (outer v * A).trace = sesqMatrix A v v := by
  rw [sesqMatrix_expand]
  change ∑ i, ∑ j, (v i * conj (v j)) * A j i = _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

def basisDiagonal (U : UnitaryMatrices d) (A : Local d) (i : Fin d) : ℝ :=
  (sesqMatrix A (unitaryColumn U i) (unitaryColumn U i)).re

theorem basisDiagonal_continuous (i : Fin d) :
    Continuous (fun p : UnitaryMatrices d × Local d => basisDiagonal p.1 p.2 i) := by
  simp_rw [basisDiagonal, sesqMatrix_expand, Complex.re_sum]
  have hc (j : Fin d) :
      Continuous (fun p : UnitaryMatrices d × Local d => unitaryColumn p.1 i j) :=
    (continuous_subtype_val.comp continuous_fst : Continuous (fun p : UnitaryMatrices d × Local d => (p.1 : Local d))).matrix_elem j i
  exact continuous_finset_sum _ fun j _ => continuous_finset_sum _ fun k _ =>
    Complex.continuous_re.comp
      (((Complex.continuous_conj.comp (hc j)).mul
        ((continuous_snd : Continuous (Prod.snd : UnitaryMatrices d × Local d → Local d)).matrix_elem j k)).mul (hc k))

theorem sesqMatrix_spectral (A : Local d) (hA : A.PosSemidef) (x : Fin d → ℂ) :
    sesqMatrix A x x = ∑ k, (hA.1.eigenvalues k : ℂ) *
      (Complex.normSq (∑ i, conj (x i) * spectralVector hA k i) : ℂ) := by
  rw [sesqMatrix_expand]
  simp_rw [spectralVector_entries hA, Finset.mul_sum, Finset.sum_mul]
  conv_lhs =>
    arg 2; ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Complex.mul_conj, map_sum, Fintype.sum_mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum, map_mul, Complex.conj_conj]
  exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))

theorem basisDiagonal_spectral {n : ℕ}
    (U : UnitaryMatrices (n+1)) (A : Local (n+1)) (hA : A.PosSemidef)
    (i : Fin (n+1)) :
    basisDiagonal U A i = ∑ k, hA.1.eigenvalues k *
      pureBasisDiagonal n U (spectralVector hA k) i := by
  simp only [basisDiagonal, sesqMatrix_spectral _ hA, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, pureBasisDiagonal]
  apply Finset.sum_congr rfl
  intro k _
  congr 1

theorem spectralVector_sum_normSq (A : Local d) (hA : A.PosSemidef) (k : Fin d) :
    (∑ j, Complex.normSq (spectralVector hA k j)) = 1 := by
  have H := congrArg Complex.re (spectralVector_normalized hA k)
  simp only [Complex.re_sum, mul_comm (conj _), Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at H
  exact H

theorem trace_one_sum_eigenvalues (A : Local d) (hA : A.PosSemidef) (ht : A.trace=1) :
    (∑ k, hA.1.eigenvalues k) = 1 := by
  have h := congrArg Complex.re ((spectralVector_trace hA).symm.trans ht)
  simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using h

theorem basisDiagonal_bounds {n : ℕ} (U : UnitaryMatrices (n+1))
    (A : Local (n+1)) (hA : A.PosSemidef) (ht : A.trace=1) (i : Fin (n+1)) :
    0 ≤ basisDiagonal U A i ∧ basisDiagonal U A i ≤ 1 := by
  rw [basisDiagonal_spectral U A hA]
  constructor
  · exact Finset.sum_nonneg fun k _ => mul_nonneg (hA.eigenvalues_nonneg k) (Complex.normSq_nonneg _)
  · rw [← trace_one_sum_eigenvalues A hA ht]
    apply Finset.sum_le_sum
    intro k _
    have he : (∑ j, pureBasisDiagonal n U (spectralVector hA k) j) = 1 :=
      (unitary_preserves_normSq_sum U⁻¹ _).trans (spectralVector_sum_normSq A hA k)
    have hle : pureBasisDiagonal n U (spectralVector hA k) i ≤ 1 := by
      rw [← he]
      exact Finset.single_le_sum (fun j _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
    simpa using mul_le_mul_of_nonneg_left hle (hA.eigenvalues_nonneg k)

#print axioms WernerThreshold.basisDiagonal_spectral
end WernerThreshold

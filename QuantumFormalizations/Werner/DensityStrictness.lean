module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable

public import QuantumFormalizations.Werner.StrictMinimum
public import QuantumFormalizations.Werner.SeparatingBasis

/-! A rank-one state minimizes the Haar-averaged smallest diagonal.
Every density matrix with two positive eigenvalues is strictly above it. -/

@[expose] public section

noncomputable section
open MeasureTheory Matrix
open scoped BigOperators Matrix ComplexOrder ComplexConjugate
namespace WernerThreshold
open WernerProjective
set_option synthInstance.maxHeartbeats 200000

theorem spectralVectors_orthogonal {d : ℕ} (A : Local d) (hA : A.PosSemidef)
    {a b : Fin d} (hab : a ≠ b) :
    dotProduct (star (spectralVector hA a)) (spectralVector hA b) = 0 := by
  let U := hA.1.eigenvectorUnitary
  have H := congrArg (fun M : Local d => M a b) (Unitary.coe_star_mul_self U)
  have H' : ((star (U : Local d)) * (U : Local d)) a b = (1 : Local d) a b := H
  rw [Matrix.mul_apply] at H'
  simpa [spectralVector, U, dotProduct, Matrix.one_apply, hab] using H'

theorem pureBasisDiagonal_continuous {n : ℕ} (v : Fin (n+1) → ℂ) (i : Fin (n+1)) :
    Continuous (fun U : UnitaryMatrices (n+1) => pureBasisDiagonal n U v i) := by
  have h : Continuous (fun U : UnitaryMatrices (n+1) =>
      (((↑U⁻¹ : Local (n+1)) *ᵥ v) i)) :=
    (continuous_apply i).comp ((continuous_subtype_val.comp continuous_inv).matrix_mulVec continuous_const)
  have hn : Continuous Complex.normSq := by
    rw [show Complex.normSq = fun z : ℂ => ‖z‖^2 from funext (fun z => (Complex.sq_norm z).symm)]
    exact continuous_norm.pow 2
  exact hn.comp h

theorem leastRawExp_pureBasisDiagonal {n : ℕ} (v : Fin (n+1) → ℂ)
    (hv : (∑ i, Complex.normSq (v i))=1) (U : UnitaryMatrices (n+1)) :
    leastRawExp n (pureBasisDiagonal n U v) = basisOverlapMin n U v := by
  have ht : (∑ i, pureBasisDiagonal n U v i) = 1 :=
    (unitary_preserves_normSq_sum U⁻¹ _).trans hv
  change _ = leastRawExp n (pureBasisDiagonal n U v) / (∑ i, pureBasisDiagonal n U v i)
  rw [ht, div_one]

def sharedBasisMinimum {n : ℕ} (A : Local (n+1)) (U : UnitaryMatrices (n+1)) : ℝ :=
  leastRawExp n (basisDiagonal U A)

theorem sharedBasisMinimum_continuous {n : ℕ} (A : Local (n+1)) :
    Continuous (sharedBasisMinimum A) :=
  Continuous.finset_inf'_apply Finset.univ_nonempty fun i _ =>
    (basisDiagonal_continuous i).comp (continuous_id.prodMk continuous_const)

theorem sharedBasisMinimum_spectral {n : ℕ} (A : Local (n+1)) (hA : A.PosSemidef)
    (ht : A.trace=1) :
    (∫ U, ∑ j, hA.1.eigenvalues j * leastRawExp n
      (pureBasisDiagonal n U (spectralVector hA j)) ∂unitaryHaar (n+1)) =
      1/(((n:ℝ)+1)^2) := by
  have hnorm (j) := spectralVector_sum_normSq A hA j
  have hvnz (j : Fin (n+1)) : spectralVector hA j ≠ 0 := by
    intro he
    have h := hnorm j
    simp [he] at h
  simp_rw [fun (j : Fin (n+1)) U => leastRawExp_pureBasisDiagonal _ (hnorm j) U]
  rw [integral_finset_sum _ (fun j _ =>
    (basisOverlapMin_integrable (spectralVector hA j)).const_mul _)]
  simp_rw [integral_const_mul, fun j => haar_basis_expected_min (spectralVector hA j) (hvnz j)]
  rw [← Finset.sum_mul, trace_one_sum_eigenvalues A hA ht, one_mul]

theorem sharedBasisMinimum_average_ge {n : ℕ} (A : Local (n+1)) (hA : A.PosSemidef)
    (ht : A.trace=1) :
    1/(((n:ℝ)+1)^2) ≤ ∫ U, sharedBasisMinimum A U ∂unitaryHaar (n+1) := by
  rw [← sharedBasisMinimum_spectral A hA ht]
  apply integral_mono
  · simp_rw [fun (j : Fin (n+1)) U =>
      leastRawExp_pureBasisDiagonal _ (spectralVector_sum_normSq A hA j) U]
    exact integrable_finset_sum _ (fun j _ => (basisOverlapMin_integrable (spectralVector hA j)).const_mul _)
  · exact (sharedBasisMinimum_continuous A).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · intro U
    unfold sharedBasisMinimum
    have he : basisDiagonal U A = fun i => ∑ j, hA.1.eigenvalues j *
        pureBasisDiagonal n U (spectralVector hA j) i :=
      funext (basisDiagonal_spectral U A hA)
    rw [he]
    exact finite_min_mix_le _ _ hA.eigenvalues_nonneg

instance unitaryHaar_openPositive (d : ℕ) : (unitaryHaar d).IsOpenPosMeasure := by
  unfold unitaryHaar
  infer_instance

theorem sharedBasisMinimum_average_strict {n : ℕ} (A : Local (n+2))
    (hA : A.PosSemidef) (ht : A.trace=1) (a b : Fin (n+2)) (hab : a ≠ b)
    (ha : 0<hA.1.eigenvalues a) (hb : 0<hA.1.eigenvalues b) :
    1/(((n:ℝ)+2)^2) < ∫ U, sharedBasisMinimum A U ∂unitaryHaar (n+2) := by
  obtain ⟨U₀,hU₀⟩ := exists_disjoint_min_basis (spectralVector hA a) (spectralVector hA b)
    (spectralVector_sum_normSq A hA a) (spectralVector_sum_normSq A hA b)
    (spectralVectors_orthogonal A hA hab)
  let p := fun U j i => pureBasisDiagonal (n+1) U (spectralVector hA j) i
  have hp := strict_min_average (unitaryHaar (n+2)) hA.1.eigenvalues p hA.eigenvalues_nonneg
    (fun j i => pureBasisDiagonal_continuous (spectralVector hA j) i) a b ha hb U₀ hU₀
  change (∫ U, ∑ j, hA.1.eigenvalues j * leastRawExp (n+1) (p U j) ∂unitaryHaar (n+2)) <
    (∫ U, leastRawExp (n+1) (fun i => ∑ j, hA.1.eigenvalues j * p U j i) ∂unitaryHaar (n+2)) at hp
  rw [sharedBasisMinimum_spectral A hA ht] at hp
  simp_rw [show ∀ (U : UnitaryMatrices (n+2)) i,
      (∑ j, hA.1.eigenvalues j * p U j i) = basisDiagonal U A i from
    fun U i => (basisDiagonal_spectral U A hA i).symm] at hp
  have hnum : (((n+1:ℕ):ℝ)+1) = (n:ℝ)+2 := by push_cast; ring
  rw [hnum] at hp
  exact hp

#print axioms WernerThreshold.sharedBasisMinimum_average_strict
end WernerThreshold

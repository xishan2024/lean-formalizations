import QuantumFormalizations.Werner.Algebra
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace WernerThreshold
open scoped BigOperators ComplexConjugate ComplexOrder Matrix

private theorem exchange_hermitian (d : ℕ) : (exchange d).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, exchange]
  by_cases h1 : p.1 = q.2 <;> by_cases h2 : p.2 = q.1 <;>
    simp [h1,h2, eq_comm (a := q.1), eq_comm (a := q.2)]

private theorem exchange_square (d : ℕ) : exchange d * exchange d = 1 := by
  ext p q
  rw [Matrix.mul_apply, Finset.sum_eq_single p.swap]
  · simp only [exchange, Prod.fst_swap, Prod.snd_swap, if_true, one_mul, Matrix.one_apply]
    simp only [Prod.ext_iff]
    split_ifs <;> simp_all
  · intro b _ hb
    have H : ¬ (p.1 = b.2 ∧ p.2 = b.1) := by
      intro h
      exact hb (Prod.ext h.2.symm h.1.symm)
    unfold exchange
    by_cases h : p.1=b.2
    · have h' : p.2 ≠ b.1 := fun hn => H ⟨h,hn⟩
      simp [h,h']
    · simp [h]
  · simp

private theorem trace_exchange (d : ℕ) : (exchange d).trace = (d : ℂ) := by
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp [Matrix.diag, exchange, eq_comm]

private theorem psd_realScale {T : Type*} [Fintype T] {A : Matrix T T ℂ}
    (hA : A.PosSemidef) {r : ℝ} (hr : 0 ≤ r) : ((r : ℂ) • A).PosSemidef := by
  refine ⟨?_, fun v => ?_⟩
  · change ((r : ℂ) • A)ᴴ = (r : ℂ) • A
    rw [Matrix.conjTranspose_smul, hA.1]
    simp
  · rw [Matrix.smul_mulVec_assoc, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr hr) (hA.2 v)

private theorem exchange_complement_psd (d : ℕ) : (1 - exchange d).PosSemidef := by
  let B := 1-exchange d
  have hs : Bᴴ = B := (Matrix.isHermitian_one.sub (exchange_hermitian d))
  have hp : (Bᴴ * B).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hB : Bᴴ * B = (2 : ℂ) • B := by
    rw [hs]
    simp only [B, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, exchange_square]
    rw [two_smul ℂ]
    abel
  rw [hB] at hp
  have h := psd_realScale hp (show 0 ≤ (1/2 : ℝ) by norm_num)
  rw [smul_smul, show ((1/2 : ℝ) : ℂ) * 2 = 1 by norm_num, one_smul] at h
  exact h

theorem state_valid_density {d : ℕ} (hd : 2 ≤ d) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    (state d (η : ℂ)).PosSemidef ∧ (state d (η : ℂ)).trace = 1 := by
  have hdR : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd1 : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  constructor
  · let r := (1-η)/(d : ℝ)^2
    let s := η/((d : ℝ)*((d : ℝ)-1))
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr h1) (sq_nonneg _)
    have hs : 0 ≤ s := div_nonneg h0 (mul_nonneg (by positivity) (sub_nonneg.mpr hdR.le))
    have hW : whiteWeight d (η:ℂ) = (r : ℂ) := by push_cast [whiteWeight, r]; rfl
    have hA : antisymmetricWeight d (η:ℂ) = (s : ℂ) := by push_cast [antisymmetricWeight, s]; rfl
    rw [state, hW, hA]
    have hp := psd_realScale (A := (1 : Bipartite d)) Matrix.PosSemidef.one hr
    have hn := psd_realScale (exchange_complement_psd d) hs
    exact ⟨hp.1.add hn.1, fun v => by
      rw [Matrix.add_mulVec, dotProduct_add]
      exact add_nonneg (hp.2 v) (hn.2 v)⟩
  · rw [state, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
      Matrix.trace_one, trace_exchange]
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, smul_eq_mul, whiteWeight, antisymmetricWeight]
    field_simp <;> ring

theorem state_swap_parameter {d : ℕ} (hd : 2 ≤ d) (η : ℂ) :
    (exchange d * state d η).trace = (1 - η) / (d : ℂ) - η := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd1 : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  rw [state, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, Matrix.mul_sub, mul_one,
    exchange_square, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_sub,
    trace_exchange, Matrix.trace_one]
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, smul_eq_mul, whiteWeight, antisymmetricWeight]
  field_simp <;> ring

theorem state_marginal {d : ℕ} (hd : 2 ≤ d) (η : ℂ) :
    conditional (1 : Local d) (state d η) = (d : ℂ)⁻¹ • (1 : Local d) := by
  have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd1 : (d : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ 1 by omega))
  rw [conditional_state]
  ext i j
  by_cases hij : i=j <;>
    simp only [whiteWeight, antisymmetricWeight, Matrix.trace_one, Fintype.card_fin, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hij, if_true, if_false, smul_eq_mul] <;>
    field_simp <;> ring

end WernerThreshold

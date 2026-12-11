module

public import Mathlib.Data.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

/-! Algebra for the arbitrary-dimensional Werner-state POVM threshold.
Comparison source: Zhang and Chen, arXiv:2612.03902v1, equations (2), (4), (6) and (8).
The probabilistic construction and projective steering inequality are not assumed or
claimed by this file. -/

@[expose] public section

noncomputable section


namespace WernerThreshold

open scoped BigOperators ComplexConjugate

abbrev Local (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Bipartite (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

/-- Exchange operator on the tensor product in the common local basis. -/
def exchange (d : ℕ) : Bipartite d :=
  fun p q => if p.1 = q.2 then if p.2 = q.1 then 1 else 0 else 0

noncomputable def whiteWeight (d : ℕ) (η : ℂ) : ℂ :=
  (1 - η) / (d : ℂ)^2

noncomputable def antisymmetricWeight (d : ℕ) (η : ℂ) : ℂ :=
  η / ((d : ℂ)*((d : ℂ)-1))

/-- Equation (2); η is the weight of the normalized antisymmetric state. -/
noncomputable def state (d : ℕ) (η : ℂ) : Bipartite d :=
  whiteWeight d η • 1 + antisymmetricWeight d η • (1 - exchange d)

/-- Partial trace of (M ⊗ I)ρ over Alice, written in coordinates. -/
noncomputable def conditional {d : ℕ} (M : Local d) (ρ : Bipartite d) : Local d :=
  fun b b' => ∑ i : Fin d, ∑ j : Fin d, M i j * ρ (j,b) (i,b')

/-- The matrix partial trace of a bipartite operator over Alice. -/
noncomputable def partialTraceAlice {d : ℕ} (ρ : Bipartite d) : Local d :=
  fun b b' => ∑ i : Fin d, ρ (i,b) (i,b')

/-- Tensoring Alice's effect with Bob's identity, in the common basis. -/
def effectOnAlice {d : ℕ} (M : Local d) : Bipartite d :=
  fun p q => if p.2 = q.2 then M p.1 q.1 else 0

theorem conditional_eq_partialTrace {d : ℕ} (M : Local d) (ρ : Bipartite d) :
    conditional M ρ = partialTraceAlice (effectOnAlice M * ρ) := by
  ext b b'
  simp [conditional, partialTraceAlice, effectOnAlice, Matrix.mul_apply,
    Fintype.sum_prod_type, ite_mul, eq_comm]

theorem conditional_add {d : ℕ} (M : Local d) (R S : Bipartite d) :
    conditional M (R + S) = conditional M R + conditional M S := by
  ext b b'
  simp [conditional, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem conditional_sub {d : ℕ} (M : Local d) (R S : Bipartite d) :
    conditional M (R - S) = conditional M R - conditional M S := by
  ext b b'
  simp [conditional, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem conditional_smul {d : ℕ} (M : Local d) (c : ℂ) (R : Bipartite d) :
    conditional M (c • R) = c • conditional M R := by
  ext b b'
  simp only [conditional, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

@[simp] theorem conditional_exchange {d : ℕ} (M : Local d) :
    conditional M (exchange d) = M := by
  ext b b'
  simp [conditional, exchange, mul_ite, eq_comm]

@[simp] theorem conditional_identity {d : ℕ} (M : Local d) :
    conditional M (1 : Bipartite d) = Matrix.trace M • 1 := by
  ext b b'
  by_cases h : b = b'
  · subst b'
    simp [conditional, Matrix.one_apply, Prod.ext_iff, Matrix.trace, mul_ite, eq_comm]
  · simp [conditional, Matrix.one_apply, Prod.ext_iff, Matrix.trace, h, mul_ite]

theorem conditional_state {d : ℕ} (M : Local d) (η : ℂ) :
    conditional M (state d η) =
      whiteWeight d η • (Matrix.trace M • 1) +
      antisymmetricWeight d η • (Matrix.trace M • 1 - M) := by
  rw [state, conditional_add, conditional_smul, conditional_smul, conditional_sub,
    conditional_identity, conditional_exchange]

noncomputable def critical (d : ℕ) : ℂ := 1 - 1 / (d : ℂ)

/-- Equation (4) at critical visibility, without any restriction on effect rank. -/
theorem conditional_critical {d : ℕ} (hd : 2 ≤ d) (M : Local d) :
    conditional M (state d (critical d)) =
      (1 / (d : ℂ)^2) •
        ((((d : ℂ)+1)*(Matrix.trace M / (d : ℂ))) • (1 : Local d) - M) := by
  have hr : 2 ≤ (d : ℝ) := by exact_mod_cast hd
  have h0 : (d : ℂ) ≠ 0 := by
    intro h
    have hz := congrArg Complex.re h
    simp at hz
    linarith
  have h1 : (d : ℂ) - 1 ≠ 0 := by
    intro h
    have hz := congrArg Complex.re h
    simp at hz
    linarith
  rw [conditional_state]
  ext i j
  simp only [critical, whiteWeight, antisymmetricWeight, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.sub_apply]
  field_simp <;> ring

/-- On a rank-one projector, the antisymmetric contribution to a matched outcome vanishes. -/
theorem matching_projector {d : ℕ} (M : Local d) (η : ℂ)
    (htrace : Matrix.trace M = 1) (hproj : M * M = M) :
    Matrix.trace (M * conditional M (state d η)) = whiteWeight d η := by
  rw [conditional_state]
  simp [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_add,
    Matrix.trace_smul, htrace, hproj]

/-- The scalar visibility comparison in the projective upper-bound argument. -/
theorem matching_below_bound {d : ℕ} (hd : 2 ≤ d) (η : ℝ) :
    (1 - η) / (d : ℝ) < 1 / (d : ℝ)^2 ↔ 1 - 1 / (d : ℝ) < η := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  rw [div_lt_iff₀ hd']
  rw [show 1 / (d : ℝ)^2 * (d : ℝ) = 1 / (d : ℝ) by field_simp <;> ring]
  constructor <;> intro h <;> linarith

/-- An outer product of a vector with its conjugate transpose. -/
def outer {d : ℕ} (z : Fin d → ℂ) : Local d :=
  fun i j => z i * conj (z j)

/-- In the signed Gaussian update, unbiased signs cancel the cross terms. -/
theorem signed_kick_second_moment {d : ℕ} (z w : Fin d → ℂ) :
    ((1/2 : ℂ) • (outer (z + w) + outer (z - w))) = outer z + outer w := by
  ext i j
  simp only [outer, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
    Pi.add_apply, Pi.sub_apply, map_add, map_sub]
  ring

end WernerThreshold


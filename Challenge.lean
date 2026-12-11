module

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Defs

/-!
# Zhang–Chen exact Werner steering statements

The common hidden-state model is quantified over standard Borel outcome spaces.
In the two-copy statement the joint projective tests act on both copies on Alice's side.
-/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Matrix Set Function
open scoped BigOperators MeasureTheory ComplexOrder Matrix

namespace WernerThreshold

/-- A local operator in the fixed computational basis. -/
abbrev Local (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
/-- An operator on two local systems with the pair basis. -/
abbrev Bipartite (d : ℕ) := Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

/-- Exchange operator on the tensor product in the common local basis. -/
def exchange (d : ℕ) : Bipartite d :=
  fun p q => if p.1 = q.2 then if p.2 = q.1 then 1 else 0 else 0

/-- The coefficient of the identity part of the Werner density matrix. -/
noncomputable def whiteWeight (d : ℕ) (η : ℂ) : ℂ :=
  (1 - η) / (d : ℂ)^2

/-- The coefficient of identity minus swap in the antisymmetric part. -/
noncomputable def antisymmetricWeight (d : ℕ) (η : ℂ) : ℂ :=
  η / ((d : ℂ)*((d : ℂ)-1))

/-- Equation (2); η is the weight of the normalized antisymmetric state. -/
noncomputable def state (d : ℕ) (η : ℂ) : Bipartite d :=
  whiteWeight d η • 1 + antisymmetricWeight d η • (1 - exchange d)

/-- Partial trace of (M ⊗ I)ρ over Alice, written in coordinates. -/
noncomputable def conditional {d : ℕ} (M : Local d) (ρ : Bipartite d) : Local d :=
  fun b b' => ∑ i : Fin d, ∑ j : Fin d, M i j * ρ (j,b) (i,b')

/-- The critical visibility, embedded in the complex numbers. -/
noncomputable def critical (d : ℕ) : ℂ := 1 - 1 / (d : ℂ)

/-- A finite-dimensional POVM on an arbitrary outcome measurable space.
Countable additivity is entrywise on measurable disjoint unions. -/
structure BorelPOVM (d : ℕ) (O : Type*) [MeasurableSpace O] where
  effect : Set O → Matrix (Fin d) (Fin d) ℂ
  effect_empty : effect ∅ = 0
  effect_univ : effect univ = 1
  positive : ∀ S, MeasurableSet S → (effect S).PosSemidef
  additive : ∀ (S : ℕ → Set O), (∀ k, MeasurableSet (S k)) →
    Pairwise (Disjoint on S) → ∀ i j : Fin d,
      HasSum (fun k => effect (S k) i j) (effect (⋃ k, S k) i j)

/-- A single probability law of density matrices with a Markov response for
each POVM on a nonempty standard Borel outcome space. The measurable outcome
event identities reproduce Alice's physical assemblage on Bob's system. -/
def HasCommonWernerLHS (d : ℕ) (η : ℝ) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (τ : Ω → Local d),
    IsProbabilityMeasure μ ∧
    @Measurable Ω (Fin d → Fin d → ℂ) _ _ τ ∧
    (∀ x, (τ x).PosSemidef) ∧ (∀ x, (τ x).trace = 1) ∧
    ∀ (O : Type) [MeasurableSpace O] [StandardBorelSpace O] [Nonempty O]
      (M : BorelPOVM d O), ∃ κ : Kernel Ω O, IsMarkovKernel κ ∧
      ∀ S, MeasurableSet S → ∀ i j,
        (∫ x, (κ x S).toReal • τ x i j ∂μ) =
          conditional (M.effect S) (state d (η : ℂ)) i j

/-- The basis index on two local copies held by one party. -/
abbrev Twin (d : ℕ) := Fin d × Fin d
/-- A matrix over the reordered two-copy Alice–Bob tensor product. -/
abbrev TwinState (d : ℕ) := Matrix (Twin d × Twin d) (Twin d × Twin d) ℂ

/-- Tensor product of the two independent Werner-pair states, reordered as A₁A₂:B₁B₂. -/
noncomputable def twinState {d : ℕ} (ρ : Bipartite d) : TwinState d :=
  fun p q => ρ (p.1.1,p.2.1) (q.1.1,q.2.1) * ρ (p.1.2,p.2.2) (q.1.2,q.2.2)

/-- Bob’s unnormalized two-copy conditional state after applying Alice’s effect. -/
noncomputable def twinConditional {d : ℕ} (M : Bipartite d) (ρ : TwinState d) : Bipartite d :=
  fun b b' => ∑ a : Twin d, ∑ a' : Twin d, M a a' * ρ (a',b) (a,b')

/-- A finite family of positive projections that sums to identity. -/
def IsPhysicalPVM {J L : Type*} [Fintype J] [DecidableEq J] [Fintype L]
    (A : L → Matrix J J ℂ) : Prop :=
  (∀ a, (A a).PosSemidef) ∧ (∀ a, A a*A a=A a) ∧ (∑ a, A a) = 1

/-- Existence of a single hidden-state probability law reproducing all finite projective measurement assemblages on two copies. -/
def HasTwinProjectiveLHS {d : ℕ} (ρ : TwinState d) : Prop :=
  ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : Measure Ω) (τ : Ω → Bipartite d),
    IsProbabilityMeasure μ ∧ @Measurable Ω (Twin d → Twin d → ℂ) _ _ τ ∧
    (∀ x, (τ x).PosSemidef) ∧ (∀ x, (τ x).trace=1) ∧
    ∀ (L : Type) [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
      (A : L → Bipartite d), IsPhysicalPVM A →
      ∃ κ : Kernel Ω L, IsMarkovKernel κ ∧
        ∀ a i j, (∫ x, (κ x {a}).toReal • τ x i j ∂μ) = twinConditional (A a) ρ i j

end WernerThreshold

open WernerThreshold

namespace WernerPalomar

/-- Exact single-copy POVM steering threshold for standard Borel outcomes. -/
theorem singleCopy {d : ℕ} (hd : 2 ≤ d) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    HasCommonWernerLHS d η ↔ η ≤ 1 - 1 / (d : ℝ) := by
  sorry

/-- The critical Werner state is unsteerable at one copy but steerable by projective
measurements at two copies, including at local dimension two. -/
theorem twoCopies {d : ℕ} (hd : 2 ≤ d) :
    HasCommonWernerLHS d (1 - 1 / (d : ℝ)) ∧
      ¬ HasTwinProjectiveLHS (twinState (state d (critical d))) := by
  sorry

end WernerPalomar

end

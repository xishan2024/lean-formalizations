module

public import QuantumFormalizations.HammingBound.BernsteinAffineInteger
public import QuantumFormalizations.HammingBound.DyadicBox
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped Matrix

def coreBoxD (i : Fin 7) (j : Fin 3) : ℕ :=
  match i.val,j.val with
  | 0, 0 => 1
  | 0, 1 => 2
  | 0, 2 => 2
  | 1, 0 => 1
  | 1, 1 => 2
  | 1, 2 => 2
  | 2, 0 => 1
  | 2, 1 => 2
  | 2, 2 => 2
  | 3, 0 => 2
  | 3, 1 => 2
  | 3, 2 => 2
  | 4, 0 => 2
  | 4, 1 => 4
  | 4, 2 => 2
  | 5, 0 => 2
  | 5, 1 => 4
  | 5, 2 => 4
  | 6, 0 => 2
  | 6, 1 => 4
  | 6, 2 => 4
  | _, _ => 0

def coreBoxL (i : Fin 7) (j : Fin 3) : ℕ :=
  match i.val,j.val with
  | 0, 0 => 0
  | 0, 1 => 0
  | 0, 2 => 0
  | 1, 0 => 0
  | 1, 1 => 0
  | 1, 2 => 1
  | 2, 0 => 0
  | 2, 1 => 1
  | 2, 2 => 1
  | 3, 0 => 1
  | 3, 1 => 1
  | 3, 2 => 0
  | 4, 0 => 0
  | 4, 1 => 2
  | 4, 2 => 0
  | 5, 0 => 0
  | 5, 1 => 3
  | 5, 2 => 0
  | 6, 0 => 0
  | 6, 1 => 3
  | 6, 2 => 1
  | _, _ => 0

theorem coreBoxD_pos (i : Fin 7) (j : Fin 3) : 0<coreBoxD i j := by
  fin_cases i <;> fin_cases j <;> decide

private theorem coreBoxArg_exists (x : Fin 3 → ℝ) (i : Fin 7)
    (h : ∀ j, (coreBoxL i j:ℝ)≤(coreBoxD i j:ℝ)*x j ∧
      (coreBoxD i j:ℝ)*x j≤(coreBoxL i j:ℝ)+1) :
    ∃ y, InUnitCube y ∧ affineBoxArg 3 (coreBoxD i) (coreBoxL i) (fun _ => 1) y=x := by
  let y (j : Fin 3) := (coreBoxD i j:ℝ)*x j-(coreBoxL i j:ℝ)
  refine ⟨y,?_,?_⟩
  · intro j
    rcases h j with ⟨h1,h2⟩
    dsimp [y]
    constructor <;> linarith
  · funext j
    have hD : (coreBoxD i j:ℝ)≠0 := by exact_mod_cast (coreBoxD_pos i j).ne'
    simp only [affineBoxArg,Nat.cast_one,one_mul]
    dsimp [y]
    field_simp [hD] <;> ring

/-- The seven boxes used by both interior half-gap certificates cover
the entire normalized cube, including endpoints. -/
theorem coreHalfGap_box_cover (x : Fin 3 → ℝ) (hx : InUnitCube x) :
    ∃ i : Fin 7, ∃ y, InUnitCube y ∧
      affineBoxArg 3 (coreBoxD i) (coreBoxL i) (fun _ => 1) y=x := by
  have h₀ := hx 0
  have h₁ := hx 1
  have h₂ := hx 2
  rcases h₀ with ⟨h0,h0'⟩
  rcases h₁ with ⟨h1,h1'⟩
  rcases h₂ with ⟨h2,h2'⟩
  have hF (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by omega
  by_cases hY : x 1≤1/2
  · by_cases hP : x 2≤1/2
    · refine ⟨0,coreBoxArg_exists x 0 ?_⟩
      intro j
      rcases hF j with rfl|rfl|rfl <;> norm_num [coreBoxD,coreBoxL] <;> (try constructor) <;> linarith
    · refine ⟨1,coreBoxArg_exists x 1 ?_⟩
      intro j
      rcases hF j with rfl|rfl|rfl <;> norm_num [coreBoxD,coreBoxL] <;> (try constructor) <;> linarith
  · by_cases hP : x 2≤1/2
    · by_cases hX : x 0≤1/2
      · by_cases hY' : x 1≤3/4
        · refine ⟨4,coreBoxArg_exists x 4 ?_⟩
          intro j
          rcases hF j with rfl|rfl|rfl <;> norm_num [coreBoxD,coreBoxL] <;> (try constructor) <;> linarith
        · by_cases hP' : x 2≤1/4
          · refine ⟨5,coreBoxArg_exists x 5 ?_⟩
            intro j
            rcases hF j with rfl|rfl|rfl <;> norm_num [coreBoxD,coreBoxL] <;> (try constructor) <;> linarith
          · refine ⟨6,coreBoxArg_exists x 6 ?_⟩
            intro j
            rcases hF j with rfl|rfl|rfl <;> norm_num [coreBoxD,coreBoxL] <;> (try constructor) <;> linarith
      · refine ⟨3,coreBoxArg_exists x 3 ?_⟩
        intro j
        rcases hF j with rfl|rfl|rfl <;> norm_num [coreBoxD,coreBoxL] <;> (try constructor) <;> linarith
    · refine ⟨2,coreBoxArg_exists x 2 ?_⟩
      intro j
      rcases hF j with rfl|rfl|rfl <;> norm_num [coreBoxD,coreBoxL] <;> (try constructor) <;> linarith

#print axioms QuantumFormalizations.HammingBound.coreHalfGap_box_cover
end QuantumFormalizations.HammingBound

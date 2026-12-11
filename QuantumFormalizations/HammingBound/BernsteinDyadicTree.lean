module

public import QuantumFormalizations.HammingBound.BernsteinAffineInteger
public import QuantumFormalizations.HammingBound.DyadicBox
public import Mathlib.Tactic

@[expose] public section

namespace QuantumFormalizations.HammingBound

inductive BernsteinSplitTree (m : ℕ) where
  | leaf
  | split (axis : Fin m) (left right : BernsteinSplitTree m)

def splitDen {m : ℕ} (D : Fin m → ℕ) (j : Fin m) : Fin m → ℕ :=
  Function.update D j (2*D j)

def splitLow {m : ℕ} (L : Fin m → ℕ) (j : Fin m) (right : Bool) : Fin m → ℕ :=
  Function.update L j (2*L j+(if right then 1 else 0))

def BernsteinSplitTree.leafBoxes {m : ℕ} : BernsteinSplitTree m → (Fin m → ℕ) →
    (Fin m → ℕ) → List ((Fin m → ℕ) × (Fin m → ℕ))
  | .leaf,D,L => [(D,L)]
  | .split j a b,D,L =>
      a.leafBoxes (splitDen D j) (splitLow L j false) ++
      b.leafBoxes (splitDen D j) (splitLow L j true)

theorem splitDen_pos {m : ℕ} (D : Fin m → ℕ) (j : Fin m) (h : ∀ i, 0<D i) :
    ∀ i, 0<splitDen D j i := by
  intro i
  by_cases hi : i=j
  · subst i
    simp [splitDen,h]
  · simp [splitDen,hi,h]

theorem splitBox_affine {m : ℕ} (D L : Fin m → ℕ) (j : Fin m) (right : Bool)
    (h : ∀ i, 0<D i) (x : Fin m → ℝ) :
    affineBoxArg m D L (fun _ => 1) (midBox j right x) =
      affineBoxArg m (splitDen D j) (splitLow L j right) (fun _ => 1) x := by
  funext i
  by_cases hi : i=j
  · subst i
    have hD : (D j:ℝ)≠0 := by exact_mod_cast (h j).ne'
    cases right <;>
      simp [affineBoxArg,splitDen,splitLow,midBox,Nat.cast_add,Nat.cast_mul] <;>
      field_simp [hD] <;> ring
  · simp [affineBoxArg,midBox,splitDen,splitLow,hi]

/-- Every complete binary splitting tree covers its parent. Its leaf
coordinates are computed by the same recursion used in the checker. -/
theorem BernsteinSplitTree.sound {m : ℕ} (T : BernsteinSplitTree m) (D L : Fin m → ℕ)
    (f : (Fin m → ℝ) → ℝ) (hD : ∀ j, 0<D j)
    (hc : ∀ b ∈ T.leafBoxes D L, ∀ x, InUnitCube x →
      0≤f (affineBoxArg m b.1 b.2 (fun _ => 1) x)) :
    ∀ x, InUnitCube x → 0≤f (affineBoxArg m D L (fun _ => 1) x) := by
  induction T generalizing D L with
  | leaf =>
    intro x hx
    exact hc (D,L) (by simp [BernsteinSplitTree.leafBoxes]) x hx
  | split j a b iha ihb =>
    apply unitCube_split_nonneg j (fun x => f (affineBoxArg m D L (fun _ => 1) x))
    · intro x hx
      simp only [splitBox_affine D L j false hD]
      apply iha _ _ (splitDen_pos D j hD) _ x hx
      intro l hl
      exact hc l (List.mem_append_left _ hl)
    · intro x hx
      simp only [splitBox_affine D L j true hD]
      apply ihb _ _ (splitDen_pos D j hD) _ x hx
      intro l hl
      exact hc l (List.mem_append_right _ hl)

theorem BernsteinSplitTree.leafDen_pos {m : ℕ} (T : BernsteinSplitTree m) (D L : Fin m → ℕ)
    (hD : ∀ j, 0<D j) (b : (Fin m → ℕ)×(Fin m → ℕ)) (hb : b∈T.leafBoxes D L) :
    ∀ j, 0<b.1 j := by
  induction T generalizing D L with
  | leaf =>
    have e : b=(D,L) := by simpa [BernsteinSplitTree.leafBoxes] using hb
    simpa [e] using hD
  | split j a c iha ihc =>
    rcases List.mem_append.mp hb with ha|hc
    · exact iha _ _ (splitDen_pos D j hD) ha
    · exact ihc _ _ (splitDen_pos D j hD) hc

#print axioms QuantumFormalizations.HammingBound.BernsteinSplitTree.sound
end QuantumFormalizations.HammingBound

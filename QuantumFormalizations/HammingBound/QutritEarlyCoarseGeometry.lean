module

public import QuantumFormalizations.HammingBound.QutritSparseEarlyInteriorData

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
structure EarlyCertificateBox where
  D : Fin 4 → ℕ
  L : Fin 4 → ℕ
  W : Fin 4 → ℕ

def EarlyCertificateBox.Contains (c : EarlyCertificateBox) (D L : Fin 4 → ℕ) : Prop :=
  ∀ j, 0 < c.D j ∧ 0 < c.W j ∧
    c.L j * D j ≤ L j * c.D j ∧
    (L j + 1) * c.D j ≤ (c.L j + c.W j) * D j

theorem EarlyCertificateBox.arg_of_contains (c : EarlyCertificateBox) (D L : Fin 4 → ℕ)
    (hD : ∀ j, 0 < D j) (h : c.Contains D L)
    (y : Fin 4 → ℝ) (hy : InUnitCube y) :
    ∃ z, InUnitCube z ∧ affineBoxArg 4 c.D c.L c.W z =
        affineBoxArg 4 D L (fun _ => 1) y := by
  let z (j : Fin 4) : ℝ :=
    ((c.D j : ℝ) * affineBoxArg 4 D L (fun _ => 1) y j - (c.L j : ℝ)) / (c.W j : ℝ)
  refine ⟨z, ?_, ?_⟩
  · intro j
    obtain ⟨hcD,hcW,hl,hu⟩ := h j
    have hd : (0 : ℝ) < D j := by exact_mod_cast hD j
    have hd' : (0 : ℝ) < c.D j := by exact_mod_cast hcD
    have hw : (0 : ℝ) < c.W j := by exact_mod_cast hcW
    have hl' : (c.L j : ℝ) * D j ≤ (L j : ℝ) * c.D j := by exact_mod_cast hl
    have hu' : ((L j : ℝ) + 1) * c.D j ≤ ((c.L j : ℝ) + c.W j) * D j := by exact_mod_cast hu
    have hb : (c.L j : ℝ) ≤ (c.D j : ℝ) * affineBoxArg 4 D L (fun _ => 1) y j := by
      simp only [affineBoxArg,Nat.cast_one,one_mul]
      rw [← mul_div_assoc, le_div_iff₀ hd]
      calc
        (c.L j : ℝ) * D j ≤ (L j : ℝ) * c.D j := hl'
        _ = (c.D j : ℝ) * L j := mul_comm _ _
        _ ≤ (c.D j : ℝ) * ((L j : ℝ) + y j) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hy j).1) hd'.le
    have ht : (c.D j : ℝ) * affineBoxArg 4 D L (fun _ => 1) y j ≤ (c.L j : ℝ) + c.W j := by
      simp only [affineBoxArg,Nat.cast_one,one_mul]
      rw [← mul_div_assoc, div_le_iff₀ hd]
      calc
        (c.D j : ℝ) * ((L j : ℝ) + y j) ≤ (c.D j : ℝ) * ((L j : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add (le_refl (L j : ℝ)) (hy j).2) hd'.le
        _ = ((L j : ℝ) + 1) * c.D j := mul_comm _ _
        _ ≤ ((c.L j : ℝ) + c.W j) * D j := hu'
    change 0 ≤ z j ∧ z j ≤ 1
    constructor
    · exact div_nonneg (sub_nonneg.mpr hb) hw.le
    · change (_ - _) / _ ≤ _
      rw [div_le_iff₀ hw, one_mul]
      linarith
  · funext j
    have hd : (c.D j : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (h j).1)
    have hw : (c.W j : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (h j).2.1)
    simp only [affineBoxArg,z]
    field_simp [hd,hw] <;> ring

def multEarlyInteriorControlOK : Prop :=
  ∀ b ∈ multEarlyInteriorTree.leafBoxes (fun _ => 1) (fun _ => 0),
    ∃ c : EarlyCertificateBox, c.Contains b.1 b.2 ∧
      fastCheckAffine4 c.D c.L c.W multEarlyInteriorDegree multEarlyInteriorCoeff = true

theorem multEarlyInterior_coeff_nonneg_of_check
    (hcheck : multEarlyInteriorControlOK) (x : Fin 4 → ℝ) (hx : InUnitCube x) :
    0≤∑ k ∈ boxIndices 4 multEarlyInteriorDegree, (multEarlyInteriorCoeff k:ℝ)*∏ j, (x j)^(k j) := by
  let f (z : Fin 4 → ℝ) := ∑ k ∈ boxIndices 4 multEarlyInteriorDegree, (multEarlyInteriorCoeff k:ℝ)*∏ j, (z j)^(k j)
  have hc (b : (Fin 4 → ℕ)×(Fin 4 → ℕ))
      (hb : b∈multEarlyInteriorTree.leafBoxes (fun _ => 1) (fun _ => 0))
      (y : Fin 4 → ℝ) (hy : InUnitCube y) :
      0≤f (affineBoxArg 4 b.1 b.2 (fun _ => 1) y) := by
    obtain ⟨c,hbc,hc⟩ := hcheck b hb
    obtain ⟨z,hz,hz'⟩ := c.arg_of_contains b.1 b.2
      (multEarlyInteriorTree.leafDen_pos _ _ (fun _ => Nat.zero_lt_succ 0) b hb) hbc y hy
    rw [← hz']
    rw [fastCheckAffine4_eq] at hc
    exact bernstein_affine_int_nonneg 4 c.D c.L c.W multEarlyInteriorDegree multEarlyInteriorCoeff
      (fun j => (hbc j).1) hc z (fun j => (hz j).1) (fun j => (hz j).2)
  have h := multEarlyInteriorTree.sound (fun _ => 1) (fun _ => 0) f (fun _ => Nat.zero_lt_succ 0) hc x hx
  have he : affineBoxArg 4 (fun _ => 1) (fun _ => 0) (fun _ => 1) x=x := by
    funext j
    simp [affineBoxArg]
  rw [he] at h
  exact h


end QuantumFormalizations.HammingBound

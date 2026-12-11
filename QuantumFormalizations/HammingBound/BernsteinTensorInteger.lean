module

public import QuantumFormalizations.HammingBound.BernsteinTensorRational
public import Mathlib.Tactic

@[expose] public section

/-! Integer Bernstein tests. Clearing each coordinate's common factorial
replaces all rational divisions in the checker by integer arithmetic. -/
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

def bernsteinIntWeight (d i k : ℕ) : ℤ :=
  (fastChoose i k:ℤ)*(k.factorial:ℤ)*((d-k).factorial:ℤ)

theorem bernsteinIntWeight_cast (d i k : ℕ) (hk : k≤d) :
    (bernsteinIntWeight d i k:ℝ) =
      (d.factorial:ℝ)*((i.choose k:ℝ)/(d.choose k:ℝ)) := by
  have h : (d.choose k:ℝ)*(k.factorial:ℝ)*((d-k).factorial:ℝ)=(d.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hpos : 0 < (d.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  unfold bernsteinIntWeight
  simp only [fastChoose_eq,Int.cast_mul,Int.cast_natCast]
  rw [←h]
  field_simp [hpos.ne']

def tensorIntControl (m : ℕ) (d : Fin m → ℕ) (a : (Fin m → ℕ) → ℤ)
    (i : Fin m → ℕ) : ℤ :=
  ∑ k ∈ ratBoxIndices m d, a k*(∏ j, bernsteinIntWeight (d j) (i j) (k j))

def checkTensorIntControls (m : ℕ) (d : Fin m → ℕ) (a : (Fin m → ℕ) → ℤ) : Bool :=
  decide ((Finset.filter (fun i => tensorIntControl m d a i < 0) (ratBoxIndices m d)).card = 0)

theorem tensorIntControl_cast (m : ℕ) (d : Fin m → ℕ) (a : (Fin m → ℕ) → ℤ)
    (i : Fin m → ℕ) :
    (tensorIntControl m d a i:ℝ) = (∏ j, ((d j).factorial:ℝ))*
      (∑ k ∈ boxIndices m d, (a k:ℝ)*tensorBernsteinWeight m d i k) := by
  unfold tensorIntControl
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_prod,ratBoxIndices_eq,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkd (j : Fin m) : k j≤d j :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hk) j))
  simp only [bernsteinIntWeight_cast _ _ _ (hkd _),Finset.prod_mul_distrib,tensorBernsteinWeight]
  ring

theorem tensor_bernstein_int_nonneg (m : ℕ) (d : Fin m → ℕ)
    (a : (Fin m → ℕ) → ℤ) (hc : checkTensorIntControls m d a = true)
    (x : Fin m → ℝ) (hx : ∀ j, 0≤x j) (h'x : ∀ j, x j≤1) :
    0≤∑ k ∈ boxIndices m d, (a k:ℝ)*(∏ j, (x j)^(k j)) := by
  apply tensorBernstein_polynomial_nonneg m d _ x hx h'x
  intro i hi
  have h : 0≤tensorIntControl m d a i := by
    by_contra hn
    simp only [not_le] at hn
    unfold checkTensorIntControls at hc
    rw [decide_eq_true_eq,Finset.card_eq_zero] at hc
    have hm : i∈Finset.filter (fun k => tensorIntControl m d a k < 0) (ratBoxIndices m d) :=
      Finset.mem_filter.mpr ⟨(ratBoxIndices_eq m d).symm ▸ hi,hn⟩
    rw [hc] at hm
    simp at hm
  have hh : 0≤(tensorIntControl m d a i:ℝ) := by exact_mod_cast h
  rw [tensorIntControl_cast] at hh
  have hpos : 0<∏ j, ((d j).factorial:ℝ) :=
    Finset.prod_pos (fun j _ => by exact_mod_cast Nat.factorial_pos (d j))
  exact nonneg_of_mul_nonneg_right hh hpos

#print axioms QuantumFormalizations.HammingBound.tensor_bernstein_int_nonneg
end QuantumFormalizations.HammingBound

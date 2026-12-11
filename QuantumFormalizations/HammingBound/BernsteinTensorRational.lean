module

public import QuantumFormalizations.HammingBound.BernsteinRational

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

def ratBoxIndices (m : ℕ) (d : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  Fintype.piFinset (fun j => Finset.range (d j+1))

theorem ratBoxIndices_eq (m : ℕ) (d : Fin m → ℕ) :
    ratBoxIndices m d = boxIndices m d := rfl

def tensorRatWeight (m : ℕ) (d i k : Fin m → ℕ) : ℚ :=
  ∏ j, bernsteinRatWeight (d j) (i j) (k j)

def tensorRatControl (m : ℕ) (d : Fin m → ℕ) (a : (Fin m → ℕ) → ℚ)
    (i : Fin m → ℕ) : ℚ :=
  ∑ k ∈ ratBoxIndices m d, a k*tensorRatWeight m d i k

def checkTensorControls (m : ℕ) (d : Fin m → ℕ) (a : (Fin m → ℕ) → ℚ) : Bool :=
  decide ((Finset.filter (fun i => tensorRatControl m d a i < 0) (ratBoxIndices m d)).card = 0)

theorem tensorRatControl_cast (m : ℕ) (d : Fin m → ℕ) (a : (Fin m → ℕ) → ℚ)
    (i : Fin m → ℕ) :
    (tensorRatControl m d a i:ℝ) =
      ∑ k ∈ boxIndices m d, (a k:ℝ)*tensorBernsteinWeight m d i k := by
  unfold tensorRatControl tensorRatWeight tensorBernsteinWeight
  simp only [Rat.cast_sum,Rat.cast_mul,Rat.cast_prod,ratBoxIndices_eq,bernsteinRatWeight_cast]

/-- Soundness of the exact rational computation in any tensor dimension. -/
theorem tensor_bernstein_rat_nonneg (m : ℕ) (d : Fin m → ℕ)
    (a : (Fin m → ℕ) → ℚ) (hc : checkTensorControls m d a = true)
    (x : Fin m → ℝ) (hx : ∀ j, 0≤x j) (h'x : ∀ j, x j≤1) :
    0≤∑ k ∈ boxIndices m d, (a k:ℝ)*(∏ j, (x j)^(k j)) := by
  apply tensorBernstein_polynomial_nonneg m d _ x hx h'x
  intro i hi
  rw [←tensorRatControl_cast]
  have h : 0≤tensorRatControl m d a i := by
    by_contra hn
    simp only [not_le] at hn
    unfold checkTensorControls at hc
    rw [decide_eq_true_eq,Finset.card_eq_zero] at hc
    have hm : i∈Finset.filter (fun k => tensorRatControl m d a k < 0) (ratBoxIndices m d) :=
      Finset.mem_filter.mpr ⟨(ratBoxIndices_eq m d).symm ▸ hi,hn⟩
    rw [hc] at hm
    simpa using hm
  exact_mod_cast h

#print axioms QuantumFormalizations.HammingBound.tensor_bernstein_rat_nonneg
end QuantumFormalizations.HammingBound

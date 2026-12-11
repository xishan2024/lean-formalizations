module

public import QuantumFormalizations.HammingBound.KrawtchoukPolynomial
public import QuantumFormalizations.HammingBound.QuantumLP
public import Mathlib.Tactic

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Polynomial
open scoped Polynomial BigOperators

noncomputable def krawRealPoly (k n s : ℕ) : ℝ[X] :=
  (1-X)^s*(1+C ((k:ℝ)+1)*X)^(n-s)

theorem krawRealPoly_coeff (k n s i : ℕ) :
    (krawRealPoly k n s).coeff i=(krawtchoukAt k n s (i:ℤ):ℝ) := by
  have h : krawRealPoly k n s =
      ((((1-X)^s)*((1+C (((k:ℤ)+1))*X)^(n-s)) : ℤ[X]).map (Int.castRingHom ℝ)) := by
    simp [krawRealPoly,map_mul,map_pow,Polynomial.map_sub,map_add]
  rw [h,Polynomial.coeff_map,krawtchouk_generating_coeff]
  rfl

noncomputable def enumPoly (n : ℕ) (A : ℕ→ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n+1), C (A j)*X^j

noncomputable def enumForwardPoly (k n : ℕ) (B : ℕ→ℝ) : ℝ[X] :=
  ∑ s ∈ Finset.range (n+1), C (B s)*krawRealPoly k n s

theorem enumPoly_coeff (n i : ℕ) (A : ℕ→ℝ) (hi : i≤n) :
    (enumPoly n A).coeff i=A i := by
  unfold enumPoly
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb,Ne.symm hb]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

theorem enumForwardPoly_coeff (k n i : ℕ) (B : ℕ→ℝ) :
    (enumForwardPoly k n B).coeff i =
      ∑ s ∈ Finset.range (n+1), (krawtchoukAt k n s (i:ℤ):ℝ)*B s := by
  unfold enumForwardPoly
  rw [Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_C_mul,krawRealPoly_coeff]
  apply Finset.sum_congr rfl
  intro s _
  ring

/-- Once the polynomial identity is established, coefficient extraction
is in the LP's exact orientation. -/
theorem enumerator_coeff_macwilliams (k n i : ℕ) (A B : ℕ→ℝ) (dim K : ℝ)
    (hi : i≤n) (h : C (K*dim)*enumPoly n A=enumForwardPoly k n B) :
    K*dim*A i=∑ s ∈ Finset.range (n+1), (krawtchoukAt k n s (i:ℤ):ℝ)*B s := by
  have he := congrArg (fun P : ℝ[X] => P.coeff i) h
  simpa only [Polynomial.coeff_C_mul,enumPoly_coeff n i A hi,enumForwardPoly_coeff] using he

#print axioms QuantumFormalizations.HammingBound.enumerator_coeff_macwilliams
end QuantumFormalizations.HammingBound

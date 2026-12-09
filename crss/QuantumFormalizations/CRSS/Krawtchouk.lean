import QuantumFormalizations.CRSS.OriginalCertificate
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace QuantumFormalizations.CRSS

open Polynomial

private def coeffList (a : List Int) (i : Nat) : Int := (a[i]?).getD 0

private theorem coeffList_zero_factor (a : List Int) (c : Int) :
    coeffList (linearFactor c a) 0 = coeffList a 0 := by
  cases a <;> simp [coeffList, linearFactor]

private theorem coeffList_factor_succ (a : List Int) (c : Int) (i : Nat) :
    coeffList (linearFactor c a) (i+1) = coeffList a (i+1) + c * coeffList a i := by
  unfold coeffList linearFactor
  rw [List.getElem?_zipWith, List.getElem?_cons_succ, List.getElem?_map]
  by_cases hi : i < a.length
  · cases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hi) with
    | inl hlt =>
      rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hi,
        List.getElem?_eq_getElem hlt]
      rfl
    | inr heq =>
      rw [List.getElem?_append_right (le_of_eq heq.symm), Nat.sub_eq_zero_of_le (le_of_eq heq),
        List.getElem?_eq_getElem hi, List.getElem?_eq_none (le_of_eq heq.symm)]
      simp
  · have hi' : a.length ≤ i := Nat.le_of_not_gt hi
    have hs : a.length ≤ i+1 := by omega
    have hz : 0 < i+1-a.length := by omega
    rw [List.getElem?_append_right hs, List.getElem?_eq_none (l:=a) hs, List.getElem?_eq_none (l:=a) hi']
    have hnone : ([0] : List Int)[i+1-a.length]? = none := by
      apply List.getElem?_eq_none
      change 1 ≤ i+1-a.length; omega
    simp [hnone]

/-- The factor-fold for a coefficient list agrees with multiplication by the
corresponding product of linear factors, in every coefficient. -/
private theorem coeff_factor_fold (cs : List Int) (a : List Int) (p : Polynomial Int)
    (ha : ∀ i, coeffList a i = p.coeff i) (i : Nat) :
    coeffList (cs.foldl (fun a c => linearFactor c a) a) i =
      (p * (cs.map (fun c => 1 + C c * X)).prod).coeff i := by
  induction cs generalizing a p with
  | nil => simpa using ha i
  | cons c cs ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons, ← mul_assoc]
    apply ih (a := linearFactor c a) (p := p * (1+C c*X))
    intro j
    have hdistrib : p * (1+C c*X) = p + ((p*C c)*X) := by ring
    rw [hdistrib, coeff_add]
    cases j with
    | zero => simp [coeffList_zero_factor, ha]
    | succ j => simp [coeffList_factor_succ, ha, coeff_mul_X, coeff_mul_C, mul_comm]

/-- The executable matrix computes the generating-function coefficient. -/
theorem kraw_generating (n i j : Nat) :
    kraw n i j =
      (((1+3*X : Polynomial Int)^(n-j)) * ((1-X)^j)).coeff i := by
  unfold kraw krawColumn
  change coeffList ((List.replicate (n-j) (3 : Int) ++ List.replicate j (-1 : Int)).foldl
    (fun a c => linearFactor c a) [1]) i = _
  have hz (l : Nat) : coeffList [1] l = (1 : Polynomial Int).coeff l := by
    cases l <;> simp [coeffList, coeff_one]
  rw [coeff_factor_fold _ [1] 1 hz i]
  rw [List.map_append, List.map_replicate, List.map_replicate, List.prod_append,
    List.prod_replicate, List.prod_replicate, one_mul]
  simp [sub_eq_add_neg]

/-- Zeroth Krawtchouk row uniformly in the block length. -/
theorem kraw_zero_row (n j : Nat) : kraw n 0 j = 1 := by
  unfold kraw krawColumn
  let cs := List.replicate (n-j) (3 : Int) ++ List.replicate j (-1 : Int)
  change coeffList (cs.foldl (fun a c => linearFactor c a) [1]) 0 = 1
  have h (xs : List Int) (a : List Int) :
      coeffList (xs.foldl (fun a c => linearFactor c a) a) 0 = coeffList a 0 := by
    induction xs generalizing a with
    | nil => rfl
    | cons c xs ih => rw [List.foldl_cons, ih, coeffList_zero_factor]
  rw [h]
  rfl

/-- The first three elementary symmetric sums in a factor list. -/
private theorem low_moments (cs : List Int) :
    let a := cs.foldl (fun a c => linearFactor c a) [1]
    let L := cs.sum
    let M := (cs.map fun c => c^2).sum
    let N := (cs.map fun c => c^3).sum
    coeffList a 0 = 1 ∧ coeffList a 1 = L ∧
      2 * coeffList a 2 = L^2-M ∧
      6 * coeffList a 3 = L^3-3*L*M+2*N := by
  induction cs using List.reverseRecOn with
  | nil => decide
  | append_singleton cs c ih =>
    dsimp only at ih ⊢
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.sum_append,
      List.sum_cons, List.sum_nil, add_zero, List.map_append, List.map_cons, List.map_nil]
    have ⟨h0,h1,h2,h3⟩ := ih
    simp only [coeffList_zero_factor, coeffList_factor_succ, h0, h1, h2, mul_one,
      true_and]
    constructor
    · rw [mul_add, h2]
      ring
    · rw [mul_add, h3]
      generalize h : coeffList (cs.foldl (fun a c => linearFactor c a) [1]) 2 = z at h2 ⊢
      calc
        cs.sum^3-3*cs.sum*(cs.map (fun c => c^2)).sum+
            2*(cs.map (fun c => c^3)).sum+6*(c*z)
          = cs.sum^3-3*cs.sum*(cs.map (fun c => c^2)).sum+
            2*(cs.map (fun c => c^3)).sum+3*c*(2*z) := by ring
        _ = _ := by rw [h2]; ring

private theorem sum_replicate_int (n : Nat) (c : Int) :
    (List.replicate n c).sum = (n:Int)*c := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ih, Int.ofNat_succ, add_mul, add_comm]

private theorem low_moments_kraw (n j : Nat) (hj : j ≤ n) :
    let nI : Int := n
    let jI : Int := j
    let X := 3*nI-4*jI
    kraw n 1 j = X ∧ 2*kraw n 2 j = X^2-2*X-3*nI ∧
      6*kraw n 3 j = X^3-6*X^2+(14-9*nI)*X+12*nI := by
  simp only []
  have h := low_moments (List.replicate (n-j) (3 : Int) ++ List.replicate j (-1 : Int))
  dsimp only at h
  simp only [List.sum_append, sum_replicate_int, List.map_append, List.map_replicate] at h
  push_cast [Nat.cast_sub hj] at h
  have ⟨_,h1,h2,h3⟩ := h
  change kraw n 1 j = 3*(n:Int)-4*(j:Int) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · change coeffList (List.foldl (fun a c => linearFactor c a) [1]
      (List.replicate (n-j) 3 ++ List.replicate j (-1))) 1 = _
    rw [h1]
    ring
  · change 2*coeffList (List.foldl (fun a c => linearFactor c a) [1]
      (List.replicate (n-j) 3 ++ List.replicate j (-1))) 2 = _
    rw [h2]
    ring
  · change 6*coeffList (List.foldl (fun a c => linearFactor c a) [1]
      (List.replicate (n-j) 3 ++ List.replicate j (-1))) 3 = _
    rw [h3]
    ring

theorem kraw_first_row (n j : Nat) (hj : j ≤ n) :
    kraw n 1 j = 3*(n:Int)-4*(j:Int) :=
  (low_moments_kraw n j hj).1

theorem kraw_second_row (n j : Nat) (hj : j ≤ n) :
    2*kraw n 2 j = (3*(n:Int)-4*(j:Int))^2-2*(3*(n:Int)-4*(j:Int))-3*(n:Int) :=
  (low_moments_kraw n j hj).2.1

theorem kraw_third_row (n j : Nat) (hj : j ≤ n) :
    6*kraw n 3 j = (3*(n:Int)-4*(j:Int))^3-6*(3*(n:Int)-4*(j:Int))^2+
      (14-9*(n:Int))*(3*(n:Int)-4*(j:Int))+12*(n:Int) :=
  (low_moments_kraw n j hj).2.2

end QuantumFormalizations.CRSS

module

public import QuantumFormalizations.HammingBound.RainsAntiPolynomial
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators
open Polynomial

noncomputable def rainsForm {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) (x y : R) : R :=
  ∑ j ∈ Finset.range (n+1), a j * x^(n-j) * y^j

theorem rainsForm_hom {R : Type*} [CommRing R] (n : ℕ) (a : ℕ → R) (x y s : R) :
    rainsForm n a (s*x) (s*y) = s^n * rainsForm n a x y := by
  unfold rainsForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hs : s^(n-j)*s^j = s^n := by rw [←pow_add,Nat.sub_add_cancel hjn]
  rw [mul_pow,mul_pow]
  calc
    _ = (s^(n-j)*s^j)*(a j*x^(n-j)*y^j) := by ring
    _ = _ := by rw [hs]

noncomputable def rainsDiagonal (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  rainsForm n (fun j => C (a j)) ((3 + X) * C (1/4)) ((1 - X) * C (1/4))

theorem rainsDiagonal_eval (n : ℕ) (a : ℕ → ℝ) (v : ℝ) :
    (rainsDiagonal n a).eval v = rainsForm n a ((3+v)/4) ((1-v)/4) := by
  unfold rainsDiagonal rainsForm
  simp only [eval_finset_sum,eval_mul,eval_pow,eval_C,eval_add,eval_X,eval_sub,
    eval_one,eval_ofNat]
  simp [div_eq_mul_inv]

theorem rainsDiagonal_odd (n : ℕ) (a : ℕ → ℝ)
    (ha : ∀ x y : ℝ, rainsForm n a ((x+3*y)/2) ((x-y)/2) = -rainsForm n a x y) :
    (rainsDiagonal n a).comp (-X) = -rainsDiagonal n a := by
  apply Polynomial.funext
  intro v
  rw [eval_comp,eval_neg,eval_X,eval_neg,rainsDiagonal_eval,rainsDiagonal_eval]
  have h1 : (((3+v)/4)+3*((1-v)/4))/2 = (3+-v)/4 := by ring
  have h2 : (((3+v)/4)-((1-v)/4))/2 = (1- -v)/4 := by ring
  simpa only [h1,h2] using ha ((3+v)/4) ((1-v)/4)

theorem rainsDiagonal_restore (n : ℕ) (a : ℕ → ℝ) (x y : ℝ) (h : x+y≠0) :
    (x+y)^n * (rainsDiagonal n a).eval ((x-3*y)/(x+y)) = rainsForm n a x y := by
  rw [rainsDiagonal_eval, ←rainsForm_hom]
  have h1 : (x+y)*((3+(x-3*y)/(x+y))/4) = x := by field_simp; ring
  have h2 : (x+y)*((1-(x-3*y)/(x+y))/4) = y := by field_simp; ring
  rw [h1,h2]

theorem rainsDiagonal_degree (n : ℕ) (a : ℕ → ℝ) :
    (rainsDiagonal n a).natDegree ≤ n := by
  unfold rainsDiagonal rainsForm
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hlt : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hA : ((3+X:ℝ[X])*C (1/4)).natDegree ≤ 1 := by
    have hbase : (3+X:ℝ[X]).natDegree ≤ 1 := by
      simpa using natDegree_add_le (3:ℝ[X]) X
    have hcc : (C (1/4:ℝ)).natDegree ≤ 0 := by simp
    simpa using natDegree_mul_le_of_le hbase hcc
  have hB : ((1-X:ℝ[X])*C (1/4)).natDegree ≤ 1 := by
    have hbase : (1-X:ℝ[X]).natDegree ≤ 1 := by
      simpa [sub_eq_add_neg] using natDegree_add_le (1:ℝ[X]) (-X)
    have hcc : (C (1/4:ℝ)).natDegree ≤ 0 := by simp
    simpa using natDegree_mul_le_of_le hbase hcc
  have ha := natDegree_pow_le_of_le (n-j) hA
  have hb := natDegree_pow_le_of_le j hB
  simp only [Nat.mul_one] at ha hb
  have hcc : (C (a j)).natDegree ≤ 0 := by simp
  have hc := natDegree_mul_le_of_le hcc ha
  simp only [zero_add] at hc
  exact (natDegree_mul_le_of_le hc hb).trans (Nat.sub_add_cancel hlt).le

theorem rainsForm_change_basis (n : ℕ) (a : ℕ → ℝ) (x y : ℝ) (h : x+y≠0) :
    rainsForm n a x y =
      rainsForm n (rainsDiagonal n a).coeff (x+y) (x-3*y) := by
  rw [←rainsDiagonal_restore n a x y h,eval_eq_sum_range'
    (Nat.lt_succ_of_le (rainsDiagonal_degree n a))]
  unfold rainsForm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hpow : (x+y)^n = (x+y)^(n-j)*(x+y)^j := by
    rw [←pow_add,Nat.sub_add_cancel hjn]
  rw [hpow,div_pow]
  field_simp

theorem rainsSum_even_pairs {R : Type*} [AddCommMonoid R] (m : ℕ) (f : ℕ → R)
    (h : ∀ j, f (2*j)=0) :
    (∑ j ∈ Finset.range (2*m), f j) = ∑ j ∈ Finset.range m, f (2*j+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=2*m+1+1 by omega,
      Finset.sum_range_succ,Finset.sum_range_succ (n:=2*m), h,add_zero,ih,
      Finset.sum_range_succ]

theorem rainsForm_odd_diag (m : ℕ) (a : ℕ → ℝ)
    (ha : ∀ x y : ℝ, rainsForm (2*m) a ((x+3*y)/2) ((x-y)/2) =
      -rainsForm (2*m) a x y)
    (x y : ℝ) (h : x+y≠0) :
    rainsForm (2*m) a x y =
      ∑ j ∈ Finset.range m, (rainsDiagonal (2*m) a).coeff (2*j+1) *
        (x+y)^(2*m-(2*j+1)) * (x-3*y)^(2*j+1) := by
  rw [rainsForm_change_basis _ _ x y h]
  unfold rainsForm
  rw [Finset.sum_range_succ]
  have H (j : ℕ) : (rainsDiagonal (2*m) a).coeff (2*j) = 0 :=
    rainsAnti_coeff_even _ (rainsDiagonal_odd (2*m) a ha) _ (even_two_mul j)
  rw [H m,zero_mul,zero_mul,add_zero]
  apply rainsSum_even_pairs
  intro i
  rw [H i,zero_mul,zero_mul]

theorem rainsOddMonomial_expand (n l : ℕ) (h : 2*l+1≤n) (u v w : ℝ)
    (hw : v^2=u^2-8*w) :
    u^(n-(2*l+1))*v^(2*l+1) =
      ∑ j ∈ Finset.range (l+1),
        ((l.choose j:ℝ)*(-8:ℝ)^j) * (v*u^(n-1-2*j)*w^j) := by
  have hv : v^(2*l+1) = (v^2)^l*v := by rw [pow_succ,pow_mul]
  rw [hv,hw,show u^2-8*w=(-8)*w+u^2 by ring,add_pow,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hjl := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hu : u^(n-(2*l+1))*(u^2)^(l-j) = u^(n-1-2*j) := by
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  calc
    _ = (u^(n-(2*l+1))*(u^2)^(l-j)) * ((l.choose j:ℝ)*((-8)*w)^j*v) := by ring
    _ = _ := by rw [hu,mul_pow]; ring

noncomputable def rainsBasisCoeff (m : ℕ) (a : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ l ∈ Finset.range m, (rainsDiagonal (2*m) a).coeff (2*l+1) *
    ((l.choose j:ℝ)*(-8:ℝ)^j)

theorem rainsForm_anti_basis (m : ℕ) (a : ℕ → ℝ)
    (ha : ∀ x y : ℝ, rainsForm (2*m) a ((x+3*y)/2) ((x-y)/2) =
      -rainsForm (2*m) a x y)
    (x y : ℝ) (h : x+y≠0) :
    rainsForm (2*m) a x y =
      ∑ j ∈ Finset.range m, rainsBasisCoeff m a j *
        ((x-3*y)*(x+y)^(2*m-1-2*j)*(y*(x-y))^j) := by
  rw [rainsForm_odd_diag m a ha x y h]
  let u := x+y
  let v := x-3*y
  let w := y*(x-y)
  let c := fun l => (rainsDiagonal (2*m) a).coeff (2*l+1)
  have hv : v^2=u^2-8*w := by dsimp [u,v,w]; ring
  change (∑ l ∈ Finset.range m,c l*u^(2*m-(2*l+1))*v^(2*l+1)) = _
  calc
    _ = ∑ l ∈ Finset.range m, c l *
        (∑ j ∈ Finset.range m,((l.choose j:ℝ)*(-8:ℝ)^j)*
          (v*u^(2*m-1-2*j)*w^j)) := by
      apply Finset.sum_congr rfl
      intro l hl
      have hlm : l<m := Finset.mem_range.mp hl
      rw [mul_assoc, rainsOddMonomial_expand (2*m) l (by omega) _ _ _ hv]
      congr 1
      apply Finset.sum_subset
      · intro j hj
        exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hj) (by omega))
      · intro j _ hj
        have hlt : l<j := by
          have hh : ¬ j<(l+1) := fun h => hj (Finset.mem_range.mpr h)
          omega
        rw [Nat.choose_eq_zero_of_lt hlt]
        simp
    _ = _ := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [←mul_assoc]
      rw [←Finset.sum_mul,←Finset.sum_mul,←Finset.sum_mul]
      simp [rainsBasisCoeff,c,u,v,w,mul_assoc]

noncomputable def rainsBasisScale (m j : ℕ) : ℝ :=
  2 * (2:ℝ)^(2*m-1-2*j) * (1/2:ℝ)^j

theorem rainsBasisScale_pos (m j : ℕ) : 0 < rainsBasisScale m j := by
  unfold rainsBasisScale
  positivity

theorem rainsShadow_reverse_eval (k : ℕ) (b : ℕ → ℝ) (x : ℝ) :
    rainsForm (2*(k+1)) b x 1 - rainsForm (2*(k+1)) b (-x) 1 =
      x * (rainsReverse k (fun j => 2*b (2*j+1))).eval (x^2) := by
  unfold rainsForm rainsReverse
  simp only [one_pow,mul_one,←Finset.sum_sub_distrib,
    eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X]
  rw [Finset.sum_range_succ,Nat.sub_self,pow_zero,pow_zero,sub_self,add_zero,
    Finset.mul_sum]
  rw [rainsSum_even_pairs (k+1)
    (fun i => b i*x^(2*(k+1)-i)-b i*(-x)^(2*(k+1)-i))]
  · apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have hjn : 2*(k+1)-(2*j+1)=2*(k-j)+1 := by omega
    rw [hjn,pow_succ,pow_succ,pow_mul,pow_mul,neg_sq]
    ring
  · intro j
    have he : Even (2*(k+1)-2*j) := by
      rw [←Nat.mul_sub_left_distrib]
      exact even_two_mul _
    rw [he.neg_pow,sub_self]

theorem rainsShadow_basis_eval (k : ℕ) (a : ℕ → ℝ)
    (ha : ∀ x y : ℝ, rainsForm (2*(k+1)) a ((x+3*y)/2) ((x-y)/2) =
      -rainsForm (2*(k+1)) a x y)
    (x : ℝ) :
    rainsForm (2*(k+1)) a ((x+3)/2) ((1-x)/2) =
      x * ((∑ j ∈ Finset.range (k+1),
        C (rainsBasisScale (k+1) j * rainsBasisCoeff (k+1) a j)*(1-X)^j : ℝ[X])).eval (x^2) := by
  rw [rainsForm_anti_basis _ a ha _ _ (by ring_nf; norm_num)]
  simp [eval_finset_sum,eval_mul,eval_C,eval_pow,eval_X,eval_sub,
    rainsBasisScale,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have huv : (x + 3)/2 + (1-x)/2 = (2:ℝ) := by ring
  have hvv : (x+3)/2-3*((1-x)/2)=2*x := by ring
  have hwv : ((1-x)/2)*((x+3)/2-(1-x)/2)=(1-x^2)*(1/2) := by ring
  rw [huv,hvv,hwv,mul_pow]
  ring_nf
  congr 1
  all_goals try { rw [one_div] }

theorem rainsShadow_forms (k : ℕ) (a b : ℕ → ℝ)
    (ha : ∀ x y : ℝ, rainsForm (2*(k+1)) a ((x+3*y)/2) ((x-y)/2) =
      -rainsForm (2*(k+1)) a x y)
    (hs : ∀ x y : ℝ, rainsForm (2*(k+1)) a ((x+3*y)/2) ((y-x)/2) =
      rainsForm (2*(k+1)) b x y - rainsForm (2*(k+1)) b (-x) y) :
    rainsReverse k (fun j => 2*b (2*j+1)) = ∑ j ∈ Finset.range (k+1),
      C (rainsBasisScale (k+1) j * rainsBasisCoeff (k+1) a j)*(1-X)^j := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (0:ℝ)).mono ?_
  intro z hz
  have hz' : 0<z := hz
  let x := Real.sqrt z
  have hx : 0<x := Real.sqrt_pos.2 hz'
  have hsq : x^2=z := Real.sq_sqrt hz'.le
  have hh := hs x 1
  rw [mul_one,rainsShadow_basis_eval k a ha x,rainsShadow_reverse_eval k b x,hsq] at hh
  exact (mul_left_cancel₀ hx.ne' hh).symm

noncomputable def rainsFormAtOne (n : ℕ) (a : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ Finset.range (n+1), C (a j)*X^j

theorem rainsFormAtOne_coeff (n : ℕ) (a : ℕ → ℝ) (i : ℕ) (hi : i ≤ n) :
    (rainsFormAtOne n a).coeff i = a i := by
  classical
  unfold rainsFormAtOne
  simp only [finset_sum_coeff,coeff_C_mul,coeff_X_pow]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj,hj]
  · intro hx
    exact False.elim (hx (Finset.mem_range.mpr (by omega)))

noncomputable def rainsBasisPoly (n j : ℕ) : ℝ[X] :=
  X^j*((1-3*X)*(1+X)^(n-1-2*j)*(1-X)^j)

theorem rainsOrdinary_forms (m : ℕ) (a : ℕ → ℝ)
    (ha : ∀ x y : ℝ, rainsForm (2*m) a ((x+3*y)/2) ((x-y)/2) =
      -rainsForm (2*m) a x y) :
    rainsFormAtOne (2*m) a =
      ∑ j ∈ Finset.range m, C (rainsBasisCoeff m a j)*rainsBasisPoly (2*m) j := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.Ioi_infinite (0:ℝ)).mono ?_
  intro x hx
  have hx' : 0<x := hx
  have hh := rainsForm_anti_basis m a ha 1 x (by positivity)
  simp only [Set.mem_setOf_eq,rainsFormAtOne,rainsBasisPoly,rainsForm,one_pow,mul_one,
    eval_finset_sum,eval_C,eval_X,eval_pow,eval_mul,eval_add,eval_sub,eval_one,eval_ofNat] at hh ⊢
  rw [hh]
  apply Finset.sum_congr rfl
  intro j _
  have hprod : (x*(1-x))^j = x^j*(1-x)^j := mul_pow _ _ _
  rw [hprod]
  ring

#print axioms rainsOrdinary_forms
#print axioms rainsShadow_forms
#print axioms rainsForm_anti_basis
#print axioms rainsOddMonomial_expand
#print axioms rainsForm_odd_diag
#print axioms rainsForm_change_basis
#print axioms rainsSum_even_pairs
#print axioms rainsDiagonal_odd
#print axioms rainsDiagonal_restore
end QuantumFormalizations.HammingBound

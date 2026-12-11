module

public import QuantumFormalizations.HammingBound.BernsteinTensorInteger

@[expose] public section

/-! Checking Bernstein coefficients on rational subboxes without expanding
the same polynomial independently on every box. -/
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

def affineIntWeight (D L W d i k : ℕ) : ℤ :=
  (D:ℤ)^(d-k) * ∑ l ∈ Finset.range (k+1),
    (fastChoose k l:ℤ)*(L:ℤ)^(k-l)*(W:ℤ)^l*bernsteinIntWeight d i l

theorem bernsteinIntWeight_blend (d k : ℕ) (hk : k≤d) (x : ℝ) :
    (∑ i ∈ Finset.range (d+1), (bernsteinIntWeight d i k:ℝ)*bernsteinBasis d i x) =
      (d.factorial:ℝ)*x^k := by
  simp_rw [bernsteinIntWeight_cast d _ k hk,mul_assoc]
  rw [←Finset.mul_sum,bernstein_monomial d k hk x]

theorem affineIntWeight_blend (D L W d k : ℕ) (hD : 0<D) (hk : k≤d) (x : ℝ) :
    (∑ i ∈ Finset.range (d+1), (affineIntWeight D L W d i k:ℝ)*bernsteinBasis d i x) =
      ((d.factorial:ℝ)*(D:ℝ)^d)*(((L:ℝ)+(W:ℝ)*x)/(D:ℝ))^k := by
  have hinner :
      (∑ i ∈ Finset.range (d+1), (affineIntWeight D L W d i k:ℝ)*bernsteinBasis d i x) =
        (D:ℝ)^(d-k)*(∑ l ∈ Finset.range (k+1), ((k.choose l:ℝ)*(L:ℝ)^(k-l)*(W:ℝ)^l)*
          (∑ i ∈ Finset.range (d+1), (bernsteinIntWeight d i l:ℝ)*bernsteinBasis d i x)) := by
    unfold affineIntWeight
    simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,Int.cast_pow,fastChoose_eq]
    simp only [Finset.mul_sum]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hinner]
  have hsum :
      (∑ l ∈ Finset.range (k+1), ((k.choose l:ℝ)*(L:ℝ)^(k-l)*(W:ℝ)^l)*
        (∑ i ∈ Finset.range (d+1), (bernsteinIntWeight d i l:ℝ)*bernsteinBasis d i x)) =
        (d.factorial:ℝ)*((L:ℝ)+(W:ℝ)*x)^k := by
    rw [add_comm (L:ℝ) ((W:ℝ)*x),add_pow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [bernsteinIntWeight_blend d l (by have hh := Finset.mem_range.mp hl; omega),mul_pow]
    ring
  rw [hsum,div_pow]
  have hD' : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
  field_simp [hD']
  calc
    _ = (((L:ℝ)+(W:ℝ)*x)^k)*((D:ℝ)^(d-k)*(D:ℝ)^k) := by ring
    _ = _ := by rw [←pow_add,Nat.sub_add_cancel hk]

def tensorAffineIntWeight (m : ℕ) (D L W d i k : Fin m → ℕ) : ℤ :=
  ∏ j, affineIntWeight (D j) (L j) (W j) (d j) (i j) (k j)

noncomputable def affineBoxArg (m : ℕ) (D L W : Fin m → ℕ) (x : Fin m → ℝ) : Fin m → ℝ :=
  fun j => ((L j:ℝ)+(W j:ℝ)*x j)/(D j:ℝ)

noncomputable def affineBoxScale (m : ℕ) (D d : Fin m → ℕ) : ℝ :=
  ∏ j, ((d j).factorial:ℝ)*(D j:ℝ)^(d j)

theorem affineBoxScale_pos (m : ℕ) (D d : Fin m → ℕ) (hD : ∀ j, 0<D j) :
    0<affineBoxScale m D d := by
  unfold affineBoxScale
  apply Finset.prod_pos
  intro j _
  have h1 : 0<((d j).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (d j)
  have h2 : 0<(D j:ℝ) := by exact_mod_cast hD j
  positivity

theorem tensorAffineIntWeight_blend (m : ℕ) (D L W d k : Fin m → ℕ)
    (hD : ∀ j, 0<D j) (hk : k∈boxIndices m d) (x : Fin m → ℝ) :
    (∑ i ∈ boxIndices m d, (tensorAffineIntWeight m D L W d i k:ℝ)*
       tensorBernsteinBasis m d i x) =
      affineBoxScale m D d * ∏ j, (affineBoxArg m D L W x j)^(k j) := by
  have hkd (j : Fin m) : k j≤d j :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hk) j))
  unfold boxIndices tensorAffineIntWeight tensorBernsteinBasis affineBoxScale affineBoxArg
  simp only [Int.cast_prod,←Finset.prod_mul_distrib]
  rw [←Finset.prod_univ_sum (fun j : Fin m => Finset.range (d j+1))
    (fun j i => (affineIntWeight (D j) (L j) (W j) (d j) i (k j):ℝ)*
      bernsteinBasis (d j) i (x j))]
  exact Finset.prod_congr rfl (fun j _ =>
    affineIntWeight_blend (D j) (L j) (W j) (d j) (k j) (hD j) (hkd j) (x j))

def affineIntControl (m : ℕ) (D L W d : Fin m → ℕ) (a : (Fin m → ℕ) → ℤ)
    (i : Fin m → ℕ) : ℤ :=
  ∑ k ∈ ratBoxIndices m d, a k*tensorAffineIntWeight m D L W d i k

def checkAffineIntControls (m : ℕ) (D L W d : Fin m → ℕ) (a : (Fin m → ℕ) → ℤ) : Bool :=
  decide ((Finset.filter (fun i => affineIntControl m D L W d a i < 0) (ratBoxIndices m d)).card = 0)

/-- A single integer coefficient table suffices for all subboxes. -/
theorem bernstein_affine_int_nonneg (m : ℕ) (D L W d : Fin m → ℕ)
    (a : (Fin m → ℕ) → ℤ) (hD : ∀ j, 0<D j)
    (hc : checkAffineIntControls m D L W d a = true)
    (x : Fin m → ℝ) (hx : ∀ j, 0≤x j) (h'x : ∀ j, x j≤1) :
    0≤∑ k ∈ boxIndices m d, (a k:ℝ)*(∏ j, (affineBoxArg m D L W x j)^(k j)) := by
  have he : affineBoxScale m D d*
      (∑ k ∈ boxIndices m d, (a k:ℝ)*(∏ j, (affineBoxArg m D L W x j)^(k j))) =
       ∑ i ∈ boxIndices m d, (affineIntControl m D L W d a i:ℝ)*tensorBernsteinBasis m d i x := by
    unfold affineIntControl
    simp only [Int.cast_sum,Int.cast_mul,ratBoxIndices_eq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [mul_assoc]
    rw [←Finset.mul_sum]
    rw [tensorAffineIntWeight_blend _ _ _ _ _ _ hD hk x]
    ring
  have hp : ∀ i∈boxIndices m d, 0≤(affineIntControl m D L W d a i:ℝ) := by
    intro i hi
    have h : 0≤affineIntControl m D L W d a i := by
      by_cases hn : affineIntControl m D L W d a i < 0
      · exfalso
        unfold checkAffineIntControls at hc
        rw [decide_eq_true_eq,Finset.card_eq_zero] at hc
        have hm : i∈Finset.filter (fun k => affineIntControl m D L W d a k < 0) (ratBoxIndices m d) :=
          Finset.mem_filter.mpr ⟨(ratBoxIndices_eq m d).symm ▸ hi,hn⟩
        rw [hc] at hm
        simp at hm
      · exact le_of_not_gt hn
    exact_mod_cast h
  apply nonneg_of_mul_nonneg_right _ (affineBoxScale_pos m D d hD)
  rw [he]
  apply Finset.sum_nonneg
  intro i hi
  exact mul_nonneg (hp i hi) (Finset.prod_nonneg (fun j _ =>
    bernsteinBasis_nonneg (d j) (i j) (x j) (hx j) (h'x j)))

#print axioms QuantumFormalizations.HammingBound.bernstein_affine_int_nonneg
#print axioms QuantumFormalizations.HammingBound.affineIntWeight_blend
end QuantumFormalizations.HammingBound

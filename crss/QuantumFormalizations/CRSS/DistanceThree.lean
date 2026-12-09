import QuantumFormalizations.CRSS.Basic
import QuantumFormalizations.CRSS.DistanceThreeData
import QuantumFormalizations.CRSS.DistanceThreeDual
import Mathlib.Tactic.IntervalCases
import QuantumFormalizations.CRSS.Krawtchouk
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace QuantumFormalizations.CRSS

set_option maxHeartbeats 0
set_option maxRecDepth 4096

/-- The table's dual value; minimized q corresponds to maximized K. -/
noncomputable def q3 (n : Nat) : ℝ := (d3num n : ℝ) / (d3den n : ℝ)
noncomputable def a3 (n : Nat) : Coefficients n :=
  fun i => (d3A n i : ℝ) / (16*(d3den n : ℝ))
noncomputable def w3 (n : Nat) : Coefficients n := fun i => d3W n i
noncomputable def h3 (n : Nat) : Coefficients n := fun i => d3H n i

theorem massAt_nonneg (xs : List (Nat × Int)) (i : Nat)
    (hx : ∀ p ∈ xs, 0 ≤ p.2) : 0 ≤ massAt xs i := by
  induction xs with
  | nil => simp [massAt]
  | cons p xs ih =>
    obtain ⟨j,m⟩ := p
    simp only [massAt]
    apply add_nonneg _ (ih (fun p hp => hx p (List.mem_cons_of_mem _ hp)))
    split
    · exact hx (j,m) (List.mem_cons_self ..)
    · exact le_rfl

theorem weighted_mass (n : Nat) (xs : List (Nat × Int)) (f : Nat → Int)
    (hx : ∀ p ∈ xs, p.1 ≤ n) :
    (∑ i : Fin (n+1), (massAt xs i)*f i) = (xs.map fun (i,m) => m*f i).sum := by
  induction xs with
  | nil => simp [massAt]
  | cons p xs ih =>
    obtain ⟨j,m⟩ := p
    let j' : Fin (n+1) := ⟨j, Nat.lt_succ_of_le (hx (j,m) (List.mem_cons_self ..))⟩
    simp only [massAt, add_mul, Finset.sum_add_distrib, List.map_cons, List.sum_cons]
    rw [ih (fun p hp => hx p (List.mem_cons_of_mem _ hp))]
    congr 1
    rw [Finset.sum_eq_single j']
    · simp [j']
    · intro i _ hi
      have hne : j ≠ i.val := fun he => hi (Fin.ext he.symm)
      simp [hne]
    · simp

theorem sparseOrdinary {n : Nat} (j : Fin (n+1)) (hd : 0 < d3den n)
    (hx : ∀ p ∈ d3primal n, p.1 ≤ n) :
    (16 * (d3den n : ℝ)) * transform n (a3 n) j = (d3primalOrdinary n j : ℝ) := by
  have he := weighted_mass n (d3primal n) (kraw n j) hx
  have hr : (∑ i : Fin (n+1), (d3A n i : ℝ)*(kraw n j i : ℝ)) =
      (d3primalOrdinary n j : ℝ) := by
    change (∑ i : Fin (n+1), (massAt (d3primal n) i : ℝ)*(kraw n j i : ℝ)) = _
    exact_mod_cast he
  rw [← hr]
  simp only [transform, Finset.mul_sum, a3]
  apply Finset.sum_congr rfl
  intro i _
  have hdR : (d3den n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  field_simp [hdR]
  <;> ring

theorem sparseShadow {n : Nat} (j : Fin (n+1)) (hd : 0 < d3den n)
    (hx : ∀ p ∈ d3primal n, p.1 ≤ n) :
    (16 * (d3den n : ℝ)) * shadow n (a3 n) j = (d3primalShadow n j : ℝ) := by
  have hI : (∑ i : Fin (n+1), d3A n i * (paritySign i * kraw n j i)) =
      d3primalShadow n j := by
    unfold d3primalShadow d3A
    rw [weighted_mass n (d3primal n) (fun i => paritySign i*kraw n j i) hx]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    rcases p with ⟨i,m⟩
    dsimp
    ring
  have hr : (∑ i : Fin (n+1), (d3A n i : ℝ) *
      ((paritySign i : ℝ) * (kraw n j i : ℝ))) = (d3primalShadow n j : ℝ) := by
    exact_mod_cast hI
  rw [← hr]
  simp only [shadow, transform, alternate, Finset.mul_sum, a3]
  apply Finset.sum_congr rfl
  intro i _
  have hdR : (d3den n : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hd)
  field_simp [hdR]
  <;> ring

private theorem d3PrimalCheck_spec {n : Nat} (h : d3PrimalCheck n = true)
    (j : Fin (n+1)) :
    let D := d3den n*d3primalOrdinary n j - d3num n*d3A n j
    0 ≤ D ∧ (j.val < 3 → D = 0) ∧ 0 ≤ d3primalShadow n j := by
  have hp := of_decide_eq_true
    (List.all_eq_true.mp h j (List.mem_range.mpr j.isLt))
  change _ ∧ _ ∧ _ at hp
  have hb (k : Nat) : (krawColumn n k).toArray[j.val]! = kraw n j k := by
    rw [List.getElem!_toArray]
    exact List.getElem!_eq_getElem?_getD
  simpa only [List.map_map, Function.comp_def, hb, d3primalOrdinary, d3primalShadow]
    using hp

private theorem smallData {n : Nat} (h5 : 5 ≤ n) (h256 : n < 256) :
    d3LocalCheck n = true := by
  have hk : n-5 < 251 := by omega
  have h := List.all_eq_true.mp d3_small_certificates (n-5) (List.mem_range.mpr hk)
  rwa [Nat.sub_add_cancel h5] at h

theorem distance_three_small_feasible {n : Nat} (h5 : 5 ≤ n) (h256 : n < 256) :
    FeasibleQ n 3 (q3 n) (a3 n) := by
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp (smallData h5 h256)
  obtain ⟨h1a,_⟩ := Bool.and_eq_true_iff.mp h1
  obtain ⟨hd,hn,_,h0,_,hxm⟩ := of_decide_eq_true h1a
  have hx (p : Nat × Int) (hp : p ∈ d3primal n) : p.1 ≤ n ∧ 0 ≤ p.2 :=
    of_decide_eq_true (List.all_eq_true.mp hxm p hp)
  have hdR : 0 < (d3den n : ℝ) := by exact_mod_cast hd
  have hD : 0 < 16 * (d3den n : ℝ) := mul_pos (by norm_num) hdR
  have hD2 : 0 < (d3den n : ℝ) * (16 * (d3den n : ℝ)) := mul_pos hdR hD
  have scale (j : Fin (n+1)) :
      ((d3den n : ℝ) * (16 * (d3den n : ℝ))) * (q3 n * a3 n j) =
        (d3num n : ℝ) * (d3A n j : ℝ) := by
    unfold q3 a3
    field_simp [ne_of_gt hdR]
    <;> ring
  refine ⟨div_pos (by exact_mod_cast hn) hdR, ?_, ?_, ?_, ?_, ?_⟩
  · have h0R : (d3A n 0 : ℝ) = 16*(d3den n : ℝ) := by exact_mod_cast h0
    change (d3A n 0 : ℝ) / (16 * (d3den n : ℝ)) = 1
    rw [h0R, div_self (ne_of_gt hD)]
  · intro i
    have hm := massAt_nonneg (d3primal n) i (fun p hp => (hx p hp).2)
    exact div_nonneg (by exact_mod_cast hm) hD.le
  · intro i
    have hh := (d3PrimalCheck_spec h2 i).1
    have hr : (d3num n : ℝ) * (d3A n i : ℝ) ≤
        (d3den n : ℝ) * (d3primalOrdinary n i : ℝ) :=
      by exact_mod_cast (sub_nonneg.mp hh)
    apply (mul_le_mul_left hD2).mp
    rw [scale, mul_assoc, sparseOrdinary i hd (fun p hp => (hx p hp).1)]
    exact hr
  · intro i hi
    have hh := (d3PrimalCheck_spec h2 i).2.1 hi
    have hr : (d3den n : ℝ) * (d3primalOrdinary n i : ℝ) =
        (d3num n : ℝ) * (d3A n i : ℝ) :=
      by exact_mod_cast (sub_eq_zero.mp hh)
    apply mul_left_cancel₀ (ne_of_gt hD2)
    rw [scale, mul_assoc, sparseOrdinary i hd (fun p hp => (hx p hp).1)]
    exact hr
  · intro i
    have hs : 0 ≤ (d3primalShadow n i : ℝ) := by
      exact_mod_cast (d3PrimalCheck_spec h2 i).2.2
    rw [← sparseShadow i hd (fun p hp => (hx p hp).1)] at hs
    exact nonneg_of_mul_nonneg_right hs hD

private theorem d3den_pos {n : Nat} (hn : 5 ≤ n) : 0 < d3den n := by
  have hm := Nat.mod_lt n (by decide : 0 < 8)
  interval_cases hh : n%8 <;> simp [d3den, hh, d3dual] <;> omega

private theorem w3high {n : Nat} {i : Fin (n+1)} (hi : 3 ≤ i.val) :
    w3 n i = 0 := by
  unfold w3 d3W
  cases he : i.val with
  | zero => omega
  | succ v => cases v with
    | zero => omega
    | succ v => cases v with
      | zero => omega
      | succ _ => simp

private theorem d3F_real {n : Nat} (hn : 5 ≤ n) (i : Fin (n+1)) :
    (d3F n i : ℝ) = ∑ j : Fin (n+1),
      (w3 n j * (kraw n j i : ℝ) - h3 n j * ((kraw n j i : ℝ) * paritySign i)) := by
  let z : Fin (n+1) := ⟨0, by omega⟩
  let o : Fin (n+1) := ⟨1, by omega⟩
  let t : Fin (n+1) := ⟨2, by omega⟩
  let F : Fin (n+1) → ℝ := fun j =>
    w3 n j * (kraw n j i : ℝ) - h3 n j * ((kraw n j i : ℝ) * paritySign i)
  change (d3F n i : ℝ) = ∑ j, F j
  let s : Finset (Fin (n+1)) := {z, o, t}
  have hsum : ∑ j ∈ s, F j = ∑ j, F j := by
    apply Finset.sum_subset (Finset.subset_univ s)
    intro j _ hj
    have hm : 3 ≤ j.val := by
      by_contra! hj'
      have hji : j.val = 0 ∨ j.val = 1 ∨ j.val = 2 := by omega
      rcases hji with hj'|hj'|hj'
      · have hh : j = z := Fin.ext hj'
        exact hj (by simp [hh,s])
      · have hh : j = o := Fin.ext hj'
        exact hj (by simp [hh,s])
      · have hh : j = t := Fin.ext hj'
        exact hj (by simp [hh,s])
    have hz : h3 n j = 0 := by
      unfold h3 d3H
      cases he : j.val with
      | zero => omega
      | succ v => cases v with
        | zero => omega
        | succ _ => simp
    simp [F, w3high hm, hz]
  have hzo : z ≠ o := by intro h; have := congrArg Fin.val h; change (0:Nat)=1 at this; omega
  have hzt : z ≠ t := by intro h; have := congrArg Fin.val h; change (0:Nat)=2 at this; omega
  have hot : o ≠ t := by intro h; have := congrArg Fin.val h; change (1:Nat)=2 at this; omega
  rw [← hsum]
  have hs : (∑ j ∈ s, F j) = F z + F o + F t := by
    simp [s, hzo, hzt, hot, Finset.sum_insert, add_assoc]
  rw [hs]
  have hk1 : (kraw n 1 i : ℝ) = 3*(n:ℝ)-4*(i.val:ℝ) := by
    exact_mod_cast kraw_first_row n i (Nat.le_of_lt_succ i.isLt)
  have hk2 : 2*(kraw n 2 i : ℝ) =
      (3*(n:ℝ)-4*(i.val:ℝ))^2-2*(3*(n:ℝ)-4*(i.val:ℝ))-3*(n:ℝ) := by
    exact_mod_cast kraw_second_row n i (Nat.le_of_lt_succ i.isLt)
  simp only [F, w3, h3, z, o, t, d3W, d3H, kraw_zero_row, Int.cast_one, Int.cast_zero,
    Int.cast_ofNat, zero_mul, mul_one, sub_zero, d3den, hk1]
  unfold d3F
  push_cast
  linarith only [hk2]

private theorem real_d3_slack {n : Nat} (hn : 5 ≤ n) (i : Fin (n+1)) :
    (d3den n : ℝ) * dualSlack n (q3 n) (w3 n) (h3 n) i = (d3Slack n i : ℝ) := by
  unfold dualSlack d3Slack q3
  rw [← d3F_real hn i]
  push_cast
  unfold w3
  field_simp [show (d3den n : ℝ) ≠ 0 by exact_mod_cast (ne_of_gt (d3den_pos hn))]
  <;> ring

private theorem d3_multipliers {n : Nat} (hn : 5 ≤ n) (i : Fin (n+1)) :
    0 ≤ w3 n i ∧ 0 ≤ h3 n i ∧ 0 < w3 n 0 := by
  have hd := d3den_pos hn
  have hm := Nat.mod_lt n (by decide : 0 < 8)
  have h : 0 < w3 n 0 := by
    change 0 < (d3den n : ℝ)
    exact_mod_cast hd
  refine ⟨?_, ?_, h⟩
  · unfold w3 d3W
    split
    · exact_mod_cast hd.le
    · interval_cases he : n%8 <;> norm_num [d3dual, he]
    · norm_num
    · norm_num
  · unfold h3 d3H
    split
    · interval_cases he : n%8 <;> norm_num [d3dual, he]
    · interval_cases he : n%8 <;> norm_num [d3dual, he]
    · norm_num

private theorem certified_d3_slacks {n : Nat} (hn : 5 ≤ n) (i : Fin (n+1)) :
    0 ≤ dualSlack n (q3 n) (w3 n) (h3 n) i ∧
      ((0 < i.val ∧ i.val < 3) → 0 < dualSlack n (q3 n) (w3 n) (h3 n) i) := by
  have hi : 0 ≤ d3Slack n i ∧ ((0 < i.val ∧ i.val < 3) → 0 < d3Slack n i) := by
    by_cases hh : 256 ≤ n
    · exact d3_large_dual_slack hh
    · have h := (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp
        (smallData hn (Nat.lt_of_not_ge hh))).1)).2
      have hh' := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr i.isLt))
      exact hh'.2.2
  have hd : 0 < (d3den n : ℝ) := by exact_mod_cast d3den_pos hn
  constructor
  · apply nonneg_of_mul_nonneg_right _ hd
    rw [real_d3_slack hn i]
    exact_mod_cast hi.1
  · intro h
    apply pos_of_mul_pos_right _ hd.le
    rw [real_d3_slack hn i]
    exact_mod_cast (hi.2 h)

/-- All lengths n ≥ 5: the displayed residue-class value is a lower bound on q. -/
theorem distance_three_q_lower {n : Nat} {q : ℝ} {a : Coefficients n}
    (hn : 5 ≤ n) (ha : FeasibleQ n 3 q a) : q3 n ≤ q := by
  exact certified_optimum_lower_bound ha (fun i => w3high (i:=i))
    (fun i => (d3_multipliers hn i).1) (d3_multipliers hn 0).2.2
    (fun i => (d3_multipliers hn i).2.1) (fun i => (certified_d3_slacks hn i).1)

/-- All lengths n ≥ 5: any enumerator achieving the bound is pure. -/
theorem distance_three_pure_at_q3 {n : Nat} {a : Coefficients n}
    (hn : 5 ≤ n) (ha : FeasibleQ n 3 (q3 n) a) : Pure n 3 a := by
  exact certified_optimum_pure ha (fun i => w3high (i:=i)) (fun i => (d3_multipliers hn i).2.1)
    (fun i => (certified_d3_slacks hn i).1) (fun i h1 h2 => (certified_d3_slacks hn i).2 ⟨h1,h2⟩)

end QuantumFormalizations.CRSS

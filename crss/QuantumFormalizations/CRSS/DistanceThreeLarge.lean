import QuantumFormalizations.CRSS.DistanceThree
import QuantumFormalizations.CRSS.DistanceThreeLargeData
import QuantumFormalizations.CRSS.Volume

open scoped BigOperators
namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0
set_option maxRecDepth 4096

private theorem massAt_vanish (xs : List (Nat × Int)) (i : Nat)
    (hx : ∀ p ∈ xs, p.1 ≠ i) : massAt xs i = 0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨j,m⟩
    have hn := hx (j,m) (List.mem_cons_self ..)
    simp [massAt, hn, ih (fun p hp => hx p (List.mem_cons_of_mem _ hp))]

private theorem a3_support {n : Nat} (hn : 256 ≤ n) (i : Fin (n+1)) (h0 : i ≠ 0)
    (hi : a3 n i ≠ 0) :
    (-7:Int) ≤ 3*(n:Int)-4*(i.val:Int) ∧ (3*(n:Int)-4*(i.val:Int)) ≤ 7 := by
  by_contra! hbad
  have he : d3A n i = 0 := by
    apply massAt_vanish
    intro p hp he
    have h := (d3_large_support hn).2 p hp
    rcases h with h|h
    · apply h0
      apply Fin.ext
      exact he ▸ h
    · exact (not_lt_of_ge (he ▸ h.2.2)) (hbad (he ▸ h.2.1))
  exact hi (by simp [a3, he])

private theorem center_three {n i : Nat} (hn : 256 ≤ n) (hi : i ≤ n)
    (hx1 : (-7:Int) ≤ 3*(n:Int)-4*(i:Int)) (hx2 : 3*(n:Int)-4*(i:Int) ≤ 7) :
    |(kraw n 3 i : ℝ)| ≤ 13*(n:ℝ) := by
  have h := kraw_third_row n i hi
  have hnI : (256:Int) ≤ n := by exact_mod_cast hn
  have hI : |kraw n 3 i| ≤ 13*(n:Int) := by
    rw [abs_le]
    interval_cases hx : 3*(n:Int)-4*(i:Int)  <;>
      norm_num at h <;> constructor <;> omega
  exact_mod_cast hI

private theorem center_row {n i j : Nat} (hn : 256 ≤ n) (hi : i ≤ n)
    (hj : 3 ≤ j) (hjn : j ≤ n)
    (hx1 : (-7:Int) ≤ 3*(n:Int)-4*(i:Int)) (hx2 : 3*(n:Int)-4*(i:Int) ≤ 7) :
    |(kraw n j i : ℝ)| ≤ vol n j/(8*(n:ℝ)) := by
  have hnR : (256:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  by_cases h3 : j = 3
  · subst j
    apply (center_three hn hi hx1 hx2).trans
    apply (le_div_iff₀ (by positivity : 0 < 8*(n:ℝ))).mpr
    have hP := vol_three_lower hn
    have hT := mul_nonneg (sub_nonneg.mpr (show 26 ≤ (n:ℝ) by linarith)) (sq_nonneg (n:ℝ))
    nlinarith only [hP,hT]
  · apply kraw_center_high (B:=8) hn hi (by omega) hjn (by decide) (by omega) hx1
    norm_num
    have hT := mul_nonneg (sub_nonneg.mpr (show 255 ≤ (n:ℝ) by linarith)) hnp.le
    nlinarith only [hnR,hT]

theorem distance_three_large_feasible {n : Nat} (hn : 256 ≤ n) :
    FeasibleQ n 3 (q3 n) (a3 n) := by
  have ⟨h0,h1,h2,hT0,hT1,hT2,hS0,hS1,hS2,hd,hN,hNupper⟩ := d3_large_low_data hn
  have hsp := (d3_large_support hn).1
  have hdR : 0 < (d3den n : ℝ) := by exact_mod_cast hd
  have hD : 0 < 16*(d3den n : ℝ) := mul_pos (by norm_num) hdR
  have hnR : (256:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  have hA0 : a3 n 0 = 1 := by
    have h : (d3A n 0 : ℝ) = 16*(d3den n : ℝ) := by exact_mod_cast h0
    change (d3A n 0 : ℝ)/(16*(d3den n : ℝ)) = 1
    rw [h,div_self (ne_of_gt hD)]
  have hA (i : Fin (n+1)) : 0 ≤ a3 n i := by
    have hm := massAt_nonneg (d3primal n) i (fun p hp => (hsp p hp).2)
    exact div_nonneg (by exact_mod_cast hm) hD.le
  have hq : 0 < q3 n := div_pos (by exact_mod_cast hN) hdR
  have hq4 : q3 n ≤ 4*(n:ℝ) := by
    unfold q3
    apply (div_le_iff₀ hdR).mpr
    exact_mod_cast hNupper
  have hB0 : transform n (a3 n) 0 = q3 n := by
    apply mul_left_cancel₀ (ne_of_gt hD)
    rw [sparseOrdinary 0 hd (fun p hp => (hsp p hp).1)]
    have ht : (d3primalOrdinary n 0 : ℝ) = 16*(d3num n : ℝ) := by exact_mod_cast hT0
    change (d3primalOrdinary n 0 : ℝ) = _
    rw [ht]
    unfold q3
    field_simp [ne_of_gt hdR]
    <;> ring
  have hsum : (∑ i, a3 n i) = q3 n := by
    have he : transform n (a3 n) 0 = ∑ i, a3 n i := by
      simp [transform,kraw_zero_row]
    exact he.symm.trans hB0
  have hqA (i : Fin (n+1)) : q3 n * a3 n i ≤ 16*(n:ℝ)^2 := by
    have hle := Finset.single_le_sum (fun j _ => hA j) (Finset.mem_univ i)
    rw [hsum] at hle
    exact (mul_le_mul hq4 (hle.trans hq4) (hA i) (by positivity)).trans_eq (by ring)
  have hlow (i : Fin (n+1)) (hi : i.val < 3) : transform n (a3 n) i = q3 n * a3 n i := by
    have hr : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hr with hi'|hi'|hi'
    · have he : i = 0 := Fin.ext hi'
      rw [he,hB0,hA0,mul_one]
    · have hL := sparseOrdinary i hd (fun p hp => (hsp p hp).1)
      rw [hi',hT1,Int.cast_zero] at hL
      have hR : a3 n i = 0 := by simp [a3,hi',h1]
      rw [hR,mul_zero]
      exact (mul_eq_zero.mp hL).resolve_left (ne_of_gt hD)
    · have hL := sparseOrdinary i hd (fun p hp => (hsp p hp).1)
      rw [hi',hT2,Int.cast_zero] at hL
      have hR : a3 n i = 0 := by simp [a3,hi',h2]
      rw [hR,mul_zero]
      exact (mul_eq_zero.mp hL).resolve_left (ne_of_gt hD)
  have hSlow (i : Fin (n+1)) (hi : i.val < 3) : 0 ≤ shadow n (a3 n) i := by
    have h := sparseShadow i hd (fun p hp => (hsp p hp).1)
    have hs : 0 ≤ d3primalShadow n i := by
      have hr : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
      rcases hr with hi'|hi'|hi' <;> rw [hi'] <;> assumption
    apply nonneg_of_mul_nonneg_right _ hD
    rw [h]
    exact_mod_cast hs
  have high_both (j : Fin (n+1)) (hj : 3 ≤ j.val) :
      vol n j / 2 ≤ transform n (a3 n) j ∧ vol n j / 2 ≤ shadow n (a3 n) j := by
    let P : ℝ := vol n j/(8*(n:ℝ))
    have hP : 0 ≤ P := div_nonneg (vol_nonneg n j) (by positivity)
    let s : Finset (Fin (n+1)) := Finset.univ.erase 0
    have hs_le : ∑ i ∈ s, a3 n i ≤ q3 n := by
      rw [← hsum]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => hA i)
    have hsize : P * (∑ i ∈ s, a3 n i) ≤ vol n j/2 := by
      calc
        P * (∑ i ∈ s, a3 n i) ≤ P * q3 n := mul_le_mul_of_nonneg_left hs_le hP
        _ ≤ P*(4*(n:ℝ)) := mul_le_mul_of_nonneg_left hq4 hP
        _ = _ := by unfold P; field_simp [ne_of_gt hnp]; ring
    have hbase (i : Fin (n+1)) (hi : i ∈ s) :
        |(kraw n j i : ℝ) * a3 n i| ≤ P * a3 n i := by
      by_cases ha : a3 n i = 0
      · simp [ha]
      · have ho : i ≠ 0 := (Finset.mem_erase.mp hi).1
        have hx := a3_support hn i ho ha
        rw [abs_mul,abs_of_nonneg (hA i)]
        exact mul_le_mul_of_nonneg_right
          (center_row hn (Nat.le_of_lt_succ i.isLt) hj (Nat.le_of_lt_succ j.isLt) hx.1 hx.2) (hA i)
    have hterm : ∀ b : Bool, ∀ i ∈ s,
        -(P*a3 n i) ≤ (kraw n j i : ℝ)*
          (if b then (paritySign i : ℝ)*a3 n i else a3 n i) := by
      intro b i hi
      have hb := abs_le.mp (hbase i hi)
      cases b
      · simpa only [Bool.false_eq_true, ↓reduceIte] using hb.1
      · have hp : (paritySign i : ℝ) = 1 ∨ (paritySign i : ℝ) = -1 := by
          unfold paritySign; split <;> simp
        rcases hp with h|h <;> rw [if_pos rfl,h]
        · simpa using hb.1
        · simp only [neg_mul,one_mul,mul_neg]
          exact neg_le_neg hb.2
    have hf (b : Bool) :
        -(vol n j/2) ≤ ∑ i ∈ s, (kraw n j i : ℝ)*
          (if b then (paritySign i : ℝ)*a3 n i else a3 n i) := by
      have h := Finset.sum_le_sum (fun i hi => hterm b i hi)
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum] at h
      exact (neg_le_neg hsize).trans h
    have hU := Finset.sum_erase_add (s := Finset.univ) (f := fun (i : Fin (n+1)) =>
      (kraw n j i : ℝ)*a3 n i) (Finset.mem_univ 0)
    have hV := Finset.sum_erase_add (s := Finset.univ) (f := fun (i : Fin (n+1)) =>
      (kraw n j i : ℝ)*((paritySign i : ℝ)*a3 n i)) (Finset.mem_univ 0)
    change _ + _ = transform n (a3 n) j at hU
    change _ + _ = shadow n (a3 n) j at hV
    simp only [Fin.val_zero,kraw_volume n j (Nat.le_of_lt_succ j.isLt), (show ((volume n j : Int) : ℝ) = vol n j from rfl),
      hA0,mul_one,show (paritySign 0 : ℝ) = 1 by norm_num [paritySign]] at hU hV
    have hu := hf false
    have hv := hf true
    simp only [Bool.false_eq_true, ↓reduceIte] at hu hv
    dsimp [s] at hu hv
    exact ⟨by linarith only [hu,hU],by linarith only [hv,hV]⟩
  refine ⟨hq,hA0,hA,?_,hlow,?_⟩
  · intro i
    by_cases hi : i.val < 3
    · exact (hlow i hi).ge
    · have hj : 3 ≤ i.val := Nat.le_of_not_gt hi
      have hvol : 16*(n:ℝ)^2 ≤ vol n i/2 := by
        by_cases he : i.val = 3
        · rw [he]
          have hT := mul_nonneg (sub_nonneg.mpr (show 8 ≤ (n:ℝ) by linarith)) (sq_nonneg (n:ℝ))
          nlinarith only [hT,vol_three_lower hn]
        · have hv := volume_high hn (show 4 ≤ i.val by omega) (Nat.le_of_lt_succ i.isLt)
          have hT := mul_nonneg (show 0 ≤ (n:ℝ)^2-16 by nlinarith) (sq_nonneg (n:ℝ))
          nlinarith only [hT,hv,sq_nonneg (n:ℝ)]
      exact (hqA i).trans (hvol.trans (high_both i hj).1)
  · intro i
    by_cases hi : i.val < 3
    · exact hSlow i hi
    · exact (div_nonneg (vol_nonneg n i) (by norm_num)).trans
        (high_both i (Nat.le_of_not_gt hi)).2

/-- Distance three is attained and strongly pure for every n ≥ 5. -/
theorem distance_three_exact {n : Nat} (hn : 5 ≤ n) :
    FeasibleQ n 3 (q3 n) (a3 n) ∧
    (∀ q a, FeasibleQ n 3 q a → q3 n ≤ q) ∧
    (∀ a, FeasibleQ n 3 (q3 n) a → Pure n 3 a) := by
  refine ⟨?_, fun _ _ h => distance_three_q_lower hn h,
    fun _ h => distance_three_pure_at_q3 hn h⟩
  by_cases h : n < 256
  · exact distance_three_small_feasible hn h
  · exact distance_three_large_feasible (Nat.le_of_not_gt h)

#print axioms distance_three_exact
end QuantumFormalizations.CRSS

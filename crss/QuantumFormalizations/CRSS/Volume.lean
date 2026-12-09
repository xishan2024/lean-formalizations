import QuantumFormalizations.CRSS.Orthogonality
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0

noncomputable def vol (n i : Nat) : ℝ := volume n i
def mode (n : Nat) : Nat := 3*(n+1)/4

theorem vol_nonneg (n i : Nat) : 0 ≤ vol n i := by
  unfold vol volume
  push_cast
  positivity

theorem vol_pos {n i : Nat} (h : i ≤ n) : 0 < vol n i := by
  unfold vol volume
  push_cast
  exact mul_pos (by positivity) (by exact_mod_cast (Nat.choose_pos h))

theorem vol_ratio {n i : Nat} (h : i ≤ n) :
    ((i:ℝ)+1) * vol n (i+1) = 3 * ((n:ℝ)-i) * vol n i := by
  have hh := Nat.choose_succ_right_eq n i
  have hc : (n.choose (i+1) : ℝ)*((i:ℝ)+1) =
      (n.choose i : ℝ)*((n:ℝ)-i) := by
    have t := congrArg (fun k : Nat => (k:ℝ)) hh
    simpa [Nat.cast_mul,Nat.cast_add,Nat.cast_sub h] using t
  unfold vol volume
  push_cast
  rw [pow_succ]
  calc
    ((i:ℝ)+1) * (3^i*3*(n.choose (i+1) : ℝ))
      = 3^i*3*((n.choose (i+1) : ℝ)*((i:ℝ)+1)) := by ring
    _ = 3 * ((n:ℝ)-i) * (3^i*(n.choose i : ℝ)) := by rw [hc]; ring

theorem vol_sum (n : Nat) : ∑ i ∈ Finset.range (n+1), vol n i = (4:ℝ)^n := by
  have h := add_pow (3:ℝ) 1 n
  rw [show (3:ℝ)+1 = 4 by norm_num] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i hi
  simp [vol,volume,Int.cast_mul,Int.cast_pow, mul_comm]

theorem mode_le_n (n : Nat) : mode n ≤ n := by unfold mode; omega

theorem vol_increase {n i : Nat} (hi : i+1 ≤ mode n) : vol n i ≤ vol n (i+1) := by
  have hn := mode_le_n n
  have hr := vol_ratio (show i ≤ n by omega)
  have hcoeff : ((i:ℝ)+1) ≤ 3*((n:ℝ)-i) := by
    unfold mode at hi
    have hz : 4*i+1 ≤ 3*n := by omega
    have hzr : (4:ℝ)*i+1 ≤ (3:ℝ)*n := by exact_mod_cast hz
    linarith only [hzr]
  apply (mul_le_mul_left (by positivity : 0 < (i:ℝ)+1)).mp
  rw [hr]
  exact mul_le_mul_of_nonneg_right hcoeff (vol_nonneg n i)

theorem vol_decrease {n i : Nat} (hm : mode n ≤ i) (hi : i ≤ n) :
    vol n (i+1) ≤ vol n i := by
  have hr := vol_ratio hi
  have hcoeff : 3*((n:ℝ)-i) ≤ ((i:ℝ)+1) := by
    unfold mode at hm
    have hz : 3*n ≤ 4*i+1 := by omega
    have hzr : (3:ℝ)*n ≤ (4:ℝ)*i+1 := by exact_mod_cast hz
    linarith only [hzr]
  apply (mul_le_mul_left (by positivity : 0 < (i:ℝ)+1)).mp
  rw [hr]
  exact mul_le_mul_of_nonneg_right hcoeff (vol_nonneg n i)

private theorem incOn {n i j : Nat} (hij : i ≤ j) (hj : j ≤ mode n) :
    vol n i ≤ vol n j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih =>
    exact (ih (by omega)).trans (vol_increase hj)

private theorem decOn {n i j : Nat} (hi : mode n ≤ i) (hij : i ≤ j) (hj : j ≤ n) :
    vol n j ≤ vol n i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj' ih =>
    exact (vol_decrease (by omega) (by omega)).trans (ih (by omega))

theorem mode_max {n i : Nat} (hi : i ≤ n) : vol n i ≤ vol n (mode n) := by
  by_cases h : i ≤ mode n
  · exact incOn h le_rfl
  · exact decOn le_rfl (Nat.le_of_lt (Nat.lt_of_not_ge h)) hi

theorem mode_average (n : Nat) :
    (4:ℝ)^n ≤ ((n:ℝ)+1) * vol n (mode n) := by
  rw [← vol_sum]
  calc
    (∑ i ∈ Finset.range (n+1), vol n i) ≤
      ∑ _i ∈ Finset.range (n+1), vol n (mode n) :=
      Finset.sum_le_sum (fun i hi => mode_max (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
    _ = _ := by simp [nsmul_eq_mul]

private theorem vol_similar_step {n i : Nat} (hn : 256 ≤ n)
    (hi : i ≤ n) (hc1 : (3*(n:Int)-4*(i:Int)) ≤ 12)
    (hc2 : (-12:Int) ≤ (3*(n:Int)-4*(i:Int))) :
    9 * vol n i ≤ 10 * vol n (i+1) ∧
      9 * vol n (i+1) ≤ 10 * vol n i := by
  have hr := vol_ratio hi
  have hnR : (256:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 3*(n:ℝ)-4*(i:ℝ) ≤ 12 := by exact_mod_cast hc1
  have h2 : (-12:ℝ) ≤ 3*(n:ℝ)-4*(i:ℝ) := by exact_mod_cast hc2
  have hb : 0 < (i:ℝ)+1 := by positivity
  constructor
  · apply (mul_le_mul_left hb).mp
    calc
      ((i:ℝ)+1)*(9*vol n i) = (9*((i:ℝ)+1))*vol n i := by ring
      _ ≤ (10*(3*((n:ℝ)-i)))*vol n i := by
        exact mul_le_mul_of_nonneg_right (by linarith only [h2, hnR]) (vol_nonneg n i)
      _ = ((i:ℝ)+1)*(10*vol n (i+1)) := by rw [mul_assoc, ← hr]; ring
  · apply (mul_le_mul_left hb).mp
    calc
      ((i:ℝ)+1)*(9*vol n (i+1)) = 9*(3*((n:ℝ)-i))*vol n i := by
        rw [mul_left_comm, hr]; ring
      _ ≤ (10*((i:ℝ)+1))*vol n i := by
        exact mul_le_mul_of_nonneg_right (by linarith only [h1, hnR]) (vol_nonneg n i)
      _ = ((i:ℝ)+1)*(10*vol n i) := by ring

theorem volume_center {n i : Nat} (hn : 256 ≤ n)
    (h1 : (3*(n:Int)-4*(i:Int)) ≤ 9) (h2 : (-7:Int) ≤ 3*(n:Int)-4*(i:Int)) :
    (4:ℝ)^n ≤ 2*((n:ℝ)+1)*vol n i := by
  let m := mode n
  have hm : m = 3*(n+1)/4 := rfl
  have hnle : m ≤ n := mode_le_n n
  have hdiff : m ≤ i+3 ∧ i ≤ m+3 := by omega
  have hnear (v : Nat) (hv : (m ≤ v ∧ v ≤ i) ∨ (i ≤ v ∧ v ≤ m)) :
      9*vol n v ≤ 10*vol n (v+1) ∧ 9*vol n (v+1) ≤ 10*vol n v := by
    apply vol_similar_step hn (by omega) <;> omega
  have hrel : vol n m ≤ 2*vol n i := by
    by_cases hc : m ≤ i
    · have hh : i-m = 0 ∨ i-m = 1 ∨ i-m = 2 ∨ i-m = 3 := by omega
      rcases hh with h|h|h|h
      · have he : m = i := by omega
        rw [he]
        linarith only [vol_nonneg n i]
      · have he : i = m+1 := by omega
        rw [he]
        have ha := (hnear m (Or.inl ⟨le_rfl, hc⟩)).1
        linarith only [ha, vol_nonneg n (m+1)]
      · have he : i = m+2 := by omega
        rw [he]
        have ha := (hnear m (Or.inl ⟨le_rfl,hc⟩)).1
        have hb := (hnear (m+1) (Or.inl ⟨by omega,by omega⟩)).1
        linarith only [ha,hb,vol_nonneg n (m+2)]
      · have he : i = m+3 := by omega
        rw [he]
        have ha := (hnear m (Or.inl ⟨le_rfl,hc⟩)).1
        have hb := (hnear (m+1) (Or.inl ⟨by omega,by omega⟩)).1
        have hd := (hnear (m+2) (Or.inl ⟨by omega,by omega⟩)).1
        linarith only [ha,hb,hd,vol_nonneg n (m+3)]
    · have hh : m-i = 1 ∨ m-i = 2 ∨ m-i = 3 := by omega
      rcases hh with h|h|h
      · have he : m = i+1 := by omega
        rw [he]
        have ha := (hnear i (Or.inr ⟨le_rfl,by omega⟩)).2
        linarith only [ha,vol_nonneg n i]
      · have he : m = i+2 := by omega
        rw [he]
        have ha := (hnear i (Or.inr ⟨le_rfl,by omega⟩)).2
        have hb := (hnear (i+1) (Or.inr ⟨by omega,by omega⟩)).2
        linarith only [ha,hb,vol_nonneg n i]
      · have he : m = i+3 := by omega
        rw [he]
        have ha := (hnear i (Or.inr ⟨le_rfl,by omega⟩)).2
        have hb := (hnear (i+1) (Or.inr ⟨by omega,by omega⟩)).2
        have hd := (hnear (i+2) (Or.inr ⟨by omega,by omega⟩)).2
        linarith only [ha,hb,hd,vol_nonneg n i]
  exact (mode_average n).trans (by
    change ((n:ℝ)+1)*vol n m ≤ _
    calc
      ((n:ℝ)+1)*vol n m ≤ ((n:ℝ)+1)*(2*vol n i) :=
        mul_le_mul_of_nonneg_left hrel (by positivity)
      _ = _ := by ring)


private theorem vol_three_exact {n : Nat} (hn : 3 ≤ n) :
    2 * vol n 3 = 9*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2) := by
  have hv : vol n 0 = 1 := by simp [vol, volume]
  have r0 := vol_ratio (show 0 ≤ n by omega)
  have r1 := vol_ratio (show 1 ≤ n by omega)
  have r2 := vol_ratio (show 2 ≤ n by omega)
  norm_num [hv] at r0 r1 r2
  rw [r0] at r1
  have q := congrArg ((3*((n:ℝ)-2)) * ·) r1
  dsimp only at q
  nlinarith only [q,r2]

private theorem vol_four_exact {n : Nat} (hn : 4 ≤ n) :
    8 * vol n 4 = 27*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3) := by
  have r3 := vol_ratio (show 3 ≤ n by omega)
  norm_num at r3
  have q := congrArg ((3*((n:ℝ)-3)) * ·) (vol_three_exact (show 3 ≤ n by omega))
  dsimp only at q
  nlinarith only [q,r3]

theorem vol_three_lower {n : Nat} (hn : 256 ≤ n) :
    4*(n:ℝ)^3 ≤ vol n 3 := by
  have hnR : (256:ℝ) ≤ n := by exact_mod_cast hn
  let t : ℝ := n-256
  have ht : 0 ≤ t := sub_nonneg.mpr hnR
  have he : (n:ℝ) = t+256 := by dsimp [t]; ring
  have h : 0 ≤ 9*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)-8*(n:ℝ)^3 := by
    have hb : 9*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)-8*(n:ℝ)^3 =
      15012352+182802*t+741*t^2+t^3 := by rw [he]; ring
    rw [hb]
    positivity
  linarith only [h, vol_three_exact (show 3 ≤ n by omega)]

private theorem vol_four_lower {n : Nat} (hn : 256 ≤ n) :
    3*(n:ℝ)^4 ≤ vol n 4 := by
  have hnR : (256:ℝ) ≤ n := by exact_mod_cast hn
  let t : ℝ := n-256
  have ht : 0 ≤ t := sub_nonneg.mpr hnR
  have he : (n:ℝ) = t+256 := by dsimp [t]; ring
  have h : 0 ≤ 27*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)-24*(n:ℝ)^4 := by
    have hb : 27*(n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)-24*(n:ℝ)^4 =
      10186415616+169627998*t+1055529*t^2+2910*t^3+3*t^4 := by rw [he]; ring
    rw [hb]
    positivity
  linarith only [h, vol_four_exact (show 4 ≤ n by omega)]

private theorem vol_endpoint {n : Nat} (hn : 256 ≤ n) :
    3*(n:ℝ)^4 ≤ vol n n := by
  have hv (m : Nat) : vol m m = (3 : ℝ)^m := by simp [vol,volume]
  simp only [hv]
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ (3 : ℝ) n]
    push_cast
    have hnR : (256:ℝ) ≤ n := by exact_mod_cast hn
    have hx : 0 ≤ (n:ℝ)+1 := by positivity
    have hy : (n:ℝ)+1 ≤ (5/4)*(n:ℝ) := by linarith only [hnR]
    have hpow := pow_le_pow_left₀ hx hy 4
    have hscale : (5/4*(n:ℝ))^4 = (625/256)*(n:ℝ)^4 := by ring
    rw [hscale] at hpow
    have hp : 0 ≤ (n:ℝ)^4 := by positivity
    linarith only [ih,hpow,hp]

theorem volume_high {n j : Nat} (hn : 256 ≤ n) (hj : 4 ≤ j) (hjn : j ≤ n) :
    3*(n:ℝ)^4 ≤ vol n j := by
  by_cases hm : j ≤ mode n
  · exact (vol_four_lower hn).trans (incOn hj hm)
  · exact (vol_endpoint hn).trans (decOn (Nat.le_of_lt (Nat.lt_of_not_ge hm)) hjn le_rfl)

/-- A summand's share of the weighted Krawtchouk square norm. -/
theorem individual_kraw_square {n i j : Nat} (hi : i ≤ n) (hj : j ≤ n) :
    vol n i * (kraw n j i : ℝ)^2 ≤ (4:ℝ)^n * vol n j := by
  have he : (∑ k ∈ Finset.range (n+1), vol n k*(kraw n j k : ℝ)^2) =
      (4:ℝ)^n*vol n j := by
    unfold vol
    exact_mod_cast weighted_orthogonality n j hj
  rw [←he]
  exact Finset.single_le_sum (fun k _ => mul_nonneg (vol_nonneg n k) (sq_nonneg (kraw n j k : ℝ)))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Near the binomial mode, weighted orthogonality gives a uniform real bound
at every row of degree at least four. -/
theorem kraw_center_high {n i j B : Nat}
    (hn : 256 ≤ n) (hi : i ≤ n) (hj : 4 ≤ j) (hj' : j ≤ n) (hB : 0 < B)
    (h1 : 3*(n:Int)-4*(i:Int) ≤ 9) (h2 : (-7:Int) ≤ 3*(n:Int)-4*(i:Int))
    (hBn : 2*((n:ℝ)+1)*(B:ℝ)^2 ≤ 3*(n:ℝ)^2) :
    |(kraw n j i : ℝ)| ≤ vol n j / ((B:ℝ)*n) := by
  have hi_pos := vol_pos hi
  have hj_pos := vol_pos hj'
  have hn_pos : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hB_pos : (0:ℝ) < B := by exact_mod_cast hB
  have hden : 0 < (B:ℝ)*n := mul_pos hB_pos hn_pos
  have hv := volume_high hn hj hj'
  have hc := volume_center hn h1 h2
  have hp := individual_kraw_square hi hj'
  have hh : (kraw n j i : ℝ)^2 ≤ 2*((n:ℝ)+1)*vol n j := by
    apply (mul_le_mul_left hi_pos).mp
    have H := hp.trans (mul_le_mul_of_nonneg_right hc hj_pos.le)
    linarith only [H, show 2*((n:ℝ)+1)*vol n i*vol n j =
      vol n i*(2*((n:ℝ)+1)*vol n j) by ring]
  have hcoeff : 2*((n:ℝ)+1)*((B:ℝ)*n)^2 ≤ vol n j := by
    have H := mul_le_mul_of_nonneg_right hBn (sq_nonneg (n:ℝ))
    nlinarith only [H,hv]
  apply (le_div_iff₀ hden).mpr
  have hsq : ((|(kraw n j i : ℝ)|)*((B:ℝ)*n))^2 ≤ (vol n j)^2 := by
    rw [mul_pow, sq_abs]
    have hA := mul_le_mul_of_nonneg_right hh (sq_nonneg ((B:ℝ)*n))
    have hC := mul_le_mul_of_nonneg_right hcoeff hj_pos.le
    nlinarith only [hA,hC]
  nlinarith only [hsq, mul_nonneg (abs_nonneg (kraw n j i : ℝ)) hden.le,hj_pos]

end QuantumFormalizations.CRSS

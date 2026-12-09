import QuantumFormalizations.CRSS.Edges
import QuantumFormalizations.CRSS.Basic

open scoped BigOperators
namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0
set_option maxRecDepth 4096

private theorem parity_abs (i : Nat) : |(paritySign i : ℝ)| = 1 := by
  unfold paritySign; split <;> norm_num

/-- All rows j ≥ 4 have the required margins: simultaneous sign control of
both MacWilliams and shadow rows. The finite checks below 512 are separate. -/
theorem distance_four_high_rows {n : Nat} (hn : 512≤n) {a : Coefficients n} {q : ℝ}
    (hA0 : a 0=1) (hA : ∀ i, 0≤a i) (hq : 0<q)
    (hMass : (∑ i, a i)=q) (hUpper : q≤13*(n:ℝ))
    (hEdge : a ⟨n,by omega⟩ + a ⟨n-1,by omega⟩ ≤ 40)
    (hSupport : ∀ i, i≠0 → a i≠0 → i.val=n ∨ i.val=n-1 ∨
      ((-7:Int)≤3*(n:Int)-4*(i.val:Int) ∧ 3*(n:Int)-4*(i.val:Int)≤9))
    (j : Fin (n+1)) (hj : 4≤j.val) :
    q*a j≤transform n a j ∧ 0≤shadow n a j := by
  have hnR : (512:ℝ)≤n := by exact_mod_cast hn
  have hnp : 0 < (n:ℝ) := by linarith
  have hvol := vol_pos (Nat.le_of_lt_succ j.isLt)
  have hn256 : 256≤n := by omega
  let V := vol n j
  let P := V/(27*(n:ℝ))
  let E := V/81
  have hP : 0≤P := div_nonneg hvol.le (by positivity)
  have hE : 0≤E := div_nonneg hvol.le (by norm_num)
  let u : Fin (n+1) := ⟨n,by omega⟩
  let v : Fin (n+1) := ⟨n-1,by omega⟩
  let e (i : Fin (n+1)) : ℝ := (if i=u then a i else 0)+(if i=v then a i else 0)
  let s : Finset (Fin (n+1)) := Finset.univ.erase 0
  have he (i : Fin (n+1)) : 0≤e i := by
    unfold e
    exact add_nonneg (by split <;> simp [hA]) (by split <;> simp [hA])
  have hs_le : (∑ i ∈ s, a i)≤q := by
    rw [← hMass]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => hA i)
  have hEsum : (∑ i ∈ s, e i)≤40 := by
    calc
      (∑ i ∈ s, e i) ≤ ∑ i, e i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun i _ _ => he i)
      _ = a u+a v := by simp [e, Finset.sum_add_distrib]
      _ ≤ 40 := hEdge
  have htot : (∑ i ∈ s, (P*a i+E*e i)) ≤ 79*V/81 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      P*(∑ i ∈ s, a i)+E*(∑ i ∈ s, e i) ≤ P*(13*(n:ℝ))+E*40 :=
        add_le_add (mul_le_mul_of_nonneg_left (hs_le.trans hUpper) hP)
          (mul_le_mul_of_nonneg_left hEsum hE)
      _ = _ := by unfold P E; field_simp [ne_of_gt hnp]; ring
  have hterm (i : Fin (n+1)) (hi : i∈s) : |(kraw n j i : ℝ)*a i|≤P*a i+E*e i := by
    by_cases hai : a i = 0
    · simp only [hai,mul_zero,abs_zero,zero_add]
      exact mul_nonneg hE (he i)
    · have hsp := hSupport i (Finset.mem_erase.mp hi).1 hai
      have hcases := kraw_edge_high n j hn hj (Nat.le_of_lt_succ j.isLt)
      rw [abs_mul, abs_of_nonneg (hA i)]
      rcases hsp with h1|h2|h3
      · have hi' : i=u := Fin.ext h1
        have hl : |(kraw n j i : ℝ)|≤E := by simpa [h1,E,V] using hcases.1
        have hle : a i≤e i := by
          unfold e
          rw [if_pos hi']
          exact le_add_of_nonneg_right (by split <;> simp [hA])
        exact (mul_le_mul_of_nonneg_right hl (hA i)).trans
          ((mul_le_mul_of_nonneg_left hle hE).trans (le_add_of_nonneg_left (mul_nonneg hP (hA i))))
      · have hi' : i=v := Fin.ext h2
        have hl : |(kraw n j i : ℝ)|≤E := by simpa [h2,E,V] using hcases.2
        have hle : a i≤e i := by
          unfold e
          rw [if_pos hi']
          exact le_add_of_nonneg_left (by split <;> simp [hA])
        exact (mul_le_mul_of_nonneg_right hl (hA i)).trans
          ((mul_le_mul_of_nonneg_left hle hE).trans (le_add_of_nonneg_left (mul_nonneg hP (hA i))))
      · have hc : |(kraw n j i : ℝ)|≤P := by
          apply kraw_center_high (B:=27) hn256 (Nat.le_of_lt_succ i.isLt)
            hj (Nat.le_of_lt_succ j.isLt) (by decide) h3.2 h3.1
          have hT := mul_nonneg (show (0:ℝ)≤(n:ℝ)-512 by linarith) hnp.le
          norm_num
          nlinarith only [hT, hnR]
        exact (mul_le_mul_of_nonneg_right hc (hA i)).trans
          (le_add_of_nonneg_right (mul_nonneg hE (he i)))
  have hlower (b : Bool) :
      -(79*V/81) ≤ ∑ i ∈ s, (kraw n j i : ℝ)*
        (if b then (paritySign i : ℝ)*a i else a i) := by
    have hs (i : Fin (n+1)) (hi : i∈s) :
        -(P*a i+E*e i) ≤ (kraw n j i : ℝ)*
          (if b then (paritySign i : ℝ)*a i else a i) := by
      apply (abs_le.mp _).1
      cases b
      · exact hterm i hi
      · rw [if_pos rfl, ← mul_assoc, abs_mul, abs_mul,parity_abs,mul_one]
        simpa only [abs_mul] using hterm i hi
    have hh := Finset.sum_le_sum (fun i hi => hs i hi)
    rw [Finset.sum_neg_distrib] at hh
    exact (neg_le_neg htot).trans hh
  have hV0 : (kraw n j 0 : ℝ)=V := by rw [kraw_volume n j (Nat.le_of_lt_succ j.isLt)]; rfl
  have hu := Finset.sum_erase_add (s := Finset.univ) (f := fun (i : Fin (n+1)) =>
    (kraw n j i : ℝ)*a i) (Finset.mem_univ 0)
  have hv := Finset.sum_erase_add (s := Finset.univ) (f := fun (i : Fin (n+1)) =>
    (kraw n j i : ℝ)*((paritySign i : ℝ)*a i)) (Finset.mem_univ 0)
  change _+_ = transform n a j at hu
  change _+_ = shadow n a j at hv
  simp only [Fin.val_zero,hV0,hA0,mul_one,show (paritySign 0 : ℝ)=1 by norm_num [paritySign]] at hu hv
  have hh1 := hlower false
  have hh2 := hlower true
  dsimp [s] at hh1 hh2
  have htr : V/50≤transform n a j := by linarith only [hu,hh1,hvol]
  have hsh : V/50≤shadow n a j := by linarith only [hv,hh2,hvol]
  have ha := Finset.single_le_sum (fun i _ => hA i) (Finset.mem_univ j)
  rw [hMass] at ha
  have hprod : q*a j≤169*(n:ℝ)^2 := by
    exact (mul_le_mul hUpper (ha.trans hUpper) (hA j) (by positivity)).trans_eq (by ring)
  have hhuge := volume_high hn256 hj (Nat.le_of_lt_succ j.isLt)
  have hT := mul_nonneg (show 0≤(n:ℝ)^2-3000 by
    nlinarith only [hnR,mul_nonneg (sub_nonneg.mpr hnR) hnp.le]) (sq_nonneg (n:ℝ))
  have hsmall : 169*(n:ℝ)^2≤V/50 := by
    change 169*(n:ℝ)^2≤vol n j/50
    nlinarith only [hT,hhuge,sq_nonneg (n:ℝ)]
  exact ⟨hprod.trans (hsmall.trans htr), (div_nonneg hvol.le (by norm_num)).trans hsh⟩

end QuantumFormalizations.CRSS

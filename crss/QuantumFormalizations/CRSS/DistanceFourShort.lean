import QuantumFormalizations.CRSS.Basic
import QuantumFormalizations.CRSS.DistanceFourData

open scoped BigOperators
namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0
set_option maxRecDepth 4096

private def shortVectors (n : Nat) : List Int × List Int :=
  match n with
  | 0 => ([20480,6272,1280,128],[0,0,0,0])
  | 1 => ([7680,2560,576,64],[0,0,0,0])
  | 2 => ([2816,1024,256,32],[0,0,0,0])
  | 3 => ([1008,400,112,16],[0,0,0,0])
  | 4 => ([352,152,48,8],[0,0,0,0])
  | 5 => ([120,56,20,4],[0,0,0,0])
  | 6 => ([40,20,8,2],[0,0,0,0])
  | n => shortDual4 n

private def sw (n i : Nat) : Int := ((shortVectors n).1[i]?).getD 0
private def sh (n i : Nat) : Int := ((shortVectors n).2[i]?).getD 0

private def shortCheck (n : Nat) : Bool :=
  decide (0 < sw n 0) &&
  (List.range (n+1)).all fun i => decide (
    0≤sw n i ∧ 0≤sh n i ∧ (4≤i → sw n i=0) ∧
    (intSum (n+1) fun j => sw n j*kraw n j i -
      sh n j*(kraw n j i*paritySign i)) = 2^n*sw n i)

private theorem short_certificates : (List.range 10).all shortCheck = true := by
  decide +kernel

private theorem ints_as_sum (n : Nat) (f : Nat → Int) :
    intSum n f = ∑ i : Fin n, f i := by
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [intSum]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [intSum,List.range_succ,List.sum_append]

/-- No real K>1 is feasible at distance four at lengths at most nine. -/
theorem distance_four_short {n : Nat} (hn : n≤9) {K : ℝ} (hK : 1<K)
    (a : Coefficients n) : ¬ Feasible n 4 K a := by
  intro h
  have hc := List.all_eq_true.mp short_certificates n (List.mem_range.mpr (by omega))
  obtain ⟨h0,hs⟩ := Bool.and_eq_true_iff.mp hc
  have hh (i : Fin (n+1)) := of_decide_eq_true
    (List.all_eq_true.mp hs i (List.mem_range.mpr i.isLt))
  let w : Coefficients n := fun i => sw n i
  let v : Coefficients n := fun i => sh n i
  have hcoeff (i : Fin (n+1)) : dualSlack n ((2:ℝ)^n) w v i = 0 := by
    have hi := (hh i).2.2.2
    rw [ints_as_sum] at hi
    have hR : (∑ j : Fin (n+1), ((sw n j:ℝ)*(kraw n j i:ℝ) -
        (sh n j:ℝ)*((kraw n j i:ℝ)*(paritySign i:ℝ)))) = (2:ℝ)^n*(sw n i:ℝ) := by
      exact_mod_cast hi
    change _ - _ = 0
    exact sub_eq_zero.mpr hR
  have hupper : (2:ℝ)^n ≤ (2:ℝ)^n/K :=
    certified_optimum_lower_bound (w:=w) (h:=v) h.2
      (fun i hi => by dsimp [w]; exact_mod_cast ((hh i).2.2.1 hi))
      (fun i => by dsimp [w]; exact_mod_cast (hh i).1)
      (by dsimp [w]; exact_mod_cast of_decide_eq_true h0)
      (fun i => by dsimp [v]; exact_mod_cast (hh i).2.1)
      (fun i => (hcoeff i).ge)
  have hcontra := (le_div_iff₀ h.1).mp hupper
  have hp : 0 < (2:ℝ)^n := by positivity
  exact (not_lt_of_ge hcontra) (by simpa using mul_lt_mul_of_pos_left hK hp)

end QuantumFormalizations.CRSS

import QuantumFormalizations.CRSS.DistanceThreeLarge

namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0

noncomputable def q3table (n : Nat) : ℝ :=
  let Q : ℝ := 3*n
  match n%8 with
  | 0 => Q+4
  | 1 => (Q-3)*(Q+5)/(Q-7)
  | 2 => (Q-6)*(Q+2)/(Q-12)
  | 3 => (Q-1)*(Q+3)/(Q-3)
  | 4 => (Q-4)*(Q+4)/(Q-8)
  | 5 => Q+1
  | 6 => (Q-2)*(Q+6)/(Q-4)
  | _ => (Q-5)*(Q+3)/(Q-11)

theorem distance_three_table (n : Nat) (hn : 5≤n) : q3 n = q3table n := by
  have hR : (5:ℝ)≤n := by exact_mod_cast hn
  have hm := Nat.mod_lt n (by decide : 0 < 8)
  interval_cases he : n%8
  all_goals
    norm_num [q3,q3table,d3num,d3den,d3dual,he]
    try push_cast
  case «0» =>
    apply (div_eq_iff (show (3:ℝ)*n≠0 by linarith)).mpr
    ring
  case «5» =>
    apply (div_eq_iff (show (3:ℝ)*n+5≠0 by linarith)).mpr
    ring
  all_goals congr 1 <;> ring

private theorem linear_lt_exp {n : Nat} (hn : 5≤n) : (4:ℝ)*n < 2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ (2:ℝ) n]
    push_cast
    have hR : (5:ℝ)≤n := by exact_mod_cast hn
    linarith

theorem distance_three_q_lt {n : Nat} (hn : 5≤n) : q3 n < (2:ℝ)^n := by
  by_cases he : 256≤n
  · rcases d3_large_low_data he with ⟨_,_,_,_,_,_,_,_,_,hd,_,hU⟩
    have hR : 0 < (d3den n:ℝ) := by exact_mod_cast hd
    have hq : q3 n ≤ 4*(n:ℝ) := by
      unfold q3
      apply (div_le_iff₀ hR).mpr
      exact_mod_cast hU
    exact hq.trans_lt (linear_lt_exp hn)
  · have hi : n-5<251 := by omega
    have h := List.all_eq_true.mp d3_small_certificates (n-5) (List.mem_range.mpr hi)
    rw [Nat.sub_add_cancel hn] at h
    obtain ⟨h₁,_⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h₂,_⟩ := Bool.and_eq_true_iff.mp h₁
    obtain ⟨hd,_,hU,_⟩ := of_decide_eq_true h₂
    have hR : 0 < (d3den n : ℝ) := by exact_mod_cast hd
    unfold q3
    apply (div_lt_iff₀ hR).mpr
    exact_mod_cast hU

/-- Exact optimum stated in the original real dimension K, including K>1. -/
theorem distance_three_exact_dimension {n : Nat} (hn : 5≤n) :
    let K : ℝ := (2:ℝ)^n/q3table n
    1<K ∧ Feasible n 3 K (a3 n) ∧
      (∀ L a, Feasible n 3 L a → L≤K) ∧
      (∀ a, Feasible n 3 K a → Pure n 3 a) := by
  simp only [← distance_three_table n hn]
  have ⟨hA,hbound,hpure⟩ := distance_three_exact hn
  have hr := hA.positive
  have hp : 0 < (2:ℝ)^n := by positivity
  let K : ℝ := (2:ℝ)^n/q3 n
  have hK : 1<K := by
    unfold K
    apply (lt_div_iff₀ hr).mpr
    simpa using distance_three_q_lt hn
  have hInv : ((2:ℝ)^n)/K=q3 n := by
    unfold K
    field_simp [ne_of_gt hr,ne_of_gt hp]
  refine ⟨hK,⟨div_pos hp hr, hInv.symm ▸ hA⟩,?_,?_⟩
  · intro L a ha
    apply (le_div_iff₀ hr).mpr
    have hb := (le_div_iff₀ ha.1).mp (hbound _ _ ha.2)
    simpa [mul_comm] using hb
  · intro a ha
    have hc := ha.2
    rw [hInv] at hc
    exact hpure _ hc

end QuantumFormalizations.CRSS

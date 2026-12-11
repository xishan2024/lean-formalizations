module

public import QuantumFormalizations.HammingBound.CriticalRatioPolynomial

@[expose] public section

/-! Critical-length Lloyd bound (S100)-(S101), and the separation decrement. -/
namespace QuantumFormalizations.HammingBound

theorem krawtchoukAt_succ_length (k n s : ℕ) (h : s ≤ n) (a : ℤ) :
    krawtchoukAt k (n+1) s a =
      krawtchoukAt k n s a+((k:ℤ)+1)*krawtchoukAt k n s (a-1) := by
  unfold krawtchoukAt
  rw [lloydAt_succ_length k n s h, lloydAt_succ_length k n s h]
  ring

def criticalDenEight (k t x : ℕ) : ℤ :=
  32*((k:ℤ)+1)*(t:ℤ)-9*((k:ℤ)+2)*(x:ℤ)

theorem criticalDenEight_gt (k t x : ℕ) (hk : 14 ≤ k) (ht : 2 ≤ t)
    (hx : x ≤ 2*t-2) :
    8*((k:ℤ)+2)*(t:ℤ) < criticalDenEight k t x := by
  have hxr : (x:ℤ) ≤ 2*(t:ℤ)-2 := by omega
  have h₁ : 0 ≤ 9*((k:ℤ)+2)*(2*(t:ℤ)-2-(x:ℤ)) :=
    mul_nonneg (by positivity) (by omega)
  have h₂ : 0 ≤ (6*((k:ℤ)+2)-32)*(t:ℤ) := mul_nonneg (by omega) (by omega)
  unfold criticalDenEight
  nlinarith

theorem critical_lloyd_ratio (k t x : ℕ) (hk : 14 ≤ k) (ht : 2 ≤ t)
    (hx : x ≤ 2*t-2) :
    0 < lloydAt k (4*t+1) (x+1) (t:ℤ) ∧
      0 < krawtchoukAt k (4*t-1) x ((t:ℤ)-1) ∧
      criticalDenEight k t x*krawtchoukAt k (4*t-1) x ((t:ℤ)-1) ≤
        8*(t:ℤ)*lloydAt k (4*t+1) (x+1) (t:ℤ) := by
  let P := krawtchoukAt k (4*t-1) x (t:ℤ)
  let M := krawtchoukAt k (4*t-1) x ((t:ℤ)-1)
  let L := lloydAt k (4*t+1) (x+1) (t:ℤ)
  obtain ⟨hP,hE⟩ := critical_kraw_bound k t x t hk ht hx le_rfl
  change 0 < P at hP
  change criticalE ((k:ℤ)+2) (t:ℤ) (x:ℤ) (t:ℤ)*M ≤ 8*(t:ℤ)*(t:ℤ)*P at hE
  have hM : 0 < M := by
    have h := (critical_kraw_bound k t x (t-1) hk ht hx (by omega)).1
    rw [Nat.cast_sub (by omega : 1 ≤ t)] at h
    exact h
  have hL : L = P+((k:ℤ)+1)*M := by
    dsimp [L,P,M]
    rw [lloydAt_shift,show 4*t=4*t-1+1 by omega,krawtchoukAt_succ_length k (4*t-1) x (by omega)]
    simp only [Nat.add_sub_cancel]
  have hLpos : 0 < L := by
    rw [hL]; exact add_pos_of_pos_of_nonneg hP (mul_nonneg (by omega) hM.le)
  refine ⟨hLpos,hM,?_⟩
  change criticalDenEight k t x*M ≤ 8*(t:ℤ)*L
  apply le_of_mul_le_mul_left _ (by omega : 0 < (t:ℤ))
  rw [hL]
  unfold criticalE at hE
  unfold criticalDenEight
  nlinarith only [hE]

theorem critical_lloyd_separation_step (k t x : ℕ) (ht : 2 ≤ t)
    (hx : x ≤ 2*t-2) :
    lloydAt k (4*t+1) (x+2) (t:ℤ) =
      lloydAt k (4*t+1) (x+1) (t:ℤ) -
        ((k:ℤ)+2)*krawtchoukAt k (4*t-1) x ((t:ℤ)-1) := by
  rw [show x+2=(x+1)+1 by omega,lloydAt_shift,lloydAt_shift,show 4*t=4*t-1+1 by omega]
  have hh := krawtchoukAt_separation_diff k (4*t-1) x (by omega) (t:ℤ)
  simp only [Nat.add_sub_cancel]
  linarith only [hh]

#print axioms QuantumFormalizations.HammingBound.critical_lloyd_ratio
#print axioms QuantumFormalizations.HammingBound.critical_lloyd_separation_step
end QuantumFormalizations.HammingBound

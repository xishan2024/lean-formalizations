module

public import QuantumFormalizations.HammingBound.DegreeRecurrence

@[expose] public section

/-! High-alphabet Krawtchouk positivity by the three-term recurrence.
This gives the positivity range needed in S2 without eigenvalue bounds. -/
namespace QuantumFormalizations.HammingBound

theorem shellResponse_neg (k : ℕ) (xs : List Bool) (a : ℤ) (h : a < 0) :
    shellResponse k xs a = 0 := by
  induction xs generalizing a with
  | nil => simp [shellResponse_nil, ne_of_lt h]
  | cons b xs ih =>
    rw [shellResponse_cons, ih _ h, ih _ (by omega)]
    ring

theorem shellResponse_zero (k : ℕ) (xs : List Bool) :
    shellResponse k xs 0 = 1 := by
  induction xs with
  | nil => simp [shellResponse_nil]
  | cons b xs ih =>
    rw [shellResponse_cons, ih, shellResponse_neg _ _ _ (by omega)]
    ring

private theorem positive_coefficient (b N u t j : ℤ)
    (hb : 15 ≤ b) (ht : 1 ≤ t) (hn : 4*t ≤ N) (hu : u ≤ 2*t-1) (hj : j ≤ t) :
    b*j ≤ 2*(b*N-(b+1)*u-(b-1)*(j-1)-2*(N-j+2)) := by
  have hp₁ : 0 ≤ (2*b-4)*(N-4*t) := mul_nonneg (by linarith) (by omega)
  have hp₂ : 0 ≤ (2*b+2)*(2*t-1-u) := mul_nonneg (by linarith) (by omega)
  have hp₃ : 0 ≤ (3*b-6)*(t-j) := mul_nonneg (by linarith) (by omega)
  have hp₄ : 0 ≤ (b-14)*t := mul_nonneg (by omega) (by omega)
  nlinarith

/-- Positivity and a denominator-free consecutive-shell bound, simultaneously
for all degrees up through t. The inequality holds at degree zero using the
negative-radius convention. -/
theorem krawtchoukAt_high_pos_bound (k n s t j : ℕ)
    (hk : 14 ≤ k) (ht : 1 ≤ t) (hn : 4*t ≤ n) (hs : s ≤ 2*t-1) (hj : j ≤ t) :
    0 < krawtchoukAt k n s (j:ℤ) ∧
      ((k:ℤ)+1)*krawtchoukAt k n s ((j:ℤ)-1) ≤ 2*krawtchoukAt k n s (j:ℤ) := by
  have hsn : s ≤ n := by omega
  have htk : (1:ℤ) ≤ (t:ℤ) := by omega
  have hnk : 4*(t:ℤ) ≤ (n:ℤ) := by omega
  have hsk : (s:ℤ) ≤ 2*(t:ℤ)-1 := by omega
  have hbk : 15 ≤ (k:ℤ)+1 := by omega
  induction j with
  | zero =>
    change 0 < shellResponse k (distanceMask n s) 0 ∧
      ((k:ℤ)+1)*shellResponse k (distanceMask n s) (0-1) ≤
        2*shellResponse k (distanceMask n s) 0
    rw [shellResponse_zero, shellResponse_neg _ _ _ (by omega)]
    norm_num
  | succ j ih =>
    obtain ⟨hp,hpb⟩ := ih (by omega)
    let b : ℤ := (k:ℤ)+1
    let p := krawtchoukAt k n s (j:ℤ)
    let pprev := krawtchoukAt k n s ((j:ℤ)-1)
    let pnext := krawtchoukAt k n s ((j:ℤ)+1)
    let A := b*(n:ℤ)-(b+1)*(s:ℤ)-(b-1)*(j:ℤ)
    let N := (n:ℤ)-(j:ℤ)+1
    change b*pprev ≤ 2*p at hpb
    change 0 < p at hp
    have hrec : ((j:ℤ)+1)*pnext = A*p - b*N*pprev := by
      have h := krawtchoukAt_degree k n s hsn (j:ℤ)
      dsimp [A,b,N,p,pnext,pprev] at *
      convert h using 1 <;> ring
    have hN : 0 ≤ N := by dsimp [N]; omega
    have hstep : 2*((j:ℤ)+1)*pnext ≥ b*((j:ℤ)+1)*p := by
      have h1 := mul_le_mul_of_nonneg_left hpb hN
      have h2 := positive_coefficient b (n:ℤ) (s:ℤ) (t:ℤ) ((j:ℤ)+1)
        hbk htk hnk hsk (by omega)
      have h3 := mul_le_mul_of_nonneg_right h2 hp.le
      dsimp [A,N] at *
      nlinarith only [hrec,h1,h3]
    have hcancel : b*p ≤ 2*pnext := by
      apply le_of_mul_le_mul_left _ (by omega : 0 < (j:ℤ)+1)
      nlinarith only [hstep]
    have hpos : 0 < pnext := by
      have hbp : 0 < b*p := mul_pos (by dsimp [b]; omega) hp
      linarith
    push_cast
    rw [show (j:ℤ)+1-1 = (j:ℤ) by omega]
    exact ⟨hpos,hcancel⟩

#print axioms QuantumFormalizations.HammingBound.krawtchoukAt_high_pos_bound
end QuantumFormalizations.HammingBound

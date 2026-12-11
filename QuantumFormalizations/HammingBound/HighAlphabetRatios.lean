module

public import QuantumFormalizations.HammingBound.HighAlphabetPositive

@[expose] public section

/-! Monotonicity in separation of the consecutive-degree quotient.
This replaces the Christoffel–Darboux differentiation step (S52)
by a discrete comparison at the integer separations used in S2. -/
namespace QuantumFormalizations.HammingBound

theorem krawtchoukAt_ratio_cross (k n s u t j : ℕ)
    (hk : 14 ≤ k) (ht : 1 ≤ t) (hn : 4*t ≤ n)
    (hsu : s ≤ u) (hu : u ≤ 2*t-1) (hj : j ≤ t) :
    krawtchoukAt k n s ((j:ℤ)-1) * krawtchoukAt k n u (j:ℤ) ≤
      krawtchoukAt k n u ((j:ℤ)-1) * krawtchoukAt k n s (j:ℤ) := by
  have hs : s ≤ 2*t-1 := hsu.trans hu
  induction j with
  | zero =>
    change shellResponse k (distanceMask n s) (0-1) * _ ≤
      shellResponse k (distanceMask n u) (0-1) * _
    rw [shellResponse_neg _ _ _ (by omega), shellResponse_neg _ _ _ (by omega)]
    simp
  | succ j ih =>
    have hjt : j ≤ t := by omega
    have hp := (krawtchoukAt_high_pos_bound k n s t j hk ht hn hs hjt).1
    have hq := (krawtchoukAt_high_pos_bound k n u t j hk ht hn hu hjt).1
    have hprev := ih hjt
    let p := krawtchoukAt k n s (j:ℤ)
    let q := krawtchoukAt k n u (j:ℤ)
    let pp := krawtchoukAt k n s ((j:ℤ)-1)
    let qp := krawtchoukAt k n u ((j:ℤ)-1)
    let pn := krawtchoukAt k n s ((j:ℤ)+1)
    let qn := krawtchoukAt k n u ((j:ℤ)+1)
    let B := ((k:ℤ)+1)*((n:ℤ)-(j:ℤ)+1)
    let As := ((k:ℤ)+1)*(n:ℤ)-((k:ℤ)+2)*(s:ℤ)-(k:ℤ)*(j:ℤ)
    let Au := ((k:ℤ)+1)*(n:ℤ)-((k:ℤ)+2)*(u:ℤ)-(k:ℤ)*(j:ℤ)
    change 0 < p at hp
    change 0 < q at hq
    change pp*q ≤ qp*p at hprev
    have hrs : ((j:ℤ)+1)*pn = As*p-B*pp := krawtchoukAt_degree k n s (by omega) _
    have hru : ((j:ℤ)+1)*qn = Au*q-B*qp := krawtchoukAt_degree k n u (by omega) _
    have hA : 0 ≤ As-Au := by
      dsimp [As,Au]
      have hh : 0 ≤ ((k:ℤ)+2)*((u:ℤ)-(s:ℤ)) := mul_nonneg (by omega) (by omega)
      linarith
    have hB : 0 ≤ B := by dsimp [B]; exact mul_nonneg (by omega) (by omega)
    have h₁ : 0 ≤ (As-Au)*(p*q) := mul_nonneg hA (mul_nonneg hp.le hq.le)
    have h₂ : 0 ≤ B*(qp*p-pp*q) := mul_nonneg hB (by linarith)
    have hsum : 0 ≤ ((j:ℤ)+1)*(q*pn-p*qn) := by
      calc
        0 ≤ (As-Au)*(p*q)+B*(qp*p-pp*q) := add_nonneg h₁ h₂
        _ = ((j:ℤ)+1)*(q*pn-p*qn) := by
          calc
            _ = q*(As*p-B*pp)-p*(Au*q-B*qp) := by ring
            _ = _ := by rw [← hrs, ← hru]; ring
    have hnxt : p*qn ≤ q*pn := by
      have hh : 0 ≤ q*pn-p*qn := nonneg_of_mul_nonneg_right hsum (by omega)
      linarith
    push_cast
    rw [show (j:ℤ)+1-1=(j:ℤ) by omega]
    exact hnxt

theorem krawtchoukAt_zero_separation (k n j : ℕ) :
    krawtchoukAt k n 0 (j:ℤ) = (binomialWeight (k+1) n j:ℤ) := by
  cases j with
  | zero =>
    change shellResponse k (distanceMask n 0) 0 = (binomialWeight (k+1) n 0:ℤ)
    rw [shellResponse_zero]
    simp [binomialWeight]
  | succ j =>
    unfold krawtchoukAt
    rw [show ((j+1:ℕ):ℤ)-1 = (j:ℤ) by omega]
    exact aligned_weight_int k n j

/-- The honest S53 comparison, cleared of denominators. -/
theorem krawtchoukAt_ratio_lower (k n s t j : ℕ)
    (hk : 14 ≤ k) (ht : 1 ≤ t) (hn : 4*t ≤ n)
    (hs : s ≤ 2*t-1) (hj : j+1 ≤ t) :
    (((k:ℤ)+1)*((n-j:ℕ):ℤ)) * krawtchoukAt k n s (j:ℤ) ≥
      ((j:ℤ)+1)*krawtchoukAt k n s ((j:ℤ)+1) := by
  have h := krawtchoukAt_ratio_cross k n 0 s t (j+1) hk ht hn (Nat.zero_le _) hs hj
  rw [show ((j+1:ℕ):ℤ)-1 = (j:ℤ) by omega,
      krawtchoukAt_zero_separation, krawtchoukAt_zero_separation] at h
  have he : (binomialWeight (k+1) n (j+1):ℤ)*((j:ℤ)+1) =
      (binomialWeight (k+1) n j:ℤ)*((k:ℤ)+1)*((n-j:ℕ):ℤ) := by
    exact_mod_cast binomialWeight_succ_mul (k+1) n j
  have hp : 0 < (binomialWeight (k+1) n j:ℤ) := by
    have hh : 0 < binomialWeight (k+1) n j := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.pow_pos (by omega))
    exact_mod_cast hh
  simp only [Nat.cast_add, Nat.cast_one] at h ⊢
  apply le_of_mul_le_mul_left _ hp
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (j:ℤ)+1 by omega)
  nlinarith only [hh, congrArg (fun x : ℤ => x*krawtchoukAt k n s (j:ℤ)) he]

#print axioms QuantumFormalizations.HammingBound.krawtchoukAt_ratio_cross
#print axioms QuantumFormalizations.HammingBound.krawtchoukAt_ratio_lower
end QuantumFormalizations.HammingBound

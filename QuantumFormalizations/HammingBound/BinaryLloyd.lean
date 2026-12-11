module

public import QuantumFormalizations.HammingBound.LengthPropagation

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- Positivity and a uniform consecutive-degree estimate in the binary
Hamming code's quaternary Pauli error space. -/
theorem krawtchoukAt_binary_pos_bound (n s t j : ℕ)
    (ht : 1 ≤ t) (hn : 6*t-2 ≤ n) (hs : s ≤ 2*t-1) (hj : j ≤ t) :
    0 < krawtchoukAt 2 n s (j:ℤ) ∧
      4*krawtchoukAt 2 n s ((j:ℤ)-1) ≤ krawtchoukAt 2 n s (j:ℤ) := by
  have hsn : s ≤ n := by omega
  induction j with
  | zero =>
    change 0 < shellResponse 2 (distanceMask n s) 0 ∧
      4*shellResponse 2 (distanceMask n s) (0-1) ≤ shellResponse 2 (distanceMask n s) 0
    rw [shellResponse_zero, shellResponse_neg _ _ _ (by omega)]
    norm_num
  | succ j ih =>
    obtain ⟨hp,hbound⟩ := ih (by omega)
    let p := krawtchoukAt 2 n s (j:ℤ)
    let pprev := krawtchoukAt 2 n s ((j:ℤ)-1)
    let pnext := krawtchoukAt 2 n s ((j:ℤ)+1)
    let A := 3*(n:ℤ)-4*(s:ℤ)-2*(j:ℤ)
    let B := 3*((n:ℤ)-(j:ℤ)+1)
    change 0 < p at hp
    change 4*pprev ≤ p at hbound
    have hrec : ((j:ℤ)+1)*pnext = A*p - B*pprev := by
      simpa [p,pprev,pnext,A,B] using krawtchoukAt_degree 2 n s hsn (j:ℤ)
    have hB : 0 ≤ B := by dsimp [B]; omega
    have hcoef : 16*((j:ℤ)+1) ≤ 4*A-B := by dsimp [A,B]; omega
    have h1 := mul_le_mul_of_nonneg_left hbound hB
    have h2 := mul_le_mul_of_nonneg_right hcoef hp.le
    have hstep : 0 ≤ ((j:ℤ)+1)*(pnext - 4*p) := by
      nlinarith only [hrec,h1,h2]
    have hfinal : 4*p ≤ pnext := by
      have hh := nonneg_of_mul_nonneg_right hstep (by omega : 0 < (j:ℤ)+1)
      omega
    push_cast
    rw [show (j:ℤ)+1-1 = (j:ℤ) by omega]
    exact ⟨by omega,hfinal⟩

/-- Positivity of the shifted Lloyd response at every binary separation
used by the linear-programming polynomial. -/
theorem lloydAt_binary_pos (n s t : ℕ)
    (ht : 1 ≤ t) (hn : 6*t-1 ≤ n) (hs₁ : 1 ≤ s) (hs₂ : s ≤ 2*t) :
    0 < lloydAt 2 n s (t:ℤ) := by
  have h := (krawtchoukAt_binary_pos_bound (n-1) (s-1) t t ht (by omega) (by omega) le_rfl).1
  rw [show n = (n-1)+1 by omega, show s = (s-1)+1 by omega, lloydAt_shift]
  exact h

theorem krawtchoukAt_binary_ratio_cross (n s u t j : ℕ)
    (ht : 1 ≤ t) (hn : 6*t-2 ≤ n)
    (hsu : s ≤ u) (hu : u ≤ 2*t-1) (hj : j ≤ t) :
    krawtchoukAt 2 n s ((j:ℤ)-1) * krawtchoukAt 2 n u (j:ℤ) ≤
      krawtchoukAt 2 n u ((j:ℤ)-1) * krawtchoukAt 2 n s (j:ℤ) := by
  have hs : s ≤ 2*t-1 := hsu.trans hu
  induction j with
  | zero =>
    change shellResponse 2 (distanceMask n s) (0-1) * _ ≤
      shellResponse 2 (distanceMask n u) (0-1) * _
    rw [shellResponse_neg _ _ _ (by omega), shellResponse_neg _ _ _ (by omega)]
    simp
  | succ j ih =>
    have hjt : j ≤ t := by omega
    have hp := (krawtchoukAt_binary_pos_bound n s t j ht hn hs hjt).1
    have hq := (krawtchoukAt_binary_pos_bound n u t j ht hn hu hjt).1
    have hprev := ih hjt
    let p := krawtchoukAt 2 n s (j:ℤ)
    let q := krawtchoukAt 2 n u (j:ℤ)
    let pp := krawtchoukAt 2 n s ((j:ℤ)-1)
    let qp := krawtchoukAt 2 n u ((j:ℤ)-1)
    let pn := krawtchoukAt 2 n s ((j:ℤ)+1)
    let qn := krawtchoukAt 2 n u ((j:ℤ)+1)
    let B := 3*((n:ℤ)-(j:ℤ)+1)
    let As := 3*(n:ℤ)-4*(s:ℤ)-2*(j:ℤ)
    let Au := 3*(n:ℤ)-4*(u:ℤ)-2*(j:ℤ)
    change 0 < p at hp
    change 0 < q at hq
    change pp*q ≤ qp*p at hprev
    have hrs : ((j:ℤ)+1)*pn = As*p-B*pp := krawtchoukAt_degree 2 n s (by omega) _
    have hru : ((j:ℤ)+1)*qn = Au*q-B*qp := krawtchoukAt_degree 2 n u (by omega) _
    have hA : 0 ≤ As-Au := by
      dsimp [As,Au]
      have hh : 0 ≤ 4*((u:ℤ)-(s:ℤ)) := mul_nonneg (by omega) (by omega)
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

theorem krawtchoukAt_binary_ratio_lower (n s t j : ℕ)
    (ht : 1 ≤ t) (hn : 6*t-2 ≤ n)
    (hs : s ≤ 2*t-1) (hj : j+1 ≤ t) :
    (3*((n-j:ℕ):ℤ)) * krawtchoukAt 2 n s (j:ℤ) ≥
      ((j:ℤ)+1)*krawtchoukAt 2 n s ((j:ℤ)+1) := by
  have h := krawtchoukAt_binary_ratio_cross n 0 s t (j+1) ht hn (Nat.zero_le _) hs hj
  rw [show ((j+1:ℕ):ℤ)-1 = (j:ℤ) by omega,
      krawtchoukAt_zero_separation, krawtchoukAt_zero_separation] at h
  have he : (binomialWeight 3 n (j+1):ℤ)*((j:ℤ)+1) =
      (binomialWeight 3 n j:ℤ)*3*((n-j:ℕ):ℤ) := by
    exact_mod_cast binomialWeight_succ_mul 3 n j
  have hp : 0 < (binomialWeight 3 n j:ℤ) := by
    have hh : 0 < binomialWeight 3 n j := Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.pow_pos (by omega))
    exact_mod_cast hh
  simp only [Nat.cast_add, Nat.cast_one] at h ⊢
  apply le_of_mul_le_mul_left _ hp
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ (j:ℤ)+1 by omega)
  nlinarith only [hh, congrArg (fun x : ℤ => x*krawtchoukAt 2 n s (j:ℤ)) he]

#print axioms lloydAt_binary_pos
#print axioms krawtchoukAt_binary_ratio_lower
end QuantumFormalizations.HammingBound

module

public import QuantumFormalizations.HammingBound.JacobiActualBound

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- Length slack `L` equals `n-2t` in both forms of the parameter. -/
theorem jacobi_tail_parameter_general (b L r l : ℕ)
    (hb : 0<b) (hL : 0<L) (hl : 2*l≤r) :
    tailZeta b (L+r-1) l ≤ (r:ℝ)/((b:ℝ)*(2*(L:ℝ)+r)) := by
  have he : L+r-1-l+1 = L+r-l := by omega
  have hp : l ≤ L+r := by omega
  have hbR : (0:ℝ)<b := by exact_mod_cast hb
  have hLR : (0:ℝ)<L := by exact_mod_cast hL
  have hlR : 2*(l:ℝ)≤r := by exact_mod_cast hl
  have h : 0 < (L:ℝ)+r-l := by linarith
  unfold tailZeta
  rw [he, Nat.cast_sub hp, Nat.cast_add]
  apply (div_le_div_iff₀ (mul_pos hbR h)
    (mul_pos hbR (by positivity))).2
  have hh := mul_nonneg (sub_nonneg.mpr hlR)
    (show 0≤(b:ℝ)*((L:ℝ)+r) by positivity)
  nlinarith only [hh]

noncomputable def qutritJacobiZeta (n t s : ℕ) : ℝ :=
  ((2*t-s:ℕ):ℝ)/(8*(2*((n-2*t:ℕ):ℝ)+((2*t-s:ℕ):ℝ)))

/-- S201 for the actual qutrit intersection and actual balanced increment.
The one-sided qutrit load is bounded separately, as in the manuscript. -/
theorem qutrit_overlap_bound_jacobi (n t s : ℕ) (hn : 2*t+1≤n) (hs : s≤2*t) :
    let z := qutritJacobiZeta n t s
    let A := jacobiLocalA z (1+8*z)
    let B := jacobiLocalB z (1+8*z)
    (overlapAt 7 n s (t:ℤ) (t:ℤ):ℝ) ≤
      (A+B*(3/4*Real.sqrt (2*z)+(if s%2=1 then 2/(7*((s:ℝ)+1)) else 0)))*
        (balancedCoefficient 7 n s (t:ℤ) (t:ℤ):ℝ) := by
  let r := 2*t-s
  let L := n-2*t
  let N := L+r-1
  let z := qutritJacobiZeta n t s
  let X := jacobiBoundary 7 s z (1+8*z)
  have hL : 0<L := by dsimp [L]; omega
  have hLR : (0:ℝ)<L := by exact_mod_cast hL
  have hn' : N+s+1=n := by dsimp [N,L,r]; omega
  have hz : 0≤z := by dsimp [z,qutritJacobiZeta]; positivity
  have hz1 : z<1 := by
    change (r:ℝ)/(8*(2*(L:ℝ)+r))<1
    apply (div_lt_one (by positivity)).2
    have hr : (0:ℝ)≤r := by positivity
    linarith
  have hX : 0≤X := by unfold X jacobiBoundary jacobiLocalB; split <;> positivity
  have hB (c : ℕ) (hc : c≤min s r) :
      tailZeta 8 N (jacobiRadius s t c)≤z :=
    jacobi_tail_parameter_general 8 L r (jacobiRadius s t c) (by decide) hL
      (by unfold jacobiRadius; dsimp [r] at *; omega)
  have h := overlap_jacobi_actual_bound 7 N s t z (1+8*z) X (by decide) hs
    (by dsimp [N,r]; omega) hz hz1 (by positivity) hX (fun c hc => hB c hc)
    (fun c hc => by push_cast; linarith only [hB c hc])
    (by
      change X≤_+X
      apply le_add_of_nonneg_left
      split
      · unfold jacobiScale jacobiLocalB
        positivity
      · exact le_rfl)
  rw [hn'] at h
  have he : jacobiLocalA z (1+8*z)+3*jacobiScale z (1+8*z)+X =
      jacobiLocalA z (1+8*z)+jacobiLocalB z (1+8*z)*
        (3/4*Real.sqrt (2*z)+(if s%2=1 then 2/(7*((s:ℝ)+1)) else 0)) := by
    unfold X jacobiBoundary jacobiScale
    split <;> norm_num <;> ring
  rw [he] at h
  exact h

#print axioms QuantumFormalizations.HammingBound.qutrit_overlap_bound_jacobi
end QuantumFormalizations.HammingBound

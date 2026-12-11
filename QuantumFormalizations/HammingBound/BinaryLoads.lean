module

public import QuantumFormalizations.HammingBound.BinaryCharging

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- A denominator-cleared bound on a local quaternary volume ratio when
only twice its radius is controlled. -/
theorem binary_tailZeta_le (N a b : ℕ) (hab : 2*a≤b) (hb : b≤2*N) :
    tailZeta 3 N a ≤ (b:ℝ)/(3*(2*(N:ℝ)-(b:ℝ)+2)) := by
  have ha : a≤N := by omega
  have h₁ : 2*(a:ℝ)≤(b:ℝ) := by exact_mod_cast hab
  have h₂ : (b:ℝ)≤2*(N:ℝ) := by exact_mod_cast hb
  have h₃ : (a:ℝ)≤(N:ℝ) := by exact_mod_cast ha
  unfold tailZeta
  simp only [Nat.cast_ofNat,Nat.cast_add,Nat.cast_sub ha,Nat.cast_one]
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  have h := mul_nonneg (sub_nonneg.mpr h₁) (show 0 ≤ (N:ℝ)+1 by positivity)
  nlinarith only [h]

/-- Uniform critical-length tail estimates for the three classes of
node--edge loads in (S47), (S49), and (S54). -/
theorem binary_critical_tail_cert (t s : ℕ) (h : 2≤s) (hs : s+2≤2*t) :
    let N := 6*t-s-2
    let r := 2*t-s
    (∀ c : ℕ, c≤min s r → (s-c)%2=0 → tailZeta 3 N (t-c-(s-c)/2) ≤
        (r:ℝ)/(3*(8*(t:ℝ)+(r:ℝ)-2))) ∧
    (∀ c : ℕ, 1≤c → c≤min s r → (s-c)%2=1 →
        tailZeta 3 N (t-c-((s-c+1)/2)) ≤
        ((r:ℝ)-2)/(3*(8*(t:ℝ)+(r:ℝ)) )) ∧
    (s%2=1 → tailZeta 3 N (t-((s+1)/2)) ≤
        ((r:ℝ)-1)/(3*(8*(t:ℝ)+(r:ℝ)-1))) := by
  dsimp only
  let N := 6*t-s-2
  let r := 2*t-s
  have hNr : r≤2*N := by dsimp [r,N]; omega
  have h₂ : 2*(N:ℝ)-(r:ℝ)+2=8*(t:ℝ)+(r:ℝ)-2 := by
    have hh : N+2=4*t+r := by dsimp [N,r]; omega
    have hhR : (N:ℝ)+2=4*(t:ℝ)+(r:ℝ) := by exact_mod_cast hh
    linarith only [hhR]
  constructor
  · intro c hc hp
    -- Use this estimate on node parities; opposite parity can consume one less unit.
    have hh := binary_tailZeta_le N (t-c-(s-c)/2) r (by dsimp [r] at *; omega) hNr
    rwa [h₂] at hh
  constructor
  · intro c hc hc' hp
    have hr : 2≤r := by dsimp [r]; omega
    have hh := binary_tailZeta_le N (t-c-((s-c+1)/2)) (r-2) (by dsimp [r] at *; omega) (by omega)
    rw [Nat.cast_sub hr] at hh
    have hden : 2*(N:ℝ)-((r:ℝ)-2)+2=8*(t:ℝ)+(r:ℝ) := by linarith only [h₂]
    simpa only [Nat.cast_ofNat,hden] using hh
  · intro hp
    have hr : 1≤r := by dsimp [r]; omega
    have hh := binary_tailZeta_le N (t-((s+1)/2)) (r-1) (by dsimp [r] at *; omega) (by omega)
    rw [Nat.cast_sub hr] at hh
    have hden : 2*(N:ℝ)-((r:ℝ)-1)+2=8*(t:ℝ)+(r:ℝ)-1 := by linarith only [h₂]
    simpa only [Nat.cast_one,hden] using hh

#print axioms binary_critical_tail_cert
end QuantumFormalizations.HammingBound

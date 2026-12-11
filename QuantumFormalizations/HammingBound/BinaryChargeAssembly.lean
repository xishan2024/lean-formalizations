module

public import QuantumFormalizations.HammingBound.BinaryLoads

@[expose] public section

namespace QuantumFormalizations.HammingBound

noncomputable def binaryNodeTail (t s : ℝ) : ℝ :=
  (2*t-s)/(3*(10*t-s-2))

noncomputable def binaryEdgeTail (t s : ℝ) : ℝ :=
  (2*t-s-2)/(3*(10*t-s))

noncomputable def binaryLeftTail (t s : ℝ) : ℝ :=
  (2*t-s-1)/(3*(10*t-s-1))

noncomputable def binaryNodeLoad (t s : ℝ) : ℝ :=
  jacobiLocalA (binaryNodeTail t s) (1+3*binaryNodeTail t s)

noncomputable def binaryEdgeLoad (t s : ℝ) : ℝ :=
  jacobiLocalB (binaryEdgeTail t s) (1+3*binaryEdgeTail t s)*
    Real.sqrt (2*binaryNodeTail t s)

noncomputable def binaryLeftLoad (t s : ℝ) : ℝ :=
  jacobiLocalB (binaryLeftTail t s) (1+3*binaryLeftTail t s)/(s+1)

noncomputable def binaryCriticalLoad (t s : ℝ) : ℝ :=
  (18*t-5*s-1)^2/(8*t*(16*t-5*s-1))

/-- The two scalar bounds for internal and left nodes yield the exact
integer-valued node--edge certificate at the critical block length. -/
theorem binary_nodeEdge_of_load (t s : ℕ) (ht : 2≤t) (hs : 2≤s) (hst : s+2≤2*t)
    (hi : binaryNodeLoad t s+binaryEdgeLoad t s≤binaryCriticalLoad t s)
    (hl : s%2=1 → binaryNodeLoad t s+binaryEdgeLoad t s/2+binaryLeftLoad t s≤binaryCriticalLoad t s) :
    BinaryNodeEdge t s := by
  let N := 6*t-s-2
  let r := 2*t-s
  let T := (t:ℝ)
  let S := (s:ℝ)
  let η := binaryNodeTail T S
  let ηE := binaryEdgeTail T S
  let η0 := binaryLeftTail T S
  let H := if s%2=1 then binaryLeftLoad T S else 0
  have htR : 2≤T := by dsimp [T]; exact_mod_cast ht
  have hsR : 2≤S := by dsimp [S]; exact_mod_cast hs
  have hstR : S+2≤2*T := by dsimp [S,T]; exact_mod_cast hst
  have hηd : 0<3*(10*T-S-2) := by linarith
  have hEd : 0<3*(10*T-S) := by linarith
  have h0d : 0<3*(10*T-S-1) := by linarith
  have hη : 0≤η := by dsimp [η,binaryNodeTail]; exact div_nonneg (by linarith) hηd.le
  have hη1 : η<1 := by dsimp [η,binaryNodeTail]; apply (div_lt_iff₀ hηd).2; linarith
  have hE : 0≤ηE := by dsimp [ηE,binaryEdgeTail]; exact div_nonneg (by linarith) hEd.le
  have hE1 : ηE<1 := by dsimp [ηE,binaryEdgeTail]; apply (div_lt_iff₀ hEd).2; linarith
  have h0 : 0≤η0 := by dsimp [η0,binaryLeftTail]; exact div_nonneg (by linarith) h0d.le
  have h01 : η0<1 := by dsimp [η0,binaryLeftTail]; apply (div_lt_iff₀ h0d).2; linarith
  have hH : 0≤H := by
    dsimp [H]
    split
    · change 0≤jacobiLocalB η0 (1+3*η0)/(S+1)
      dsimp [jacobiLocalB]
      positivity
    · norm_num
  have hG : 0≤binaryEdgeLoad T S := by
    change 0≤jacobiLocalB ηE (1+3*ηE)*Real.sqrt (2*η)
    dsimp [jacobiLocalB]
    positivity
  have hr : (r:ℝ)=2*T-S := by
    dsimp [r,T,S]
    rw [Nat.cast_sub (by omega : s≤2*t)]
    push_cast
    ring
  obtain ⟨hnodes,hedges,hzeros⟩ := binary_critical_tail_cert t s hs hst
  have hnz : ∀ c : ℕ, c≤min s r → (s-c)%2=0 → tailZeta 3 N (t-c-(s-c)/2)≤η := by
    intro c hc hp
    have hh := hnodes c hc hp
    change _ ≤ (r:ℝ)/(3*(8*T+(r:ℝ)-2)) at hh
    rw [hr,show 8*T+(2*T-S)-2=10*T-S-2 by ring] at hh
    exact hh
  have hez : ∀ c : ℕ, 1≤c → c≤min s r → (s-c)%2=1 → tailZeta 3 N (t-c-((s-c+1)/2))≤ηE := by
    intro c hc hc' hp
    have hh := hedges c hc hc' hp
    change _ ≤ ((r:ℝ)-2)/(3*(8*T+(r:ℝ))) at hh
    rw [hr,show 8*T+(2*T-S)=10*T-S by ring] at hh
    exact hh
  have hzz : s%2=1 → tailZeta 3 N (t-((s+1)/2))≤η0 := by
    intro ho
    have hh := hzeros ho
    change _ ≤ ((r:ℝ)-1)/(3*(8*T+(r:ℝ)-1)) at hh
    rw [hr,show 8*T+(2*T-S)-1=10*T-S-1 by ring] at hh
    exact hh
  have hleft : s%2=1 → jacobiLocalB η0 (1+3*η0)/((s:ℝ)+1) ≤ H := by
    intro ho
    dsimp [H]
    rw [if_pos ho]
    exact le_rfl
  have hload : binaryNodeLoad T S+binaryEdgeLoad T S/2+H≤binaryCriticalLoad T S := by
    dsimp [H]
    split
    · exact hl (by assumption)
    · linarith only [hi,hG]
  have hmain := binary_actual_charge N s t η ηE η0 H (binaryCriticalLoad T S)
    (by omega) (by dsimp [N]; omega) hη hη1 hE hE1 h0 h01 hH hnz hez hzz hleft hi hload
  rw [show N+s+1=6*t-1 by dsimp [N]; omega] at hmain
  have hden : 0<8*T*(16*T-5*S-1) := by apply mul_pos <;> linarith
  unfold binaryCriticalLoad at hmain
  have hM :
      (overlapAt 2 (6*t-1) s (t:ℤ) (t:ℤ):ℝ)*(8*T*(16*T-5*S-1))≤
      (18*T-5*S-1)^2*(balancedCoefficient 2 (6*t-1) s (t:ℤ) (t:ℤ):ℝ) := by
    have h := mul_le_mul_of_nonneg_right hmain hden.le
    rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hden.ne'] at h
    exact h
  unfold BinaryNodeEdge
  dsimp only
  have hx :
      (4*T)*(2*(18*T-5*S-1)-4*T)*(overlapAt 2 (6*t-1) s (t:ℤ) (t:ℤ):ℝ)≤
      (18*T-5*S-1)^2*(balancedCoefficient 2 (6*t-1) s (t:ℤ) (t:ℤ):ℝ) := by
    nlinarith only [hM]
  dsimp [T,S] at hx
  exact_mod_cast hx

#print axioms binary_nodeEdge_of_load
end QuantumFormalizations.HammingBound

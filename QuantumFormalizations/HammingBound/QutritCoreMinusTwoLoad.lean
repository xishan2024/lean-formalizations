module

public import QuantumFormalizations.HammingBound.QutritCoreCompleteIncrements
public import QuantumFormalizations.HammingBound.QutritCoreBaseNormalize

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

noncomputable def qutritPhysicalMinusTwo (n s t c : ℝ) : ℝ :=
  let l := (2*t-s-c)/2
  let N := n-s-1
  (-(2/9)*(s-c)^2*(n-s)*(n-s+1))/((l+1)*(N-l+1))

theorem qutrit_core_node_weight_nonneg (n s t c : ℕ) :
    0≤qutritCoreNodeWeight n s t c := by
  unfold qutritCoreNodeWeight coreParityWeight typeWeight
  positivity

private theorem qutrit_core_minus_two_load_term (n s t c : ℕ)
    (hn : 2*t+2≤n) (hs : 2≤s) (hst : s≤2*t)
    (hc : c ∈ coreNodeIndices s (2*t-s)) :
    let l := (2*t-s-c)/2
    let N := n-s-1
    (-(s:ℝ)*((s:ℝ)-1)/9)*
      (2*((s:ℝ)-c)^2*((N:ℝ)+1)*((N:ℝ)+2) /
        ((s:ℝ)*((s:ℝ)-1)*((l:ℝ)+1)*((N:ℝ)-l+1))) =
      qutritPhysicalMinusTwo n s t c := by
  dsimp only
  let r := 2*t-s
  let N := n-s-1
  let l := (r-c)/2
  have hmem : c≤s ∧ c≤r ∧ (s-c)%2=0 := by
    simp only [coreNodeIndices,Finset.mem_filter,Finset.mem_range] at hc
    dsimp [r]
    omega
  obtain ⟨hcs,hcr,hpar⟩ := hmem
  have hl : 2*l+c=r := by dsimp [l,r] at *; omega
  have hlZ : 2*(l:ℝ)+(c:ℝ)=(r:ℝ) := by exact_mod_cast hl
  have hrZ : (r:ℝ)=2*(t:ℝ)-s := by dsimp [r]; push_cast [Nat.cast_sub hst]; rfl
  have hld : (2*(t:ℝ)-s-c)/2=(l:ℝ) := by linarith only [hlZ,hrZ]
  have hNd : (N:ℝ)=(n:ℝ)-s-1 := by
    dsimp [N]
    push_cast [Nat.cast_sub (show s≤n by omega),Nat.cast_sub (show 1≤n-s by omega)]
    rfl
  have hsR : (2:ℝ)≤s := by exact_mod_cast hs
  have hS0 : (s:ℝ)≠0 := by linarith
  have hS1 : (s:ℝ)-1≠0 := by linarith
  have hL : (l:ℝ)+1≠0 := by positivity
  have hlN : (l:ℝ)≤N := by exact_mod_cast (show l≤N by dsimp [l,r,N]; omega)
  have hN : (N:ℝ)-l+1≠0 := by linarith
  unfold qutritPhysicalMinusTwo
  dsimp only
  rw [hld,←hNd]
  change (-(s:ℝ)*((s:ℝ)-1)/9)*
      (2*((s:ℝ)-c)^2*((N:ℝ)+1)*((N:ℝ)+2) /
        ((s:ℝ)*((s:ℝ)-1)*((l:ℝ)+1)*((N:ℝ)-l+1))) = _
  rw [show (n:ℝ)-s=(N:ℝ)+1 by linarith only [hNd]]
  field_simp [hS0,hS1,hL,hN]
  <;> ring

/-- The s−2 increment contributes the physical node load, up to its
nonpositive extra endpoint term. -/
theorem qutrit_core_minus_two_load (n s t : ℕ) (hn : 2*t+2≤n)
    (hs : 2≤s) (hst : s≤2*t) :
    (-(s:ℝ)*((s:ℝ)-1)/9)*(balancedCoefficient 7 n (s-2) (t:ℤ) (t:ℤ):ℝ) ≤
      ∑ c ∈ coreNodeIndices s (2*t-s), qutritCoreNodeWeight n s t c*qutritPhysicalMinusTwo n s t c := by
  rw [qutrit_increment_minus_two_ratio n s t hn hs hst]
  let r := 2*t-s
  let N := n-s-1
  let a := -(s:ℝ)*((s:ℝ)-1)/9
  let f (c : ℕ) :=
    let l := (r-c)/2
    (2*((s:ℝ)-c)^2*((N:ℝ)+1)*((N:ℝ)+2) /
      ((s:ℝ)*((s:ℝ)-1)*((l:ℝ)+1)*((N:ℝ)-l+1))) * qutritCoreNodeWeight n s t c
  let extra := if r+4≤s then (coreParityWeight (s-2) (N+2) (r+2) 0:ℝ) else 0
  change a*((∑ c ∈ (coreNodeIndices s r).filter (fun c => c≤s-2), f c)+extra) ≤ _
  have ha : a≤0 := by
    dsimp [a]
    have h1 : (1:ℝ)≤s := by exact_mod_cast (show 1≤s by omega)
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by simp) (by linarith)) (by norm_num)
  have he : 0≤extra := by
    dsimp [extra]
    split_ifs
    · unfold coreParityWeight typeWeight
      positivity
    · rfl
  refine (mul_le_mul_of_nonpos_left (le_add_of_nonneg_right he) ha).trans (le_of_eq ?_)
  rw [Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases h : c≤s-2
  · rw [if_pos h]
    dsimp only [f]
    rw [←mul_assoc, qutrit_core_minus_two_load_term n s t c hn hs hst hc,mul_comm]
  · rw [if_neg h,mul_zero]
    have hcS : c=s := by
      simp only [coreNodeIndices,Finset.mem_filter,Finset.mem_range] at hc
      omega
    rw [hcS]
    simp [qutritPhysicalMinusTwo]

#print axioms qutrit_core_minus_two_load
end QuantumFormalizations.HammingBound

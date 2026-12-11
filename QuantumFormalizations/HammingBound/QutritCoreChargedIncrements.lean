module

public import QuantumFormalizations.HammingBound.QutritCoreSupportCharge

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

noncomputable def qutritIncidentLoad (E : Finset ℕ) (P : ℕ → ℝ) (c : ℕ) : ℝ :=
  (if 0<c ∧ c-1∈E then P (c-1) else 0)+(if c+1∈E then P (c+1) else 0)

private theorem qutrit_sum_charge_products (n s t : ℕ) (hn : 2*t+2≤n)
    (hr : 1≤2*t-s) (X P : ℕ → ℝ)
    (hP : ∀ e∈coreCommonEdgeIndices s (2*t-s),
      X e*qutritPhysicalEdgeZ n s t e=P e) :
    let E := coreCommonEdgeIndices s (2*t-s)
    (∑ e ∈ E, X e*qutritCoreEdgeWeight n s t e) =
      ∑ c ∈ coreNodeIndices s (2*t-s), qutritCoreNodeWeight n s t c*qutritIncidentLoad E P c := by
  dsimp only
  rw [qutrit_sum_charge_physical n s t hn hr X]
  apply Finset.sum_congr rfl
  intro c hc
  congr 1
  unfold qutritIncidentLoad
  congr 1
  · split_ifs with h
    · exact hP (c-1) h.2
    · rfl
  · split_ifs with h
    · exact hP (c+1) h
    · rfl

private theorem qutrit_physical_edge_data (n s t e : ℕ)
    (hn : 2*t+2≤n) (hr : 1≤2*t-s)
    (he : e ∈ coreCommonEdgeIndices s (2*t-s)) :
    let ρ := (2*t-s-e-1)/2
    (2*(t:ℝ)-s-e-1)/2=(ρ:ℝ) ∧
    (0:ℝ)<s ∧ (0:ℝ)<(n:ℝ)-s-1 ∧ (0:ℝ)<(s:ℝ)-e+1 ∧
    0<qutritPhysicalEdgeDen n s t e := by
  dsimp only
  let r := 2*t-s
  let N := n-s-1
  let ρ := (r-e-1)/2
  have hs : s≤2*t := by omega
  have he' : e≤s ∧ e≤r-1 ∧ (s-e)%2=1 := by
    simp only [coreCommonEdgeIndices,Finset.mem_filter,Finset.mem_range] at he
    dsimp [r]
    omega
  obtain ⟨hes,her,hodd⟩ := he'
  have hp : 2*ρ+e+1=r := by dsimp [ρ,r] at *; omega
  have hpR : 2*(ρ:ℝ)+(e:ℝ)+1=(r:ℝ) := by exact_mod_cast hp
  have hrR : (r:ℝ)=2*(t:ℝ)-s := by dsimp [r]; push_cast [Nat.cast_sub hs]; rfl
  have hNR : (N:ℝ)=(n:ℝ)-s-1 := by
    dsimp [N]
    push_cast [Nat.cast_sub (show s≤n by omega),Nat.cast_sub (show 1≤n-s by omega)]
    rfl
  have hρR : (2*(t:ℝ)-s-e-1)/2=(ρ:ℝ) := by linarith only [hpR,hrR]
  have ha : 0<(s:ℝ)-e+1 := by
    have : (e:ℝ)≤s := by exact_mod_cast hes
    linarith
  have hN : (0:ℝ)<(n:ℝ)-s-1 := by
    rw [←hNR]
    exact_mod_cast (show 0<N by dsimp [N]; omega)
  have hν : 0≤(N:ℝ)-ρ := by
    apply sub_nonneg.mpr
    exact_mod_cast (show ρ≤N by dsimp [ρ,N,r]; omega)
  refine ⟨hρR,?_,hN,ha,?_⟩
  · exact_mod_cast (show 0<s by omega)
  · unfold qutritPhysicalEdgeDen
    dsimp only
    rw [hρR,←hNR]
    positivity

/-- I_(s−1) is now a sum of actual node loads plus its single exceptional endpoint. -/
theorem qutrit_increment_minus_one_charged (n s t : ℕ) (hn : 2*t+2≤n)
    (hs : 1≤s) (hr : 1≤2*t-s) :
    let r := 2*t-s
    let N := n-s-1
    let E := coreCommonEdgeIndices s r
    (balancedCoefficient 7 n (s-1) (t:ℤ) (t:ℤ):ℝ) =
      (∑ c ∈ coreNodeIndices s r, qutritCoreNodeWeight n s t c *
        qutritIncidentLoad E (fun e => qutritPhysicalPMinus n s t e) c) +
      if r+2≤s then (coreParityWeight (s-1) (N+1) (r+1) 0:ℝ) else 0 := by
  dsimp only
  rw [qutrit_increment_minus_one_ratio n s t (by omega) hs hr]
  congr 1
  apply qutrit_sum_charge_products n s t hn hr
  intro e he
  obtain ⟨hρ,hsR,hN,ha,hD⟩ := qutrit_physical_edge_data n s t e hn hr he
  have hh := qutrit_core_mult_minus_charge_product n s t e hsR.ne'
      (by rw [hρ]; positivity) hD.ne'
  dsimp only at hh
  rw [hρ] at hh
  have hNR : (n:ℝ)-s=((n-s-1:ℕ):ℝ)+1 := by
    push_cast [Nat.cast_sub (show s≤n by omega),Nat.cast_sub (show 1≤n-s by omega)]
    ring
  rw [hNR] at hh
  exact hh

/-- I_(s+1) is now a sum of actual node loads plus its single exceptional endpoint. -/
theorem qutrit_increment_plus_one_charged (n s t : ℕ) (hn : 2*t+2≤n)
    (hs : 1≤s) (hr : 1≤2*t-s) :
    let r := 2*t-s
    let N := n-s-1
    let E := coreCommonEdgeIndices s r
    (balancedCoefficient 7 n (s+1) (t:ℤ) (t:ℤ):ℝ) =
      (∑ c ∈ coreNodeIndices s r, qutritCoreNodeWeight n s t c *
        qutritIncidentLoad E (fun e => qutritPhysicalPPlus n s t e) c) +
      if s+2≤r then (coreParityWeight (s+1) (N-1) (s+1) ((r-s-2)/2):ℝ) else 0 := by
  dsimp only
  rw [qutrit_increment_plus_one_ratio n s t hn hs hr]
  congr 1
  apply qutrit_sum_charge_products n s t hn hr
  intro e he
  obtain ⟨hρ,hsR,hN,ha,hD⟩ := qutrit_physical_edge_data n s t e hn hr he
  have hh := qutrit_core_mult_plus_charge_product n s t e hN.ne' ha.ne' hD.ne'
  dsimp only at hh
  rw [hρ] at hh
  have hNR : (n:ℝ)-s-1=((n-s-1:ℕ):ℝ) := by
    push_cast [Nat.cast_sub (show s≤n by omega),Nat.cast_sub (show 1≤n-s by omega)]
    rfl
  rw [hNR] at hh
  exact hh

#print axioms qutrit_increment_minus_one_charged
#print axioms qutrit_increment_plus_one_charged
end QuantumFormalizations.HammingBound

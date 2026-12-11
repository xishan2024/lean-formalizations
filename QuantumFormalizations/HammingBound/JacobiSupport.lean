module

public import QuantumFormalizations.HammingBound.JacobiParameters

@[expose] public section

/-! Identify the real-valued local summands of the actual intersection
and discard types whose separated coordinates already exceed the budget. -/
namespace QuantumFormalizations.HammingBound

open scoped BigOperators

noncomputable def localContribution (k N s t c : ℕ) : ℝ :=
  (s.choose c:ℝ)*(k:ℝ)^c*localOverlapInner k N (s-c) c t

theorem localOverlapInner_zero (k N m c t : ℕ) (ht : t<c+(m+1)/2) :
    localOverlapInner k N m c t = 0 := by
  unfold localOverlapInner
  apply Finset.sum_eq_zero
  intro p hp
  have hp' : p≤m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  have hn : min ((t:ℤ)-c-p) ((t:ℤ)-c-(m-p:ℕ))<0 := by
    rw [lt_iff_not_ge]
    rintro h
    have h1 := (le_min_iff.mp h).1
    have h2 := (le_min_iff.mp h).2
    omega
  rw [alignedVolume_neg _ _ _ hn]
  simp

theorem overlapAt_localContribution (k N s t : ℕ) :
    (overlapAt k (N+s+1) s (t:ℤ) (t:ℤ):ℝ) =
      ∑ c ∈ Finset.range (min s (2*t-s)+1), localContribution k N s t c := by
  have h := overlapAt_localTypes k (N+s+1) s (t:ℤ) (t:ℤ)
  rw [show N+s+1-s=N+1 by omega] at h
  have hcast := congrArg (fun x : ℤ => (x:ℝ)) h
  push_cast at hcast
  change (overlapAt k (N+s+1) s (t:ℤ) (t:ℤ):ℝ) =
    ∑ c ∈ Finset.range (s+1), localContribution k N s t c at hcast
  rw [hcast]
  symm
  apply Finset.sum_subset
  · apply Finset.range_mono
    exact Nat.succ_le_succ (min_le_left _ _)
  · intro c hc hout
    have hcs : c≤s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    simp only [Finset.mem_range,not_lt] at hout
    have hsmall : t<c+(s-c+1)/2 := by omega
    unfold localContribution
    rw [localOverlapInner_zero _ _ _ _ _ hsmall,mul_zero]

theorem balancedCoefficient_nodes_support (k N s t : ℕ) :
    balancedCoefficient k (N+s+1) s (t:ℤ) (t:ℤ) =
      ∑ c ∈ Finset.range (min s (2*t-s)+1), balancedNode k (N+s+1) s t c := by
  rw [balancedCoefficient_nodes]
  symm
  apply Finset.sum_subset
  · apply Finset.range_mono
    exact Nat.succ_le_succ (min_le_left _ _)
  · intro c hc hout
    have hcs : c≤s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
    simp only [Finset.mem_range,not_lt] at hout
    unfold balancedNode
    rw [if_neg]
    rintro ⟨hpar, hbudget⟩
    omega

/-- At zero remaining radius the actual local count reduces to the central
binomial multiplicity, with exactly two choices in the odd case. -/
theorem localOverlapInner_terminal (k N m c : ℕ) :
    localOverlapInner k N m c (c+(m+1)/2) =
      (m.choose (m/2):ℝ)*imbalanceSum 0 m := by
  unfold localOverlapInner imbalanceSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hp' : p≤m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [budget_imbalance m c _ p hp' (by omega)]
  have he : c+(m+1)/2-c-(m+1)/2=0 := by omega
  rw [he]
  simp only [Nat.cast_zero,zero_sub]
  by_cases h : imbalanceDepth m p=0
  · have hm : min p (m-p)=m/2 := by
      have hmin : min p (m-p)≤m/2 := by
        simp only [min_def]
        split <;> omega
      unfold imbalanceDepth at h
      omega
    have hc : m.choose p=m.choose (m/2) := by
      by_cases hh : p≤m-p
      · rw [min_eq_left hh] at hm
        rw [hm]
      · rw [min_eq_right (by omega : m-p≤p)] at hm
        rw [← hm, Nat.choose_symm hp']
    rw [h]
    simp [alignedVolume_zero,hc]
  · rw [alignedVolume_neg _ _ _ (by exact neg_neg_of_pos (by exact_mod_cast Nat.pos_of_ne_zero h))]
    simp [zero_pow h]

theorem localOverlapInner_terminal_even (k N m c : ℕ) :
    localOverlapInner k N (2*m) c (c+m) = ((2*m).choose m:ℝ) := by
  have h := localOverlapInner_terminal k N (2*m) c
  rw [show (2*m+1)/2=m by omega,show 2*m/2=m by omega] at h
  have hv := imbalanceSum_even_exact 0 m
  simp at hv
  simpa [hv] using h

theorem localOverlapInner_terminal_odd (k N m c : ℕ) :
    localOverlapInner k N (2*m+1) c (c+m+1) = 2*((2*m+1).choose m:ℝ) := by
  have h := localOverlapInner_terminal k N (2*m+1) c
  rw [show (2*m+1+1)/2=m+1 by omega,show (2*m+1)/2=m by omega] at h
  have hv := imbalanceSum_odd_exact 0 m
  simp at hv
  rw [hv, mul_comm ((2*m+1).choose m:ℝ) 2] at h
  simpa only [Nat.add_assoc] using h

/-- Actual terminal shell counts for separation `2*m+1` and radius `m+1`. -/
theorem terminal_overlap_exact (k N m : ℕ) :
    (overlapAt k (N+(2*m+1)+1) (2*m+1) (↑(m+1):ℤ) (↑(m+1):ℤ):ℝ) =
      2*((2*m+1).choose m:ℝ)+(2*m+1:ℕ)*(k:ℝ)*((2*m).choose m:ℝ) := by
  rw [overlapAt_localContribution, show min (2*m+1) (2*(m+1)-(2*m+1))=1 by omega]
  rw [show 1+1=2 by norm_num, Finset.sum_range_succ,Finset.sum_range_one]
  unfold localContribution
  rw [Nat.sub_zero, show 2*m+1-1=2*m by omega]
  have he := localOverlapInner_terminal_even k N m 1
  have ho := localOverlapInner_terminal_odd k N m 0
  simp only [zero_add] at ho
  rw [ho,show m+1=1+m by omega]
  rw [he]
  push_cast
  simp only [Nat.choose_zero_right,Nat.choose_one_right,pow_zero,pow_one,Nat.cast_one,one_mul]
  push_cast
  ring

theorem terminal_balanced_exact (k N m : ℕ) :
    (balancedCoefficient k (N+(2*m+1)+1) (2*m+1) (↑(m+1):ℤ) (↑(m+1):ℤ):ℝ) =
      (2*m+1:ℕ)*(k:ℝ)*((2*m).choose m:ℝ) := by
  rw [balancedCoefficient_nodes_support,show min (2*m+1) (2*(m+1)-(2*m+1))=1 by omega]
  rw [show 1+1=2 by norm_num,Finset.sum_range_succ,Finset.sum_range_one]
  unfold balancedNode
  simp only [Nat.sub_zero,show (2*m+1)%2≠0 by omega,false_and,if_false,zero_add]
  rw [show 2*m+1-1=2*m by omega,show 2*m/2=m by omega,show (2*m)%2=0 by omega]
  simp [binomialWeight,show m+1-1-m=0 by omega,show 1+m≤m+1 by omega]

/-- The first equality of (S138), on the actual intersection and increment. -/
theorem terminal_overlap_ratio_exact (k N m : ℕ) (hk : 0<k) :
    (overlapAt k (N+(2*m+1)+1) (2*m+1) (↑(m+1):ℤ) (↑(m+1):ℤ):ℝ) /
      (balancedCoefficient k (N+(2*m+1)+1) (2*m+1) (↑(m+1):ℤ) (↑(m+1):ℤ):ℝ) =
        1+2/((k:ℝ)*((m:ℝ)+1)) := by
  rw [terminal_overlap_exact,terminal_balanced_exact]
  have hchoose : (0:ℝ)<((2*m).choose m:ℝ) := by
    exact_mod_cast Nat.choose_pos (show m≤2*m by omega)
  have hkR : (0:ℝ)<k := by exact_mod_cast hk
  have hi : ((m:ℝ)+1)*((2*m+1).choose m:ℝ) =
      (2*(m:ℝ)+1)*((2*m).choose m:ℝ) := by exact_mod_cast central_odd_cast m
  push_cast
  have ha : 0<2*(m:ℝ)+1 := by positivity
  have hb : 0<(m:ℝ)+1 := by positivity
  field_simp [hkR.ne',hchoose.ne',ha.ne',hb.ne']
  linear_combination 2*hi

private theorem terminal_scalar_cleared (k t : ℝ) (hk : 14≤k) (ht : 2≤t) :
    let E := 32*(k+1)*t-18*(k+2)*(t-1)
    let q := 8*(k+2)*t
    q*(2*E-q)*(k*t+2) ≤ E^2*(k*t) := by
  dsimp
  let a := k-14
  let b := t-2
  have ha : 0≤a := sub_nonneg.mpr hk
  have hb : 0≤b := sub_nonneg.mpr ht
  let P := 36*a^3*b^3+432*a^3*b^2+1620*a^3*b+1800*a^3+
    1272*a^2*b^3+16096*a^2*b^2+63448*a^2*b+72688*a^2+
    14848*a*b^3+197376*a*b^2+820992*a*b+971264*a+
    57344*b^3+794624*b^2+3504128*b+4288512
  have hP : 0≤P := by dsimp [P]; positivity
  have he : (32*(k+1)*t-18*(k+2)*(t-1))^2*(k*t) -
      8*(k+2)*t*(2*(32*(k+1)*t-18*(k+2)*(t-1))-8*(k+2)*t)*(k*t+2) = P := by
    dsimp [P,a,b]
    ring
  nlinarith only [hP,he]

/-- At the last separation the actual ratio satisfies the cleared (S117).
No hypothesis about the Jacobi inequality at this separation is needed. -/
theorem overlapRatio_critical_terminal (k m : ℕ) (hk : 14≤k) (hm : 1≤m) :
    overlapRatio k (4*(m+1)+1) (2*m+2) (↑(m+1):ℤ) ≤
      overlapRatio k (4*(m+1)+1) (2*m+1) (↑(m+1):ℤ) := by
  apply overlapRatio_critical_sep_of_increment k (m+1) (2*m) hk (by omega) (by omega)
  let n := 4*(m+1)+1
  let C := overlapAt k n (2*m+1) (↑(m+1):ℤ) (↑(m+1):ℤ)
  let I := balancedCoefficient k n (2*m+1) (↑(m+1):ℤ) (↑(m+1):ℤ)
  let E := criticalDenEight k (m+1) (2*m)
  let q := 8*((k:ℤ)+2)*(↑(m+1):ℤ)
  change q*(2*E-q)*C≤E^2*I
  have hn : n=(2*m+3)+(2*m+1)+1 := by dsimp [n]; omega
  have hratio : (C:ℝ)/(I:ℝ)=1+2/((k:ℝ)*((m:ℝ)+1)) := by
    dsimp [C,I]
    rw [hn]
    exact terminal_overlap_ratio_exact k _ m (by omega)
  have hI : 0<(I:ℝ) := by
    dsimp [I]
    rw [hn, show (m:ℤ)+1=((m+1:ℕ):ℤ) by omega, terminal_balanced_exact]
    have hchoose : 0<((2*m).choose m:ℝ) := by
      exact_mod_cast Nat.choose_pos (show m≤2*m by omega)
    have hkR : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
    positivity
  have hkR : (14:ℝ)≤k := by exact_mod_cast hk
  have ht : (2:ℝ)≤(m:ℝ)+1 := by exact_mod_cast (show 2≤m+1 by omega)
  have htpos : 0<(k:ℝ)*((m:ℝ)+1) := by
    have hh : (0:ℝ)<k := by linarith
    positivity
  have hquot : (C:ℝ)*((k:ℝ)*((m:ℝ)+1)) =
      ((k:ℝ)*((m:ℝ)+1)+2)*(I:ℝ) := by
    have hform : (1:ℝ)+2/((k:ℝ)*((m:ℝ)+1)) =
        ((k:ℝ)*((m:ℝ)+1)+2)/((k:ℝ)*((m:ℝ)+1)) := by field_simp
    rw [hform] at hratio
    exact (div_eq_div_iff hI.ne' htpos.ne').mp hratio
  have hscalar : (q:ℝ)*(2*(E:ℝ)-(q:ℝ))*((k:ℝ)*((m:ℝ)+1)+2) ≤
      (E:ℝ)^2*((k:ℝ)*((m:ℝ)+1)) := by
    dsimp [q,E,criticalDenEight]
    push_cast
    have hh := terminal_scalar_cleared (k:ℝ) ((m:ℝ)+1) hkR ht
    dsimp only at hh
    nlinarith only [hh]
  have hmul := mul_le_mul_of_nonneg_right hscalar hI.le
  have hfinal : (q:ℝ)*(2*(E:ℝ)-(q:ℝ))*(C:ℝ)≤(E:ℝ)^2*(I:ℝ) := by
    apply le_of_mul_le_mul_right _ htpos
    calc
      _ = ((q:ℝ)*(2*(E:ℝ)-(q:ℝ)))*((C:ℝ)*((k:ℝ)*((m:ℝ)+1))) := by ring
      _ = ((q:ℝ)*(2*(E:ℝ)-(q:ℝ)))*(((k:ℝ)*((m:ℝ)+1)+2)*(I:ℝ)) := by rw [hquot]
      _ ≤ _ := by nlinarith only [hmul]
  exact_mod_cast hfinal

#print axioms QuantumFormalizations.HammingBound.overlapRatio_critical_terminal
#print axioms QuantumFormalizations.HammingBound.terminal_overlap_ratio_exact
#print axioms QuantumFormalizations.HammingBound.terminal_overlap_exact
#print axioms QuantumFormalizations.HammingBound.terminal_balanced_exact
#print axioms QuantumFormalizations.HammingBound.localOverlapInner_terminal
#print axioms QuantumFormalizations.HammingBound.overlapAt_localContribution
#print axioms QuantumFormalizations.HammingBound.balancedCoefficient_nodes_support
end QuantumFormalizations.HammingBound

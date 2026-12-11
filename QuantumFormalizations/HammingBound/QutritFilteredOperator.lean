module

public import QuantumFormalizations.HammingBound.JacobiHighBound

@[expose] public section

/-! Radial quadratic filter for the qutrit bridge. The polynomial
identities here are independent of how the radial vector is obtained. -/
namespace QuantumFormalizations.HammingBound

def qutritAdj (n : ℝ) (C : ℤ → ℝ) (s : ℤ) : ℝ :=
  (s:ℝ)*C (s-1)+7*(s:ℝ)*C s+8*(n-(s:ℝ))*C (s+1)

def qutritFilter (n t : ℝ) (i : ℝ) : ℝ :=
  (n-i)*(9*i+n+7*t-1)

noncomputable def qutritFiltered (n t : ℝ) (C : ℤ → ℝ) (s : ℤ) : ℝ :=
  (n*(9*n+7*t-1)*C s+(8*n+7*t-1)*qutritAdj n C s-
    qutritAdj n (qutritAdj n C) s)/9

theorem qutritAdj_squared (n : ℝ) (C : ℤ → ℝ) (s : ℤ) :
    qutritAdj n (qutritAdj n C) s =
      (s:ℝ)*((s:ℝ)-1)*C (s-2)+7*(s:ℝ)*(2*(s:ℝ)-1)*C (s-1)+
      (8*n*(2*(s:ℝ)+1)+33*(s:ℝ)^2)*C s+
      56*(n-s)*(2*(s:ℝ)+1)*C (s+1)+64*(n-s)*(n-s-1)*C (s+2) := by
  unfold qutritAdj
  push_cast
  rw [show s-1-1=s-2 by omega, show s-1+1=s by omega,
    show s+1-1=s by omega, show s+1+1=s+2 by omega]
  ring

theorem qutritFilter_nonneg (n t i : ℝ) (hn : 1≤n) (htr : 0≤t)
    (hi : 0 ≤ i) (hin : i ≤ n) : 0≤qutritFilter n t i := by
  unfold qutritFilter
  exact mul_nonneg (sub_nonneg.mpr hin) (by linarith)

theorem qutritFilter_eval (n t i : ℝ) :
    9*qutritFilter n t i = n*(9*n+7*t-1)+(8*n+7*t-1)*(8*n-9*i)-(8*n-9*i)^2 := by
  unfold qutritFilter
  ring

theorem qutritFiltered_far (n : ℝ) (t : ℕ) (C : ℤ → ℝ) (s : ℤ)
    (hC : ∀ j>2*(t:ℤ), C j=0) (hs : 2*(t:ℤ)+3≤s) :
    qutritFiltered n (t:ℝ) C s=0 := by
  unfold qutritFiltered
  rw [qutritAdj_squared]
  unfold qutritAdj
  rw [hC (s-2) (by omega),hC (s-1) (by omega),hC s (by omega),
    hC (s+1) (by omega),hC (s+2) (by omega)]
  ring

theorem qutritFiltered_terminal_two (n : ℝ) (t : ℕ) (C : ℤ → ℝ)
    (hC : ∀ j>2*(t:ℤ), C j=0) :
    qutritFiltered n (t:ℝ) C (2*(t:ℤ)+2) =
      -(2*(t:ℝ)+2)*(2*(t:ℝ)+1)*C (2*(t:ℤ))/9 := by
  unfold qutritFiltered
  rw [qutritAdj_squared]
  unfold qutritAdj
  rw [show 2*(t:ℤ)+2-2=2*(t:ℤ) by omega,
    hC (2*(t:ℤ)+2-1) (by omega),hC (2*(t:ℤ)+2) (by omega),
    hC (2*(t:ℤ)+2+1) (by omega), hC (2*(t:ℤ)+2+2) (by omega)]
  push_cast
  ring

theorem qutritFiltered_terminal_one (n : ℝ) (t : ℕ) (C : ℤ → ℝ)
    (hC : ∀ j>2*(t:ℤ), C j=0)
    (hD : C (2*(t:ℤ)-1)=(1+7*(t:ℝ)/2)*C (2*(t:ℤ))) :
    qutritFiltered n (t:ℝ) C (2*(t:ℤ)+1) =
      (2*(t:ℝ)+1)*C (2*(t:ℤ))*(8*n-7*(t:ℝ)^2-23*t-8)/9 := by
  unfold qutritFiltered
  rw [qutritAdj_squared]
  unfold qutritAdj
  rw [show 2*(t:ℤ)+1-2=2*(t:ℤ)-1 by omega,
    show 2*(t:ℤ)+1-1=2*(t:ℤ) by omega,hD,
    hC (2*(t:ℤ)+1) (by omega),hC (2*(t:ℤ)+1+1) (by omega),
    hC (2*(t:ℤ)+1+2) (by omega)]
  push_cast
  ring

theorem qutritFiltered_exterior_sign (n : ℝ) (t : ℕ) (C : ℤ → ℝ)
    (ht : 2≤t) (hn : n<1+373/84*(t:ℝ)) (hC : ∀ j>2*(t:ℤ), C j=0)
    (hD : C (2*(t:ℤ)-1)=(1+7*(t:ℝ)/2)*C (2*(t:ℤ)))
    (hC0 : 0≤C (2*(t:ℤ))) (s : ℤ) (hs : 2*(t:ℤ)<s) :
    qutritFiltered n (t:ℝ) C s≤0 := by
  by_cases h1 : s=2*(t:ℤ)+1
  · rw [h1,qutritFiltered_terminal_one n t C hC hD]
    have htR : 2≤(t:ℝ) := by exact_mod_cast ht
    have hQ : 8*n-7*(t:ℝ)^2-23*(t:ℝ)-8≤0 := by
      have haux := mul_nonneg (sub_nonneg.mpr htR) (show 0≤(t:ℝ) by positivity)
      nlinarith only [haux,hn,htR]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hQ) (by norm_num)
  by_cases h2 : s=2*(t:ℤ)+2
  · rw [h2,qutritFiltered_terminal_two n t C hC]
    have hh : -(2*(t:ℝ)+2)*(2*(t:ℝ)+1)*C (2*(t:ℤ)) =
        -((2*(t:ℝ)+2)*(2*(t:ℝ)+1)*C (2*(t:ℤ))) := by ring
    rw [hh]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)
  rw [qutritFiltered_far n t C s hC (by omega)]

/-- Disjoint Hamming balls have zero exact overlap, on the actual
intersection table. -/
theorem overlapAt_far_zero (k n s t : ℕ) (hs : 2*t<s) :
    (overlapAt k n s (t:ℤ) (t:ℤ):ℝ)=0 := by
  rw [overlapAt_localTypes]
  push_cast
  apply Finset.sum_eq_zero
  intro c hc
  have hcs : c≤s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
  have hsum : (∑ p ∈ Finset.range (s-c+1), ((s-c).choose p:ℝ)*
      (alignedVolume k (n-s) (min ((t:ℤ)-c-p) ((t:ℤ)-c-(s-c-p:ℕ))):ℝ))=0 := by
    apply Finset.sum_eq_zero
    intro p hp
    have hps : p≤s-c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    have hneg : min ((t:ℤ)-c-p) ((t:ℤ)-c-(s-c-p:ℕ))<0 := by
      by_contra! h
      have H := le_min_iff.mp h
      omega
    rw [alignedVolume_neg _ _ _ hneg]
    simp
  rw [hsum,mul_zero]

theorem overlapAt_max_sep (k n t : ℕ) (hn : 2*t<n) :
    (overlapAt k n (2*t) (t:ℤ) (t:ℤ):ℝ)=((2*t).choose t:ℝ) := by
  let N := n-2*t-1
  conv_lhs => rw [show n=N+2*t+1 by dsimp [N]; omega]
  rw [overlapAt_localContribution, Nat.sub_self, min_zero,Finset.sum_range_one]
  unfold localContribution
  rw [Nat.sub_zero, show t=0+t by omega]
  simp only [zero_add,Nat.choose_zero_right,pow_zero,Nat.cast_one,one_mul]
  have h := localOverlapInner_terminal_even k N t 0
  simpa only [zero_add] using h

theorem overlapAt_prev_max_sep (k n m : ℕ) (hn : 2*(m+1)<n) :
    (overlapAt k n (2*(m+1)-1) (↑(m+1):ℤ) (↑(m+1):ℤ):ℝ) =
      (1+(k:ℝ)*((m:ℝ)+1)/2)*((2*(m+1)).choose (m+1):ℝ) := by
  let N := n-(2*m+1)-1
  conv_lhs => rw [show n=N+(2*m+1)+1 by dsimp [N]; omega]
  rw [show 2*(m+1)-1=2*m+1 by omega,terminal_overlap_exact]
  have h1 : ((2*(m+1)).choose (m+1):ℝ)=2*((2*m+1).choose m:ℝ) := by
    rw [show 2*(m+1)=2*m+2 by omega]
    exact_mod_cast central_even_next m
  have h2 : ((m:ℝ)+1)*((2*m+1).choose m:ℝ) =
      (2*(m:ℝ)+1)*((2*m).choose m:ℝ) := by exact_mod_cast central_odd_cast m
  rw [h1]
  push_cast
  linear_combination -(k:ℝ)*h2

noncomputable def qutritRadialOverlap (n t : ℕ) (s : ℤ) : ℝ :=
  if 0≤s ∧ s≤(n:ℤ) then overlapAt 7 n s.toNat (t:ℤ) (t:ℤ) else 0

/-- The exterior sign of S240–S243 on actual overlap shells. Out-of-range indices are assigned zero. -/
theorem qutrit_radial_exterior (n t : ℕ) (ht : 2≤t) (hmin : 2*t<n)
    (hmax : (n:ℝ)<1+373/84*(t:ℝ)) (s : ℤ) (hs : 2*(t:ℤ)<s) :
    qutritFiltered n (t:ℝ) (qutritRadialOverlap n t) s≤0 := by
  apply qutritFiltered_exterior_sign n t _ ht hmax _ _ _ s hs
  · intro j hj
    unfold qutritRadialOverlap
    split
    · rename_i h
      have hJ : (j.toNat:ℤ)=j := Int.toNat_of_nonneg h.1
      exact overlapAt_far_zero 7 n j.toNat t (by omega)
    · rfl
  · unfold qutritRadialOverlap
    have h1 : 0≤2*(t:ℤ)-1 ∧ 2*(t:ℤ)-1≤(n:ℤ) := by omega
    have h2 : 0≤2*(t:ℤ) ∧ 2*(t:ℤ)≤(n:ℤ) := by omega
    rw [if_pos h1,if_pos h2,show (2*(t:ℤ)-1).toNat=2*t-1 by omega,
      show (2*(t:ℤ)).toNat=2*t by omega,overlapAt_max_sep 7 n t hmin]
    let m := t-1
    have ht' : m+1=t := by dsimp [m]; omega
    have hh := overlapAt_prev_max_sep 7 n m (by omega)
    rw [ht'] at hh
    push_cast at hh ⊢
    rw [hh]
    have hmt : (m:ℝ)+1=(t:ℝ) := by exact_mod_cast ht'
    rw [hmt]
  · unfold qutritRadialOverlap
    rw [if_pos (by omega : 0≤2*(t:ℤ) ∧ 2*(t:ℤ)≤(n:ℤ))]
    exact_mod_cast overlapAt_nonneg 7 n (2*(t:ℤ)).toNat (t:ℤ) (t:ℤ)

theorem qutrit_radial_origin (n t : ℕ) (ht : 2≤t) (hn : t+1≤n) (hn3 : 3≤n) :
    qutritFiltered n (t:ℝ) (qutritRadialOverlap n t) 0 =
      qutritFilter n (t:ℝ) 0 * (alignedVolume 7 n (t:ℤ):ℝ) := by
  let m := n-2
  let j := t-2
  let a : ℤ := t
  let v : ℝ := alignedVolume 7 m a
  let u : ℝ := alignedVolume 7 m (a-1)
  let z : ℝ := alignedVolume 7 m (a-2)
  have hn' : n=m+2 := by dsimp [m]; omega
  have hv : (alignedVolume 7 n a:ℝ)=v+16*u+64*z := by
    conv_lhs => rw [hn']
    rw [alignedVolume_succ 7 (m+1) a,alignedVolume_succ 7 m a,alignedVolume_succ 7 m (a-1)]
    push_cast
    rw [show a-1-1=a-2 by ring]
    dsimp [v,u,z]
    ring
  have hc0 : qutritRadialOverlap n t 0=(alignedVolume 7 n a:ℝ) := by
    unfold qutritRadialOverlap
    rw [if_pos (by omega : (0:ℤ)≤0 ∧ (0:ℤ)≤n)]
    change (overlapAt 7 n 0 a a:ℝ)=(alignedVolume 7 n a:ℝ)
    unfold overlapAt
    simpa only [distanceMask,List.replicate_zero,List.nil_append,Nat.sub_zero,min_self] using
      congrArg (fun z : ℤ => (z:ℝ)) (ballCount_aligned 7 n a a)
  have hc1 : qutritRadialOverlap n t 1=9*(u+8*z) := by
    unfold qutritRadialOverlap
    rw [if_pos (by omega : (0:ℤ)≤1 ∧ (1:ℤ)≤n)]
    change (overlapAt 7 n 1 a a:ℝ)=_
    conv_lhs => rw [hn']
    rw [overlapAt_one 7 (m+1) a,alignedVolume_succ 7 m (a-1)]
    push_cast
    rw [show a-1-1=a-2 by ring]
  have hc2 : qutritRadialOverlap n t 2=2*u+79*z := by
    unfold qutritRadialOverlap
    rw [if_pos (by omega : (0:ℤ)≤2 ∧ (2:ℤ)≤n)]
    change (overlapAt 7 n 2 a a:ℝ)=_
    conv_lhs => rw [hn']
    rw [overlapAt_two 7 m a]
    push_cast
    norm_num [u,z]
  have hja : ((j+2:ℕ):ℤ)=a := by dsimp [j,a]; omega
  have hu : (u:ℝ)-z=(binomialWeight 8 m (j+1):ℝ) := by
    have h := aligned_weight_int 7 m j
    push_cast at h
    dsimp [u,z]
    rw [show a-1=((j:ℤ)+1) by dsimp [a,j]; omega,
      show a-2=(j:ℤ) by dsimp [a,j]; omega]
    exact_mod_cast h
  have hvu : v-u=(binomialWeight 8 m (j+2):ℝ) := by
    have h := aligned_weight_int 7 m (j+1)
    push_cast at h
    dsimp [v,u]
    rw [show a=(j:ℤ)+1+1 by dsimp [a,j]; omega,
      show (j:ℤ)+1+1-1=(j:ℤ)+1 by ring]
    exact_mod_cast h
  have hrec : (t:ℝ)*(v-u)=8*((n:ℝ)-(t:ℝ)-1)*(u-z) := by
    rw [hu,hvu]
    have h := binomialWeight_succ_mul 8 m (j+1)
    have hh : j+2=t := by dsimp [j]; omega
    rw [hh,show m-(j+1)=n-t-1 by dsimp [m,j]; omega] at h
    have hc := congrArg (fun z : ℕ => (z:ℝ)) h
    push_cast [Nat.cast_sub (by omega : 1≤n-t),Nat.cast_sub (by omega : t≤n)] at hc
    rw [hh]
    linarith only [hc]
  unfold qutritFiltered
  rw [qutritAdj_squared]
  unfold qutritAdj
  norm_num only [Int.cast_zero,zero_mul,one_mul,zero_add,mul_zero,zero_sub,
    zero_add,add_zero,Int.zero_add]
  rw [hc0,hc1,hc2]
  change _ = qutritFilter n t 0*(alignedVolume 7 n a:ℝ)
  rw [hv]
  unfold qutritFilter
  linear_combination -(56*(n:ℝ)/9)*hrec

#print axioms QuantumFormalizations.HammingBound.qutrit_radial_exterior
#print axioms QuantumFormalizations.HammingBound.qutritFiltered_exterior_sign
end QuantumFormalizations.HammingBound

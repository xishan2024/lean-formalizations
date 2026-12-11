module

public import QuantumFormalizations.HammingBound.QutritScalarCertificate
public import QuantumFormalizations.HammingBound.QutritEndpoints

@[expose] public section

namespace QuantumFormalizations.HammingBound

private theorem shell_add_marked (k n s : ℕ) (a : ℤ) :
    krawtchoukAt k (n+1) (s+1) a =
      krawtchoukAt k n s a-krawtchoukAt k n s (a-1) := by
  change shellResponse k (distanceMask (n+1) (s+1)) a = shellResponse k (distanceMask n s) a -
    shellResponse k (distanceMask n s) (a-1)
  have h : distanceMask (n+1) (s+1)=true::distanceMask n s := by
    simp [distanceMask,List.replicate_succ, Nat.add_sub_add_right]
  rw [h,shellResponse_cons]
  simp [nonzeroWeight]
  ring

private theorem qutrit_contiguous_lloyd (n t s : ℕ) (hn : 373*t≤84*(n-1))
    (hs : 2≤s) (hs' : s<2*t) :
    let M : ℝ := krawtchoukAt 7 (n-2) (s-1) ((t:ℤ)-1)
    0<M ∧ qutritLowerDen (t:ℝ) (s:ℝ) ((2*t-s:ℕ):ℝ)*M ≤
      (lloydAt 7 n s (t:ℤ):ℝ) := by
  let r := 2*t-s
  let j := t-1
  let D' := n-3
  let y := s-2
  let P : ℝ := krawtchoukAt 7 D' y (j:ℤ)
  let U' : ℝ := krawtchoukAt 7 D' y ((j:ℤ)-1)
  let Pnext : ℝ := krawtchoukAt 7 D' y (t:ℤ)
  let M : ℝ := krawtchoukAt 7 (n-2) (s-1) ((t:ℤ)-1)
  let L : ℝ := lloydAt 7 n s (t:ℤ)
  let κ : ℝ := 10*(t:ℝ)/(52*(t:ℝ)+45*(r:ℝ))
  have htn : 2≤t := by omega
  have ht : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hr : 0≤(r:ℝ) := by positivity
  have hκ : κ<1 := by
    dsimp [κ]
    apply (div_lt_one (by positivity)).2
    linarith
  obtain ⟨hp,hu⟩ := qutrit_contiguous_ratio n t s j htn hs hs' hn le_rfl
  change 0<P at hp
  change U'≤κ*P at hu
  have hj : ((j:ℕ):ℤ)=(t:ℤ)-1 := by dsimp [j]; omega
  have hM : M=P-U' := by
    dsimp only [M,P,U']
    have hh := shell_add_marked 7 D' y (j:ℤ)
    rw [show D'+1=n-2 by dsimp [D']; omega,show y+1=s-1 by dsimp [y]; omega,hj] at hh
    push_cast
    rw [hj]
    exact_mod_cast hh
  have hL : L=Pnext+7*P-8*U' := by
    have h := shell_add_marked 7 (D'+1) y (t:ℤ)
    rw [krawtchoukAt_succ_length 7 D' y (by dsimp [D',y]; omega) (t:ℤ),
      krawtchoukAt_succ_length 7 D' y (by dsimp [D',y]; omega) ((t:ℤ)-1),
      show D'+1+1=n-1 by dsimp [D']; omega,show y+1=s-1 by dsimp [y]; omega] at h
    have hshift := lloydAt_shift 7 (n-1) (s-1) (t:ℤ)
    rw [show n-1+1=n by omega,show s-1+1=s by omega] at hshift
    have hcast := congrArg (fun z : ℤ => (z:ℝ)) (hshift.trans h)
    push_cast at hcast
    change _ = _ at hcast
    dsimp [L,Pnext,P,U']
    rw [hj]
    linarith only [hcast]
  have hrec : (t:ℝ)*L = 8*((n-1:ℕ):ℝ)*M-9*((s-1:ℕ):ℝ)*P := by
    have h := krawtchoukAt_degree 7 D' y (by dsimp [D',y]; omega) (j:ℤ)
    have hre := congrArg (fun z : ℤ => (z:ℝ)) h
    have hh : ((j:ℤ)+1)=(t:ℤ) := by omega
    rw [hh] at hre
    push_cast at hre
    change (t:ℝ)*Pnext =
      (8*(D':ℝ)-9*(y:ℝ)-7*(j:ℝ))*P-8*((D':ℝ)-(j:ℝ)+1)*U' at hre
    have hnR : ((n-1:ℕ):ℝ)=(D':ℝ)+2 := by
      exact_mod_cast (show n-1=D'+2 by dsimp [D']; omega)
    have hsR : ((s-1:ℕ):ℝ)=(y:ℝ)+1 := by
      exact_mod_cast (show s-1=y+1 by dsimp [y]; omega)
    have htR : (t:ℝ)=(j:ℝ)+1 := by exact_mod_cast (show t=j+1 by dsimp [j]; omega)
    rw [hL,hM,hnR,hsR,htR]
    rw [htR] at hre
    nlinarith only [hre]
  have hden : 0<1-κ := sub_pos.mpr hκ
  have hMpos : 0<M := by
    rw [hM]
    have h := mul_pos hp hden
    nlinarith only [hu,h]
  have hP : P≤ M/(1-κ) := by
    apply (le_div_iff₀ hden).2
    rw [hM]
    nlinarith only [hu]
  have hnR : (746/21)*(t:ℝ)≤8*((n-1:ℕ):ℝ) := by
    have h : 373*(t:ℝ)≤84*((n-1:ℕ):ℝ) := by exact_mod_cast hn
    linarith
  have hsR : ((s-1:ℕ):ℝ)=(s:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤s)]; norm_num
  have hsnn : 0≤(s:ℝ)-1 := by rw [←hsR]; positivity
  have hmul := mul_le_mul_of_nonneg_left hP (show 0≤9*((s:ℝ)-1) by positivity)
  have hlength := mul_le_mul_of_nonneg_right hnR hMpos.le
  refine ⟨hMpos,?_⟩
  rw [qutritLowerDen_eq _ _ _ ht hr]
  change ((746/21)-9*((s:ℝ)-1)/((t:ℝ)*(1-κ)))*M≤L
  apply le_of_mul_le_mul_left _ ht
  have he : (t:ℝ)*(((746/21)-9*((s:ℝ)-1)/((t:ℝ)*(1-κ)))*M) =
      (746/21)*(t:ℝ)*M-9*((s:ℝ)-1)*(M/(1-κ)) := by
    field_simp [ht.ne',hden.ne']
  rw [he,hrec,hsR]
  linarith only [hmul,hlength]

private theorem jacobi_qutrit_scalar_mono (x y c : ℝ) (hx : 0≤x) (hxy : x≤y)
    (hy : y<1) (hc : 0≤c) :
    jacobiLocalA x (1+8*x)+jacobiLocalB x (1+8*x)*(3/4*Real.sqrt (2*x)+c) ≤
    jacobiLocalA y (1+8*y)+jacobiLocalB y (1+8*y)*(3/4*Real.sqrt (2*y)+c) := by
  have hy0 : 0≤y := hx.trans hxy
  have hdx : 0<1-x := by linarith
  have hdy : 0<1-y := by linarith
  have hsq : (1-y)^2≤(1-x)^2 := pow_le_pow_left₀ hdy.le (by linarith) 2
  have hA : jacobiLocalA x (1+8*x) ≤ jacobiLocalA y (1+8*y) := by
    unfold jacobiLocalA
    calc
      _ ≤ ((1+8*y)*(1+y))/(1-x)^2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  have hB : jacobiLocalB x (1+8*x) ≤ jacobiLocalB y (1+8*y) := by
    unfold jacobiLocalB
    calc
      _ ≤ (2*(1+8*y))/(1-x)^2 := div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  have hr := Real.sqrt_le_sqrt (show 2*x≤2*y by linarith)
  apply add_le_add hA
  exact mul_le_mul hB (by linarith) (by positivity) (by unfold jacobiLocalB; positivity)

private theorem qutrit_long_jacobi_target (n t s : ℕ) (hs : 2≤s) (hs' : s<2*t)
    (hn : 373*t≤84*(n-1)) :
    let d := qutritLowerDen (t:ℝ) (s:ℝ) ((2*t-s:ℕ):ℝ)
    (overlapAt 7 n s (t:ℤ) (t:ℤ):ℝ) ≤
      (d^2/(9*(2*d-9)))*(balancedCoefficient 7 n s (t:ℤ) (t:ℤ):ℝ) := by
  let r := 2*t-s
  let z := qutritJacobiZeta n t s
  let w := qutritEndpointZeta (t:ℝ) r
  have ht : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hr : 0≤(r:ℝ) := by positivity
  have hN : 2*t+1≤n := by omega
  have hw : w=(r:ℝ)/(8*((205/42)*(t:ℝ)+r+2)) := qutritEndpointZeta_eq _ _ ht hr
  have hw1 : w<1 := by
    rw [hw]
    apply (div_lt_one (by positivity)).2
    linarith
  have hz : 0≤z := by dsimp [z,qutritJacobiZeta]; positivity
  have hzw : z≤w := by
    rw [hw]
    unfold z qutritJacobiZeta
    have hnR : 373*(t:ℝ)≤84*((n-1:ℕ):ℝ) := by exact_mod_cast hn
    rw [Nat.cast_sub (by omega : 1≤n)] at hnR
    rw [Nat.cast_sub (by omega : 2*t≤n)]
    norm_num at hnR ⊢
    apply div_le_div_of_nonneg_left hr (by positivity)
    linarith
  have h := qutrit_overlap_bound_jacobi n t s hN (by omega)
  dsimp only at h
  let o : ℝ := if s%2=1 then 2/(7*((s:ℝ)+1)) else 0
  have hmono := jacobi_qutrit_scalar_mono z w o hz hzw hw1 (by dsimp [o]; split <;> positivity)
  have hcert := qutrit_scalar_certificate t s hs hs'
  dsimp only at hcert
  have hθ := qutritLowerTheta_eq (t:ℝ) (s:ℝ) (r:ℝ) ht hr hcert.1
  let N := n-s-1
  have hi : 0≤(balancedCoefficient 7 n s (t:ℤ) (t:ℤ):ℝ) := by
    rw [show n=N+s+1 by dsimp [N]; omega,increment_jacobi_parity 7 N s t (by omega)]
    exact Finset.sum_nonneg (fun j _ => jacobiNode_nonneg _ _ _ _ _)
  rw [hθ] at hcert
  exact h.trans (mul_le_mul_of_nonneg_right (hmono.trans hcert.2.le) hi)

private theorem qutrit_long_step (n t s : ℕ) (hs : 2≤s) (hs' : s<2*t)
    (hn : 373*t≤84*(n-1)) :
    overlapRatio 7 n (s+1) (t:ℤ)≤overlapRatio 7 n s (t:ℤ) := by
  let d := qutritLowerDen (t:ℝ) (s:ℝ) ((2*t-s:ℕ):ℝ)
  let M : ℝ := krawtchoukAt 7 (n-2) (s-1) ((t:ℤ)-1)
  let L : ℝ := lloydAt 7 n s (t:ℤ)
  let Δ := 9*M
  let C : ℝ := overlapAt 7 n s (t:ℤ) (t:ℤ)
  let I : ℝ := balancedCoefficient 7 n s (t:ℤ) (t:ℤ)
  let V : ℝ := alignedVolume 7 n (t:ℤ)
  have hd : 9<d := (qutrit_scalar_certificate t s hs hs').1
  have hCD : C ≤ (d^2/(9*(2*d-9)))*I := qutrit_long_jacobi_target n t s hs hs' hn
  have hden : 0<9*(2*d-9) := by linarith
  have hCI : 9*(2*d-9)*C≤d^2*I := by
    have h := (le_div_iff₀ hden).mp (show C≤d^2*I/(9*(2*d-9)) by convert hCD using 1 <;> ring)
    nlinarith only [h]
  obtain ⟨hM,hmul⟩ := qutrit_contiguous_lloyd n t s hn hs hs'
  change d*M≤L at hmul
  change 0<M at hM
  have hL : 0<L := by dsimp [L]; exact_mod_cast qutrit_long_lloyd_pos n t s (by omega) (by omega) (by omega) hn
  have hdl : d*Δ≤9*L := by dsimp [Δ]; linarith
  have hC : 0≤C := by dsimp [C]; exact_mod_cast overlapAt_nonneg 7 n s (t:ℤ) (t:ℤ)
  have hV : 0≤V := by dsimp [V]; exact_mod_cast alignedVolume_nonneg 7 n (t:ℤ)
  have hpos : 0<L-Δ := by
    apply pos_of_mul_pos_right _ (show 0≤d by linarith)
    have hh := mul_pos (show 0<d-9 by linarith) hL
    nlinarith only [hh,hdl]
  have hsecond : 0≤(2*d-9)*L-d*Δ := by
    have hh := mul_pos (show 0<d-9 by linarith) hL
    nlinarith only [hh,hdl]
  have hquad := mul_nonneg (show 0≤9*L-d*Δ by linarith) hsecond
  have hh : d^2*(Δ*(2*L-Δ))≤9*(2*d-9)*L^2 := by nlinarith only [hquad]
  have h₁ := mul_le_mul_of_nonneg_right hh hC
  have h₂ := mul_le_mul_of_nonneg_right hCI (sq_nonneg L)
  have hcancel : Δ*(2*L-Δ)*C≤I*L^2 := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show 0<d by linarith))
    nlinarith only [h₁,h₂]
  have hLnext : (lloydAt 7 n (s+1) (t:ℤ):ℝ)=L-Δ := by
    have h := lloydAt_separation_diff 7 (n-1) s (by omega) (t:ℤ)
    rw [show n-1+1=n by omega] at h
    have hShift := lloydAt_shift 7 (n-2) (s-1) ((t:ℤ)-1)
    rw [show n-2+1=n-1 by omega,show s-1+1=s by omega] at hShift
    rw [hShift] at h
    have hc := congrArg (fun z : ℤ => (z:ℝ)) h
    push_cast at hc
    dsimp [L,Δ,M]
    linarith only [hc]
  have hCnext : (overlapAt 7 n (s+1) (t:ℤ) (t:ℤ):ℝ)=C-I := by
    have hc := congrArg (fun z : ℤ => (z:ℝ))
      (overlapAt_separation_diff 7 n s (t:ℤ) (t:ℤ) (by omega))
    push_cast at hc
    dsimp [C,I]
    linarith only [hc]
  unfold overlapRatio
  rw [hLnext,hCnext]
  change V*(C-I)/(L-Δ)^2≤V*C/L^2
  apply (div_le_div_iff₀ (sq_pos_of_pos hpos) (sq_pos_of_pos hL)).2
  have hcross : (C-I)*L^2≤C*(L-Δ)^2 := by nlinarith only [hcancel]
  have hh := mul_le_mul_of_nonneg_left hcross hV
  nlinarith only [hh]

/-- Full qutrit long-length conclusion (S222). -/
theorem qutrit_long_raw (n t s : ℕ) (ht : 1≤t) (hs : 1≤s) (hs' : s≤2*t)
    (hn : 373*t≤84*(n-1)) :
    0<lloydAt 7 n s (t:ℤ) ∧ overlapRatio 7 n s (t:ℤ)<1 := by
  refine ⟨qutrit_long_lloyd_pos n t s ht hs hs' hn,?_⟩
  obtain ⟨hone,htwo⟩ := qutrit_long_endpoints n t ht hn
  by_cases h : s=1
  · simpa only [h] using hone
  have haux (a : ℕ) (ha : a+2≤2*t) : overlapRatio 7 n (a+2) (t:ℤ)<1 := by
    induction a with
    | zero => exact htwo
    | succ a ih =>
      exact (qutrit_long_step n t (a+2) (by omega) (by omega) hn).trans_lt (ih (by omega))
  simpa only [show s-2+2=s by omega] using haux (s-2) (by omega)

#print axioms QuantumFormalizations.HammingBound.qutrit_long_raw
#print axioms QuantumFormalizations.HammingBound.qutrit_contiguous_lloyd
end QuantumFormalizations.HammingBound

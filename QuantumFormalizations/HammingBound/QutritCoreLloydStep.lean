module

public import QuantumFormalizations.HammingBound.QutritLong
public import QuantumFormalizations.HammingBound.QutritHalfGapMonotonic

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

theorem qutrit_core_contiguous_lloyd (n t s : ℕ) (htn : 2≤t)
    (hn : 72*t≤17*n) (hs : 2≤s) (hs' : s<2*t) (hcore : 29*t≤200*(2*t-s)) :
    let M : ℝ := krawtchoukAt 7 (n-2) (s-1) ((t:ℤ)-1)
    0<M ∧ (realBridgeD n t s/(t:ℝ))*M ≤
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
  let κ := realBridgeKappa n t (2*(t:ℝ)-s)
  have ht : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have hr : 0≤(r:ℝ) := by positivity
  have hκ : κ<1 := by
    have hnR : (72:ℝ)*t≤17*(n:ℝ) := by exact_mod_cast hn
    have hrR : (29:ℝ)*t≤200*((2*t-s:ℕ):ℝ) := by exact_mod_cast hcore
    push_cast [Nat.cast_sub (show s≤2*t by omega)] at hrR
    have hd := qutrit_core_discriminant (n:ℝ) t (2*(t:ℝ)-s)
      (by exact_mod_cast (show 1≤t by omega)) (by linarith) (by linarith)
    unfold κ realBridgeKappa
    exact (div_lt_one hd.1).2 hd.2.2
  obtain ⟨hp,hu⟩ := qutrit_core_contiguous_ratio n t s j htn hn hs hs' hcore le_rfl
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
  have hnR : ((n-1:ℕ):ℝ)=(n:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hsR : ((s-1:ℕ):ℝ)=(s:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hmul := mul_le_mul_of_nonneg_left hP (show 0≤9*((s:ℝ)-1) by linarith only [hsR, Nat.cast_nonneg (α:=ℝ) (s-1)])
  refine ⟨hMpos,?_⟩
  apply le_of_mul_le_mul_left _ ht
  rw [←mul_assoc, mul_comm (t:ℝ), div_mul_cancel₀ _ ht.ne',hrec,hnR,hsR]
  unfold realBridgeD
  change ((8*((n:ℝ)-1)-9*((s:ℝ)-1)/(1-κ))*M)≤_
  rw [sub_mul,div_mul_eq_mul_div]
  have hquot : 9*((s:ℝ)-1)*M/(1-κ)=9*((s:ℝ)-1)*(M/(1-κ)) := by ring
  rw [hquot]
  linarith only [hmul]

theorem qutrit_core_step (n t s : ℕ) (htn : 2≤t)
    (hn : 72*t≤17*n) (hs : 2≤s) (hs' : s<2*t) (hcore : 29*t≤200*(2*t-s))
    (hD : 9*(t:ℝ)<realBridgeD n t s)
    (hbound : (overlapAt 7 n s (t:ℤ) (t:ℤ):ℝ) ≤
      realBridgeThreshold t (realBridgeD n t s)*(balancedCoefficient 7 n s (t:ℤ) (t:ℤ):ℝ)) :
    overlapRatio 7 n (s+1) (t:ℤ)≤overlapRatio 7 n s (t:ℤ) := by
  let d := realBridgeD n t s/(t:ℝ)
  let M : ℝ := krawtchoukAt 7 (n-2) (s-1) ((t:ℤ)-1)
  let L : ℝ := lloydAt 7 n s (t:ℤ)
  let Δ := 9*M
  let C : ℝ := overlapAt 7 n s (t:ℤ) (t:ℤ)
  let I : ℝ := balancedCoefficient 7 n s (t:ℤ) (t:ℤ)
  let V : ℝ := alignedVolume 7 n (t:ℤ)
  have ht : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have hd : 9<d := (lt_div_iff₀ ht).2 hD
  have hTr : realBridgeThreshold t (realBridgeD n t s)=d^2/(9*(2*d-9)) := by
    unfold d realBridgeThreshold
    have hden : (2*realBridgeD n t s-9*(t:ℝ))≠0 := by linarith
    have he : 2*(realBridgeD n t s/(t:ℝ))-9=(2*realBridgeD n t s-9*t)/t := by
      field_simp [ht.ne'] <;> ring
    rw [he]
    field_simp [ht.ne',hden] <;> ring
  have hCD : C ≤ (d^2/(9*(2*d-9)))*I := by rwa [hTr] at hbound
  have hden : 0<9*(2*d-9) := by linarith
  have hCI : 9*(2*d-9)*C≤d^2*I := by
    have h := (le_div_iff₀ hden).mp (show C≤d^2*I/(9*(2*d-9)) by convert hCD using 1 <;> ring)
    nlinarith only [h]
  obtain ⟨hM,hmul⟩ := qutrit_core_contiguous_lloyd n t s htn hn hs hs' hcore
  change d*M≤L at hmul
  change 0<M at hM
  have hL : 0<L := lt_of_lt_of_le (mul_pos (by linarith) hM) hmul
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

#print axioms qutrit_core_contiguous_lloyd
#print axioms qutrit_core_step
end QuantumFormalizations.HammingBound

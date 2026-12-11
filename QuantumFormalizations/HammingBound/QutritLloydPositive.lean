module

public import QuantumFormalizations.HammingBound.JacobiQutritBound
public import QuantumFormalizations.HammingBound.QutritHalfGapMonotonic

@[expose] public section

namespace QuantumFormalizations.HammingBound

private noncomputable def qutritResidual (κ N y j : ℝ) : ℝ :=
  κ*(8*N-7*(j-1)-9*y)-8*κ^2*(N-j+2)-j

private theorem qutritResidual_mono (κ N N₀ y y₀ j j₀ : ℝ)
    (hk : 0≤κ) (hk1 : κ≤1) (hN : N₀≤N) (hy : y≤y₀) (hj : j≤j₀) :
    qutritResidual κ N₀ y₀ j₀≤qutritResidual κ N y j := by
  unfold qutritResidual
  have hK : 0≤1-κ := sub_nonneg.mpr hk1
  have h1 := mul_nonneg (show 0≤8*κ*(1-κ) by positivity) (sub_nonneg.mpr hN)
  have h2 := mul_nonneg (show 0≤9*κ by positivity) (sub_nonneg.mpr hy)
  have h3 := mul_nonneg (show 0≤(1-κ)*(8*κ+1) by positivity) (sub_nonneg.mpr hj)
  nlinarith only [h1,h2,h3]

private theorem qutrit_cont_frac (N y bound j : ℕ) (κ : ℝ)
    (hy : y≤N) (hb : bound≤N+1) (hj : j≤bound) (hk : 0<κ)
    (hres : ∀ l : ℕ, 1≤l → l≤bound → 0≤qutritResidual κ N y l) :
    0<(krawtchoukAt 7 N y (j:ℤ):ℝ) ∧
      (krawtchoukAt 7 N y ((j:ℤ)-1):ℝ) ≤ κ*(krawtchoukAt 7 N y (j:ℤ):ℝ) := by
  induction j with
  | zero =>
    change 0<(shellResponse 7 (distanceMask N y) 0:ℝ) ∧
      (shellResponse 7 (distanceMask N y) (0-1):ℝ) ≤ κ*(shellResponse 7 (distanceMask N y) 0:ℝ)
    rw [shellResponse_zero,shellResponse_neg _ _ _ (by norm_num)]
    norm_num
    exact hk.le
  | succ j ih =>
    obtain ⟨hp,hprev⟩ := ih (by omega)
    let p : ℝ := krawtchoukAt 7 N y (j:ℤ)
    let pprev : ℝ := krawtchoukAt 7 N y ((j:ℤ)-1)
    let pnext : ℝ := krawtchoukAt 7 N y ((j:ℤ)+1)
    let A : ℝ := 8*(N:ℝ)-9*(y:ℝ)-7*(j:ℝ)
    let V : ℝ := 8*((N:ℝ)-(j:ℝ)+1)
    have hrec : ((j:ℝ)+1)*pnext=A*p-V*pprev := by
      have h := congrArg (fun x : ℤ => (x:ℝ)) (krawtchoukAt_degree 7 N y hy (j:ℤ))
      push_cast at h
      dsimp [A,V,p,pnext,pprev]
      convert h using 1 <;> ring
    have hV : 0≤V := by
      have hN : (j:ℝ)≤(N:ℝ)+1 := by exact_mod_cast (show j≤N+1 by omega)
      dsimp [V]
      linarith
    have hres' : (j:ℝ)+1≤κ*A-κ^2*V := by
      have h := hres (j+1) (by omega) (by omega)
      unfold qutritResidual at h
      push_cast at h
      dsimp [A,V]
      linarith
    change pprev≤κ*p at hprev
    have hmul1 : (κ*V)*pprev ≤ (κ*V)*(κ*p) := mul_le_mul_of_nonneg_left hprev (mul_nonneg hk.le hV)
    have hmul2 := mul_le_mul_of_nonneg_right hres' hp.le
    have hstep : ((j:ℝ)+1)*p≤((j:ℝ)+1)*(κ*pnext) := by
      have h := congrArg (κ*·) hrec
      try dsimp only at h
      change (0:ℝ)<p at hp
      nlinarith only [h,hmul1,hmul2]
    have hnext : p≤κ*pnext := le_of_mul_le_mul_left hstep (by positivity)
    have hpos : 0<pnext := pos_of_mul_pos_right (lt_of_lt_of_le hp hnext) hk.le
    push_cast
    rw [show ((j:ℤ)+1-1)=(j:ℤ) by ring]
    exact ⟨hpos,hnext⟩

/-- Real contiguous ratio upper bound used for S181; a rational envelope
`10t/(52t+45r)` suffices for the exact certificate. -/
theorem qutrit_contiguous_ratio (n t s j : ℕ) (ht : 2≤t) (hs : 2≤s)
    (hstop : s<2*t) (hn : 373*t≤84*(n-1)) (hj : j≤t-1) :
    let κ := 10*(t:ℝ)/(52*(t:ℝ)+45*((2*t-s:ℕ):ℝ))
    0<(krawtchoukAt 7 (n-3) (s-2) (j:ℤ):ℝ) ∧
      (krawtchoukAt 7 (n-3) (s-2) ((j:ℤ)-1):ℝ) ≤
        κ*(krawtchoukAt 7 (n-3) (s-2) (j:ℤ):ℝ) := by
  dsimp only
  let r := 2*t-s
  let U' : ℝ := 52*(t:ℝ)+45*(r:ℝ)
  let κ : ℝ := 10*(t:ℝ)/U'
  have htR : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  have hu : 0<U' := by dsimp [U']; positivity
  have hk : 0<κ := div_pos (by positivity) hu
  have hk1 : κ≤1 := by
    apply (div_le_one hu).2
    have hr : (0:ℝ)≤r := by positivity
    dsimp [U']
    linarith
  apply qutrit_cont_frac _ _ (t-1) _ κ (by omega) (by omega) hj hk
  intro l hl hl'
  have hreal := (show (373:ℝ)*t≤84*((n-1:ℕ):ℝ) by exact_mod_cast hn)
  have hL : (373:ℝ)/84*t-2≤((n-3:ℕ):ℝ) := by
    rw [Nat.cast_sub (by omega : 1≤n)] at hreal
    rw [Nat.cast_sub (by omega : 3≤n)]
    norm_num at hreal ⊢
    linarith
  have hsr : ((s-2:ℕ):ℝ)=2*(t:ℝ)-(r:ℝ)-2 := by
    have h : (s-2)+r+2=2*t := by dsimp [r]; omega
    have h' : ((s-2:ℕ):ℝ)+(r:ℝ)+2=2*(t:ℝ) := by exact_mod_cast h
    linarith
  have hJ : (l:ℝ)≤(t:ℝ)-1 := by
    have h : (l:ℝ)≤((t-1:ℕ):ℝ) := by exact_mod_cast hl'
    simpa [Nat.cast_sub (by omega : 1≤t)] using h
  have hbase : 0≤qutritResidual κ (373/84*(t:ℝ)-2)
      (2*(t:ℝ)-(r:ℝ)-2) ((t:ℝ)-1) := by
    have hpos : (0:ℝ)≤42525*(r:ℝ)^2*(t:ℝ)+42525*(r:ℝ)^2+
      99450*(r:ℝ)*(t:ℝ)^2+249480*(r:ℝ)*(t:ℝ)+336*(t:ℝ)^3+214704*(t:ℝ)^2 := by positivity
    have hidentity : qutritResidual κ (373/84*(t:ℝ)-2)
        (2*(t:ℝ)-(r:ℝ)-2) ((t:ℝ)-1) * (21*U'^2) =
        42525*(r:ℝ)^2*(t:ℝ)+42525*(r:ℝ)^2+99450*(r:ℝ)*(t:ℝ)^2+
          249480*(r:ℝ)*(t:ℝ)+336*(t:ℝ)^3+214704*(t:ℝ)^2 := by
      unfold qutritResidual κ
      field_simp [hu.ne']
      dsimp [U']
      ring
    exact nonneg_of_mul_nonneg_left (by rwa [hidentity]) (by positivity : 0<21*U'^2)
  exact hbase.trans (qutritResidual_mono _ _ _ _ _ _ _ hk.le hk1 hL (le_of_eq hsr) hJ)

/-- Lloyd positivity on the full qutrit long-length range (S173). -/
theorem qutrit_long_lloyd_pos (n t s : ℕ) (ht : 1≤t) (hs : 1≤s) (hs' : s≤2*t)
    (hn : 373*t≤84*(n-1)) : 0<lloydAt 7 n s (t:ℤ) := by
  have hcast := (show (373:ℝ)*t≤84*((n-1:ℕ):ℝ) by exact_mod_cast hn)
  have hN : (373:ℝ)/84*t≤((n-1:ℕ):ℝ) := by linarith
  have htR : 0≤(t:ℝ) := by positivity
  have hbase : 0≤qutritResidual (5/26) (373/84*(t:ℝ)) (2*(t:ℝ)-1) (t:ℝ) := by
    have h : qutritResidual (5/26) (373/84*(t:ℝ)) (2*(t:ℝ)-1) (t:ℝ) =
        (t:ℝ)/169+420/169 := by unfold qutritResidual; ring
    rw [h]
    positivity
  have hy : ((s-1:ℕ):ℝ)≤2*(t:ℝ)-1 := by
    rw [Nat.cast_sub hs]
    push_cast
    exact sub_le_sub_right (by exact_mod_cast hs') 1
  have hp := (qutrit_cont_frac (n-1) (s-1) t t (5/26) (by omega) (by omega)
    le_rfl (by norm_num) (fun l _ hl => hbase.trans
      (qutritResidual_mono _ _ _ _ _ _ _ (by norm_num) (by norm_num) hN hy (by exact_mod_cast hl)))).1
  have h := lloydAt_shift 7 (n-1) (s-1) (t:ℤ)
  rw [show n-1+1=n by omega,show s-1+1=s by omega] at h
  rw [h]
  exact_mod_cast hp

#print axioms QuantumFormalizations.HammingBound.qutrit_contiguous_ratio
#print axioms QuantumFormalizations.HammingBound.qutrit_long_lloyd_pos

/-- The discriminant bound (S273) in the core region at or above the
bridge length, with the same contiguous ratio as the paper. -/
theorem qutrit_core_discriminant (n t r : ℝ) (ht : 1≤t)
    (hn : (72/17)*t≤n) (hr : (29/200)*t≤r) :
    let d := 8*n-25*t+9*r+8
    0<d ∧ 32*(t-1)*(n-t)≤d^2 ∧ 2*(t-1)<d := by
  dsimp only
  let d := 8*n-25*t+9*r+8
  let y := n-(72/17)*t
  let A : ℝ := 34637/3400
  have hy : 0≤y := sub_nonneg.mpr hn
  have ht0 : 0≤t := by linarith
  have hd : A*t+8*y≤d := by dsimp [d,A,y]; linarith
  have hd0 : 0<d := by dsimp [d]; linarith
  have hh : 0≤A*t+8*y := by dsimp [A]; positivity
  have hh' := pow_le_pow_left₀ hh hd 2
  have hprod := mul_nonneg ht0 hy
  have hsq : 32*t*(n-t)≤(A*t+8*y)^2 := by
    have h : n=(72/17)*t+y := by dsimp [y]; ring
    have hid : (A*t+8*y)^2-32*t*(n-t) =
        (A^2-32*(72/17-1))*t^2+(16*A-32)*t*y+64*y^2 := by
      rw [h]
      ring
    have hp₁ : 0≤A^2-32*(72/17-1) := by norm_num [A]
    have hp₂ : 0≤16*A-32 := by norm_num [A]
    apply sub_nonneg.mp
    rw [hid]
    positivity
  have hnt : 0≤n-t := by linarith
  have hb : 32*(t-1)*(n-t)≤32*t*(n-t) :=
    mul_le_mul_of_nonneg_right (by linarith) hnt
  refine ⟨hd0,hb.trans (hsq.trans hh'),?_⟩
  try dsimp [d]
  linarith

theorem qutrit_core_contiguous_ratio (n t s j : ℕ) (ht : 2≤t)
    (hlo : 72*t≤17*n) (hs : 2≤s) (hst : s<2*t) (hcore : 29*t≤200*(2*t-s))
    (hj : j≤t-1) :
    let k := realBridgeKappa n t (2*(t:ℝ)-s)
    0<(krawtchoukAt 7 (n-3) (s-2) (j:ℤ):ℝ) ∧
      (krawtchoukAt 7 (n-3) (s-2) ((j:ℤ)-1):ℝ)≤
        k*(krawtchoukAt 7 (n-3) (s-2) (j:ℤ):ℝ) := by
  dsimp only
  let r := 2*(t:ℝ)-s
  let d := 8*(n:ℝ)-25*(t:ℝ)+9*r+8
  let k := realBridgeKappa n t r
  have htR : (1:ℝ)<t := by exact_mod_cast (show 1<t by omega)
  have hnR0 : (72:ℝ)*t≤17*(n:ℝ) := by exact_mod_cast hlo
  have hnR : (72/17:ℝ)*t≤n := by linarith
  have hrR0 : (29:ℝ)*t≤200*((2*t-s:ℕ):ℝ) := by exact_mod_cast hcore
  push_cast [Nat.cast_sub (show s≤2*t by omega)] at hrR0
  have hrR : (29/200:ℝ)*t≤r := by dsimp [r]; linarith
  obtain ⟨hd,hdisc,hkl⟩ := qutrit_core_discriminant n t r htR.le hnR hrR
  change 0<d at hd
  change 32*((t:ℝ)-1)*((n:ℝ)-t)≤d^2 at hdisc
  change 2*((t:ℝ)-1)<d at hkl
  have hk : 0<k := div_pos (by linarith) hd
  have hk1 : k≤1 := (div_le_one hd).2 hkl.le
  have hN : ((n-3:ℕ):ℝ)=(n:ℝ)-3 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hS : ((s-2:ℕ):ℝ)=(s:ℝ)-2 := by rw [Nat.cast_sub hs]; norm_num
  have hL : ((t-1:ℕ):ℝ)=(t:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hNbase : 0≤qutritResidual k (n-3:ℕ) (s-2:ℕ) (t-1:ℕ) := by
    rw [hN,hS,hL]
    have hkD : k*d=2*((t:ℝ)-1) := div_mul_cancel₀ _ hd.ne'
    have hform : qutritResidual k ((n:ℝ)-3) ((s:ℝ)-2) ((t:ℝ)-1) =
        ((t:ℝ)-1)-8*k^2*((n:ℝ)-t) := by
      unfold qutritResidual
      dsimp [d,r] at hkD
      nlinarith only [hkD]
    rw [hform]
    apply (nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hd))
    have he : (((t:ℝ)-1)-8*k^2*((n:ℝ)-t))*d^2 =
        ((t:ℝ)-1)*(d^2-32*((t:ℝ)-1)*((n:ℝ)-t)) := by
      have h : k^2*d^2=(2*((t:ℝ)-1))^2 := by rw [←mul_pow,hkD]
      linear_combination -8*((n:ℝ)-t)*h
    rw [mul_comm (d^2),he]
    exact mul_nonneg (by linarith) (sub_nonneg.mpr hdisc)
  exact qutrit_cont_frac (n-3) (s-2) (t-1) j k (by omega) (by omega) hj hk
    (fun l _ h => hNbase.trans (qutritResidual_mono _ _ _ _ _ _ _ hk.le hk1 le_rfl le_rfl (by exact_mod_cast h)))

#print axioms qutrit_core_discriminant
#print axioms qutrit_core_contiguous_ratio
end QuantumFormalizations.HammingBound

module

public import QuantumFormalizations.HammingBound.JacobiActualBound
public import QuantumFormalizations.HammingBound.HighAlphabetInitial

@[expose] public section

namespace QuantumFormalizations.HammingBound

theorem jacobi_boundary_sqrt (k t r s : ℕ) (hk : 14≤k) (hr : 3≤r) (hs : 3≤s)
    (hrt : 2*t=r+s) :
    2/((k:ℝ)*((s:ℝ)+1)) ≤ Real.sqrt (2*jacobiZeta t r)/4 := by
  have hkR : (14:ℝ)≤k := by exact_mod_cast hk
  have hrR : (3:ℝ)≤r := by exact_mod_cast hr
  have hsR : (3:ℝ)≤s := by exact_mod_cast hs
  have htR : 2*(t:ℝ)=(r:ℝ)+(s:ℝ) := by exact_mod_cast hrt
  have hp := odd_boundary_polynomial (r:ℝ) (s:ℝ) hrR hsR
  have hleft : 2/((k:ℝ)*((s:ℝ)+1)) ≤ 1/(7*((s:ℝ)+1)) := by
    have hpos : (0:ℝ)<k := by linarith
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_nonneg (sub_nonneg.mpr hkR) (show 0≤(s:ℝ)+1 by positivity)]
  apply hleft.trans
  have hz : 0≤2*jacobiZeta t r := by unfold jacobiZeta; positivity
  have h0 : 0≤1/(7*((s:ℝ)+1)) := by positivity
  have h1 : 0≤Real.sqrt (2*jacobiZeta t r)/4 := by positivity
  rw [← sq_le_sq₀ h0 h1]
  simp only [div_pow,Real.sq_sqrt hz]
  unfold jacobiZeta
  have ha : 0<4*(t:ℝ)+(r:ℝ)+2 := by positivity
  have hb : 0<7*((s:ℝ)+1) := by positivity
  rw [one_pow,mul_div_assoc,div_div,←mul_div_assoc]
  apply (div_le_div_iff₀ (pow_pos hb _) (by positivity)).2
  have hh : 4*(t:ℝ)+(r:ℝ)+2=3*(r:ℝ)+2*(s:ℝ)+2 := by linarith
  rw [hh]
  nlinarith only [hp]

theorem jacobiHighTheta_le (k t r : ℕ) (hk : 14≤k) (ht : 0<t) :
    jacobiTheta (jacobiZeta t r) ≤
      jacobiTargetFun (4-4/((k:ℝ)+2)-9/8*((2*(t:ℝ)-(r:ℝ)-1)/(t:ℝ))) := by
  let u : ℝ := (r:ℝ)/((t:ℝ)+1/2)
  have htR : (0:ℝ)<t := by exact_mod_cast ht
  have hu : 0≤u := by dsimp [u]; positivity
  have hkR : (14:ℝ)≤k := by exact_mod_cast hk
  have hd : 0<(t:ℝ)+1/2 := by positivity
  have hη : jacobiZeta t r=u/(15*(4+u)) := by
    unfold jacobiZeta u
    have h1 : 0<4*(t:ℝ)+(r:ℝ)+2 := by positivity
    have h2 : 0<4+(r:ℝ)/((t:ℝ)+1/2) := by positivity
    field_simp [h1.ne',h2.ne',hd.ne']
    <;> ring
  rw [hη,jacobiTheta_bar u hu]
  apply jacobiTargetFun_mono
  · linarith
  have hq : 4/((k:ℝ)+2)≤1/4 := by
    apply (div_le_div_iff₀ (by linarith) (by norm_num)).2
    linarith
  have hur : u≤(r:ℝ)/(t:ℝ) :=
    div_le_div_of_nonneg_left (by positivity) htR (by linarith)
  have hh : ((2*(t:ℝ)-(r:ℝ)-1)/(t:ℝ))=2-(r:ℝ)/(t:ℝ)-1/(t:ℝ) := by
    field_simp [htR.ne']
  rw [hh]
  have hnu : 0≤1/(t:ℝ) := by positivity
  linarith only [hq,hur,hnu]

theorem overlap_critical_high_nonterminal (k t s : ℕ) (hk : 14≤k)
    (hs : 2≤s) (hrn : s+2≤2*t) :
    (overlapAt k (4*t+1) s (t:ℤ) (t:ℤ):ℝ) ≤
      jacobiTargetFun (4-4/((k:ℝ)+2)-9/8*(((s:ℝ)-1)/(t:ℝ)))*
        (balancedCoefficient k (4*t+1) s (t:ℤ) (t:ℤ):ℝ) := by
  let r := 2*t-s
  let N := 2*t+r
  let z := jacobiZeta t r
  have hz0 : 0≤z := jacobiZeta_nonneg _ _
  have hzmax : z≤1/45 := jacobiZeta_le _ _ (by dsimp [r]; omega)
  have hz1 : z<1 := by linarith
  have hN : N+s+1=4*t+1 := by dsimp [N,r]; omega
  have htail (c : ℕ) (hc : c≤min s r) :
      tailZeta (k+1) N (jacobiRadius s t c)≤z ∧
       ((k:ℝ)+1)*tailZeta (k+1) N (jacobiRadius s t c)≤15*z := by
    exact jacobi_tail_parameters k t r (jacobiRadius s t c) hk
      (by unfold jacobiRadius; dsimp [r] at *; omega)
  have hB : 0≤jacobiLocalB z (1+15*z) := by unfold jacobiLocalB; positivity
  have hboundary : jacobiBoundary k s z (1+15*z)≤
      (if s%2=1 then jacobiScale z (1+15*z) else 0)+0 := by
    unfold jacobiBoundary
    by_cases he : s%2=1
    · simp only [he,if_true,add_zero]
      have hr : 3≤r := by dsimp [r]; omega
      have hss : 3≤s := by omega
      have hh := jacobi_boundary_sqrt k t r s hk hr hss (by dsimp [r]; omega)
      have hmul := mul_le_mul_of_nonneg_left hh hB
      unfold jacobiScale
      convert hmul using 1 <;> ring
    · simp [he]
  have h := overlap_jacobi_actual_bound k N s t z (1+15*z) 0 (by omega) (by omega)
    (by dsimp [N,r]; omega) hz0 hz1 (by positivity) (by norm_num)
    (fun c hc => (htail c hc).1) (fun c hc => by linarith only [(htail c hc).2]) hboundary
  rw [hN,add_zero] at h
  have he : jacobiLocalA z (1+15*z)+3*jacobiScale z (1+15*z) =
      jacobiA z+jacobiB z*(3/4*Real.sqrt (2*z)) := by
    unfold jacobiLocalA jacobiScale jacobiLocalB jacobiA jacobiB
    ring
  rw [he] at h
  have hθ := jacobiHighTheta_le k t r hk (by omega)
  have hrR : (r:ℝ)=2*(t:ℝ)-(s:ℝ) := by
    have hnr : r+s=2*t := by dsimp [r]; omega
    exact (eq_sub_iff_add_eq).2 (by exact_mod_cast hnr)
  rw [hrR,show 2*(t:ℝ)-(2*(t:ℝ)-(s:ℝ))-1=(s:ℝ)-1 by ring] at hθ
  have hi : 0≤(balancedCoefficient k (4*t+1) s (t:ℤ) (t:ℤ):ℝ) := by
    rw [← hN, increment_jacobi_parity k N s t (by omega)]
    exact Finset.sum_nonneg (fun j _ => jacobiNode_nonneg _ _ _ _ _)
  exact h.trans (mul_le_mul_of_nonneg_right ((jacobi_scalar_comparison z hz0 hzmax).trans hθ) hi)

/-- The high-alphabet separation step needs no additional Jacobi hypothesis. -/
theorem overlapRatio_critical_high_sep (k t x : ℕ) (hk : 14≤k)
    (ht : 2≤t) (hx0 : 1≤x) (hx : x≤2*t-2) :
    overlapRatio k (4*t+1) (x+2) (t:ℤ) ≤ overlapRatio k (4*t+1) (x+1) (t:ℤ) := by
  by_cases hlast : x=2*t-2
  · let m := t-1
    have he : x=2*m := by dsimp [m]; omega
    have ht' : t=m+1 := by dsimp [m]; omega
    have h := overlapRatio_critical_terminal k m hk (by dsimp [m]; omega)
    rw [← ht'] at h
    simpa only [he] using h
  apply overlapRatio_critical_sep_of_increment k t x hk ht hx
  let q : ℤ := 8*((k:ℤ)+2)*(t:ℤ)
  let E := criticalDenEight k t x
  have hq : 0<(q:ℝ) := by
    have hh : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
    dsimp [q]
    push_cast
    positivity
  have hEq : (q:ℝ)<E := by exact_mod_cast criticalDenEight_gt k t x hk ht hx
  have hE : 0<(2*(E:ℝ)-(q:ℝ)) := by linarith
  have hnorm : 4-4/((k:ℝ)+2)-9/8*((((x+1:ℕ):ℝ)-1)/(t:ℝ)) = (E:ℝ)/(q:ℝ) := by
    dsimp [E,q,criticalDenEight]
    push_cast
    have hkp : 0<(k:ℝ)+2 := by positivity
    have htpos : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
    field_simp [hkp.ne',htpos.ne']
    ring
  have harg : 2*((E:ℝ)/(q:ℝ))-1 = (2*(E:ℝ)-(q:ℝ))/(q:ℝ) := by
    field_simp [hq.ne']
  have htarget : jacobiTargetFun ((E:ℝ)/(q:ℝ)) = (E:ℝ)^2/((q:ℝ)*(2*(E:ℝ)-(q:ℝ))) := by
    unfold jacobiTargetFun
    rw [harg]
    field_simp [hq.ne',hE.ne']
  have h := overlap_critical_high_nonterminal k t (x+1) hk (by omega) (by omega)
  rw [hnorm,htarget] at h
  have hcleared := (le_div_iff₀ (mul_pos hq hE)).mp
    (show _ ≤ (E:ℝ)^2*(balancedCoefficient k (4*t+1) (x+1) (t:ℤ) (t:ℤ):ℝ) /
      ((q:ℝ)*(2*(E:ℝ)-(q:ℝ))) from by convert h using 1 <;> ring)
  have hcast : (q:ℝ)*(2*(E:ℝ)-(q:ℝ))*(overlapAt k (4*t+1) (x+1) (t:ℤ) (t:ℤ):ℝ) ≤
      (E:ℝ)^2*(balancedCoefficient k (4*t+1) (x+1) (t:ℤ) (t:ℤ):ℝ) := by nlinarith only [hcleared]
  exact_mod_cast hcast

/-- Theorem 2's overlap half-gap, in the entire high-alphabet range. -/
theorem overlapRatio_high_half_gap (k n s t : ℕ) (hk : 14≤k) (ht : 1≤t)
    (hn : 4*t+1≤n) (hs : 1≤s) (hs2 : s≤2*t) :
    overlapRatio k n s (t:ℤ) ≤ 1/2 := by
  let j := t-1
  have ht' : j+1=t := by dsimp [j]; omega
  by_cases hfirst : s=1
  · simpa only [hfirst,ht'] using overlapRatio_high_first_half k n j hk (by omega)
  have hcore (d : ℕ) (hd : d+2≤2*t) :
      overlapRatio k (4*t+1) (d+2) (t:ℤ) ≤ 1/2 := by
    induction d with
    | zero => exact (by
        simpa only [ht'] using (overlapRatio_high_second_half k (4*t+1) j hk (by omega)).le)
    | succ d ih =>
      have hstep := overlapRatio_critical_high_sep k t (d+1) hk (by omega) (by omega) (by omega)
      exact hstep.trans (ih (by omega))
  have hred := overlapRatio_high_length_reduce k n (s-1) j hk (by omega) (by omega)
  rw [ht',show s-1+1=s by omega] at hred
  have hend := hcore (s-2) (by omega)
  rw [show s-2+2=s by omega] at hend
  exact hred.trans hend

/-- Both inequalities of Theorem 2 on the actual Lloyd function and
two-center overlap, for all high alphabets and lengths in its statement. -/
theorem high_alphabet_half_gap (k n s t : ℕ) (hk : 14≤k) (ht : 1≤t)
    (hn : 4*t+1≤n) (hs : 1≤s) (hs2 : s≤2*t) :
    0<lloydAt k n s (t:ℤ) ∧ overlapRatio k n s (t:ℤ)≤1/2 := by
  refine ⟨?_,overlapRatio_high_half_gap k n s t hk ht hn hs hs2⟩
  have hp := (krawtchoukAt_high_pos_bound k (n-1) (s-1) t t hk ht (by omega) (by omega) le_rfl).1
  have hh := lloydAt_shift k (n-1) (s-1) (t:ℤ)
  rw [show n-1+1=n by omega, show s-1+1=s by omega] at hh
  rwa [hh]

#print axioms QuantumFormalizations.HammingBound.high_alphabet_half_gap
#print axioms QuantumFormalizations.HammingBound.overlapRatio_high_half_gap
#print axioms QuantumFormalizations.HammingBound.overlapRatio_critical_high_sep
#print axioms QuantumFormalizations.HammingBound.overlap_critical_high_nonterminal
#print axioms QuantumFormalizations.HammingBound.jacobi_boundary_sqrt
#print axioms QuantumFormalizations.HammingBound.jacobiHighTheta_le
end QuantumFormalizations.HammingBound

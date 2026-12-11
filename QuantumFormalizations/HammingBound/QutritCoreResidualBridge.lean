module

public import QuantumFormalizations.HammingBound.QutritCoreShellMultiplier

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- The local inequality used to control the physical shell is precisely the
paper's normalized residual, multiplied by the positive scale t². -/
theorem qutrit_core_local_residual_scale (n s t c : ℝ)
    (ht : 100≤t) (hu : (29/200)*t≤2*t-s) (hs : 0<s) (hn : (72/17)*t≤n)
    (hc : c=0 ∨ (1≤c ∧ c≤2*t-s ∧ c≤s)) :
    t^2*coreMultiplierResidual (1/t) ((2*t-s)/t) (c/t) (n/t) =
      qutritPhysicalLocalResidual n s t c := by
  have ht0 : 0<t := by linarith
  have ht' : t≠0 := ht0.ne'
  let x : ℝ := 1/t
  let u : ℝ := (2*t-s)/t
  let w : ℝ := c/t
  let lam : ℝ := n/t
  have hx : 0<x := by positivity
  have hx' : x≤1/100 := by dsimp [x]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
  have hu' : 29/200≤u := (le_div_iff₀ ht0).2 hu
  have hsig : 0<2-u := by
    have h : 2-u=s/t := by dsimp [u]; field_simp [ht'] <;> ring
    rw [h]
    positivity
  have hl : 72/17≤lam := (le_div_iff₀ ht0).2 hn
  have hw : w=0 ∨ (x≤w ∧ w≤u ∧ w≤2-u) := by
    rcases hc with h|⟨h1,h2,h3⟩
    · left; simp [w,h]
    · right
      have h : 2-u=s/t := by dsimp [u]; field_simp [ht'] <;> ring
      exact ⟨div_le_div_of_nonneg_right h1 ht0.le, div_le_div_of_nonneg_right h2 ht0.le,
        h.symm ▸ div_le_div_of_nonneg_right h3 ht0.le⟩
  obtain ⟨hE,_,_,hm,hp⟩ := coreMultiplierDenoms_pos x u w lam hx hx' hu' hsig hl hw
  let b := coreMultBase x u w lam
  let m := coreMultEdge x u lam (w-x)
  let p := coreMultEdge x u lam (w+x)
  have hleft : w-x=(c-1)/t := by dsimp [x,w]; rw [sub_div]
  have hright : w+x=(c+1)/t := by dsimp [x,w]; rw [add_div]
  have hDm : qutritPhysicalEdgeDen n s t (c-1)≠0 := by
    rw [←show t^3*(coreMultEdge x u lam ((c-1)/t)).den = qutritPhysicalEdgeDen n s t (c-1) from
      qutrit_core_mult_edge_den_scale n s t (c-1) ht',←hleft]
    exact mul_ne_zero (pow_ne_zero _ ht') hm.ne'
  have hDp : qutritPhysicalEdgeDen n s t (c+1)≠0 := by
    rw [←show t^3*(coreMultEdge x u lam ((c+1)/t)).den = qutritPhysicalEdgeDen n s t (c+1) from
      qutrit_core_mult_edge_den_scale n s t (c+1) ht',←hright]
    exact mul_ne_zero (pow_ne_zero _ ht') hp.ne'
  have hN : n-s-1≠0 := by linarith
  have hm₁ : m.minusNum/(b.sig*m.den)=qutritPhysicalPMinus n s t (c-1) := by
    have h := qutrit_core_mult_pminus_physical n s t (c-1) ht' hs.ne' hDm
    change (coreMultEdge x u lam ((c-1)/t)).minusNum/(b.sig*(coreMultEdge x u lam ((c-1)/t)).den)=_ at h
    rw [←hleft] at h
    exact h
  have hp₁ : p.minusNum/(b.sig*p.den)=qutritPhysicalPMinus n s t (c+1) := by
    have h := qutrit_core_mult_pminus_physical n s t (c+1) ht' hs.ne' hDp
    change (coreMultEdge x u lam ((c+1)/t)).minusNum/(b.sig*(coreMultEdge x u lam ((c+1)/t)).den)=_ at h
    rw [←hright] at h
    exact h
  have hm₂ : m.plusNum/(b.n0*m.den)=qutritPhysicalPPlus n s t (c-1) := by
    have h := qutrit_core_mult_pplus_physical n s t (c-1) ht' hN hDm
    change (coreMultEdge x u lam ((c-1)/t)).plusNum/(b.n0*(coreMultEdge x u lam ((c-1)/t)).den)=_ at h
    rw [←hleft] at h
    exact h
  have hp₂ : p.plusNum/(b.n0*p.den)=qutritPhysicalPPlus n s t (c+1) := by
    have h := qutrit_core_mult_pplus_physical n s t (c+1) ht' hN hDp
    change (coreMultEdge x u lam ((c+1)/t)).plusNum/(b.n0*(coreMultEdge x u lam ((c+1)/t)).den)=_ at h
    rw [←hright] at h
    exact h
  obtain ⟨hδ,ha,hmA,hpA⟩ := qutrit_core_mult_scalar_scale n s t c ht'
  obtain ⟨hDen,hNum⟩ := qutrit_core_mult_two_scale n s t c ht'
  change t^2*b.delta=_ at hδ
  change t^2*b.a0=_ at ha
  change t^2*b.am1=_ at hmA
  change t^2*b.ap1=_ at hpA
  change t^2*b.e=_ at hDen
  change t^4*b.am2=_ at hNum
  have htwo : t^2*(b.am2/b.e)=qutritPhysicalMinusTwo n s t c := by
    calc
      _ = (t^4*b.am2)/(t^2*b.e) := by field_simp [ht',hE.ne']
      _ = _ := by rw [hNum,hDen]; rfl
  change t^2*(b.delta+b.a0+b.am2/b.e+
    b.am1*(m.minusNum/(b.sig*m.den)+p.minusNum/(b.sig*p.den))+
    b.ap1*(m.plusNum/(b.n0*m.den)+p.plusNum/(b.n0*p.den))) = _
  rw [hm₁,hp₁,hm₂,hp₂]
  simp only [mul_add,mul_assoc]
  have hmA' (v : ℝ) : t^2*(b.am1*v)=qutritRawAMinus n s t*v := by rw [←mul_assoc,hmA]; rfl
  have hpA' (v : ℝ) : t^2*(b.ap1*v)=qutritRawAPlus n s*v := by rw [←mul_assoc,hpA]; rfl
  rw [hδ,ha,htwo,hmA',hmA',hpA',hpA']
  unfold qutritPhysicalLocalResidual qutritRawA0
  ring

#print axioms qutrit_core_local_residual_scale

/-- The bounded polynomial certificates imply the entire filtered-multiplier
inequality on a core shell s≥2, including all endpoints. -/
theorem qutrit_core_shell_multiplier_of_cert (n s t : ℕ)
    (ht : 100≤t) (hlo : 72*t≤17*n) (hs : 2≤s) (hst : s≤2*t)
    (hcore : 29*t≤200*(2*t-s))
    (hcert : ∀ c ∈ coreNodeIndices s (2*t-s),
      0≤coreMultiplierNumerator (1/(t:ℝ)) ((2*(t:ℝ)-s)/(t:ℝ))
        ((c:ℝ)/(t:ℝ)) ((n:ℝ)/(t:ℝ))) :
    qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ) ≤
      2*qutritFilter n t s*qutritRadialOverlap n t (s:ℤ) := by
  apply qutrit_core_shell_multiplier_of_local n s t (by omega) hs (by omega)
  intro c hc
  have htR : (100:ℝ)≤t := by exact_mod_cast ht
  have ht0 : 0<(t:ℝ) := by linarith
  have hloR : (72:ℝ)*t≤17*(n:ℝ) := by exact_mod_cast hlo
  have hlen : (72/17:ℝ)*t≤n := by linarith
  have hcoreR : (29:ℝ)*t≤200*((2*t-s:ℕ):ℝ) := by exact_mod_cast hcore
  push_cast [Nat.cast_sub hst] at hcoreR
  have hu : (29/200:ℝ)*t≤2*(t:ℝ)-s := by linarith
  have hsR : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hmem : c≤s ∧ c≤2*t-s := by
    simp only [coreNodeIndices,Finset.mem_filter,Finset.mem_range] at hc
    omega
  obtain ⟨hcS,hcR⟩ := hmem
  have hcR' : (c:ℝ)≤2*(t:ℝ)-s := by
    have h : (c:ℝ)≤((2*t-s:ℕ):ℝ) := by exact_mod_cast hcR
    push_cast [Nat.cast_sub hst] at h
    exact h
  have hcS' : (c:ℝ)≤s := by exact_mod_cast hcS
  have hh : (c:ℝ)=0 ∨ (1≤(c:ℝ) ∧ (c:ℝ)≤2*(t:ℝ)-s ∧ (c:ℝ)≤s) := by
    by_cases h : c=0
    · left; simp [h]
    · right; exact ⟨by exact_mod_cast (show 1≤c by omega),hcR',hcS'⟩
  have hscl := qutrit_core_local_residual_scale n s t c htR hu hsR hlen hh
  rw [←hscl]
  apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
  apply coreMultiplier_of_cert _ _ _ _
  · positivity
  · exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) htR
  · exact (le_div_iff₀ ht0).2 hu
  · have h : 2-(2*(t:ℝ)-s)/t=(s:ℝ)/t := by field_simp [ht0.ne'] <;> ring
    rw [h]
    positivity
  · exact (le_div_iff₀ ht0).2 hlen
  · rcases hh with h|⟨h1,h2,h3⟩
    · left; simp [h]
    · right
      have h : 2-(2*(t:ℝ)-s)/t=(s:ℝ)/t := by field_simp [ht0.ne'] <;> ring
      rw [h]
      exact ⟨div_le_div_of_nonneg_right h1 ht0.le,div_le_div_of_nonneg_right h2 ht0.le,
        div_le_div_of_nonneg_right h3 ht0.le⟩
  · exact hcert c hc

#print axioms qutrit_core_shell_multiplier_of_cert
end QuantumFormalizations.HammingBound

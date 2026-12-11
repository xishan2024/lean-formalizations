module

public import QuantumFormalizations.HammingBound.QutritCoreChargeNormalize
public import QuantumFormalizations.HammingBound.QutritCoreEdgeProduct

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- At the lower bridge length, the physical contiguous threshold is
exactly the one used in the cleared half-gap polynomial. -/
theorem qutrit_halfGap_threshold_at_endpoint (t s : ℝ) (ht : 10≤t)
    (hs : 2≤s) (hr : (29/200)*t≤2*t-s) :
    halfGapThreshold (1/t) ((2*t-s)/t) =
      realBridgeThreshold t (realBridgeD ((72/17)*t) t s) := by
  have ht0 : 0<t := by linarith
  let x : ℝ := 1/t
  let u : ℝ := (2*t-s)/t
  let kd : ℝ := 151/17+9*u+8*x
  let om : ℝ := kd-2*(1-x)
  let dn : ℝ := (576/17-8*x)*om-9*(2-u-x)*kd
  let n : ℝ := (72/17)*t
  have hx : 0≤x := by positivity
  have hx' : x≤1/10 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) ht
  have hu : (29/200:ℝ)≤u := (le_div_iff₀ ht0).2 hr
  have hu' : u≤2-2*x := by
    have he : (2:ℝ)-2*x=(2*t-2)/t := by dsimp [x]; field_simp [ht0.ne'] <;> ring
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith) ht0.le
  have hk : 0<kd := by dsimp [kd]; linarith
  have hOm : 0<om := by dsimp [om,kd]; linarith
  have hKD : 8*n-25*t+9*(2*t-s)+8=t*kd := by
    dsimp [n,kd,u,x]
    field_simp [ht0.ne'] <;> ring
  have hK : realBridgeKappa n t (2*t-s)=2*(1-x)/kd := by
    unfold realBridgeKappa
    rw [hKD]
    dsimp [x]
    field_simp [ht0.ne',hk.ne'] <;> ring
  have hOne : 1-realBridgeKappa n t (2*t-s)=om/kd := by
    rw [hK]
    dsimp [om]
    field_simp [hk.ne'] <;> ring
  have hD : realBridgeD n t s=t*(dn/om) := by
    unfold realBridgeD
    rw [hOne]
    dsimp [dn,n,x,u]
    field_simp [ht0.ne',hk.ne',hOm.ne'] <;> ring
  have hden : 9*om*(2*dn-9*om)≠0 := (halfGapThreshold_denom_pos x u hx hx' hu hu').ne'
  have hlin : 2*dn-9*om≠0 := by intro h; apply hden; simp [h]
  change dn^2/(9*om*(2*dn-9*om))=realBridgeThreshold t (realBridgeD n t s)
  unfold realBridgeThreshold
  rw [hD]
  have hfac : 2*(t*(dn/om))-9*t=t*(2*dn-9*om)/om := by field_simp [hOm.ne'] <;> ring
  rw [hfac]
  field_simp [ht0.ne',hOm.ne',hlin] <;> ring

theorem qutrit_core_D_gt (n s t : ℝ) (ht : 10≤t)
    (hn : (72/17)*t≤n) (hs : 1≤s) (hr : (29/200)*t≤2*t-s) :
    9*t<realBridgeD n t s := by
  let k := realBridgeKappa n t (2*t-s)
  have hd : 10*t≤8*n-25*t+9*(2*t-s)+8 := by linarith
  have hd0 : 0<8*n-25*t+9*(2*t-s)+8 := by linarith
  have hk : k≤1/5 := (div_le_iff₀ hd0).2 (by linarith)
  have hk0 : 0≤k := div_nonneg (by linarith) hd0.le
  have hdiv : 9*(s-1)/(1-k)≤9*(s-1)/(4/5) :=
    div_le_div_of_nonneg_left (by linarith) (by norm_num) (by linarith)
  unfold realBridgeD
  nlinarith only [hdiv,hn,hr,ht]

/-- S271 uses exact edge charges. Increasing n can only decrease these. -/
theorem qutrit_physical_edgeZ_anti (n N s t e : ℝ) (hN : n≤N)
    (he₀ : 0≤e ∨ e=-1) (he₁ : e≤s+1) (he₂ : e≤2*t-s+1)
    (hd : 0<qutritPhysicalEdgeDen n s t e) :
    qutritPhysicalEdgeZ N s t e≤qutritPhysicalEdgeZ n s t e := by
  unfold qutritPhysicalEdgeZ
  dsimp only
  rcases he₀ with he|rfl
  · have hD : qutritPhysicalEdgeDen n s t e≤qutritPhysicalEdgeDen N s t e := by
      unfold qutritPhysicalEdgeDen
      dsimp only
      have h := mul_nonneg (show 0≤32*e*(e+1) by positivity) (sub_nonneg.mpr hN)
      nlinarith only [h]
    apply div_le_div_of_nonneg_left _ hd hD
    have h₁ : 0≤s-e+1 := by linarith
    have h₂ : 0≤(2*t-s-e-1)/2+1 := by linarith
    positivity
  · simp

/-- Identify the normalized Bernstein edge charge with the physical one
at the lower bridge length. -/
theorem qutrit_edge_at_endpoint (t s e : ℝ) (ht : t≠0)
    (h : (coreHalfGapZ (1/t) ((2*t-s)/t) (e/t)).2≠0) :
    qutritPhysicalEdgeZ ((72/17)*t) s t e =
      (coreHalfGapZ (1/t) ((2*t-s)/t) (e/t)).1/
        (coreHalfGapZ (1/t) ((2*t-s)/t) (e/t)).2 := by
  obtain ⟨hn,hd⟩ := halfGapZ_normalizes t s e ht
  unfold qutritPhysicalEdgeZ qutritPhysicalEdgeDen
  dsimp only
  rw [←hn,←hd]
  exact mul_div_mul_left _ _ (pow_ne_zero _ ht)

#print axioms qutrit_halfGap_threshold_at_endpoint
#print axioms qutrit_core_D_gt
#print axioms qutrit_physical_edgeZ_anti
#print axioms qutrit_edge_at_endpoint
end QuantumFormalizations.HammingBound

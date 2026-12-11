module

public import QuantumFormalizations.HammingBound.QutritHalfGapPhysicalNormalize

@[expose] public section

namespace QuantumFormalizations.HammingBound

private theorem qutrit_edgeZ_nonneg_physical (n s t e : ℝ)
    (he : 0≤e ∨ e=-1) (hs : e≤s+1) (hr : e≤2*t-s+1)
    (hd : 0<qutritPhysicalEdgeDen n s t e) :
    0≤qutritPhysicalEdgeZ n s t e := by
  unfold qutritPhysicalEdgeZ
  dsimp only
  rcases he with h|rfl
  · have hf : 0≤s-e+1 := by linarith
    have hg : 0≤(2*t-s-e-1)/2+1 := by linarith
    positivity
  · simp

/-- Transport one node's inequality from n=72t/17 to its actual length.
The hypothesis is the normalized Bernstein comparison already checked on
the four half-gap charts. -/
theorem qutrit_halfGap_node_transport (n s t c : ℝ)
    (ht : 10≤t) (hs : 2≤s) (hn : (72/17)*t≤n)
    (hr : (29/200)*t≤2*t-s)
    (hc : c=0 ∨ (1≤c ∧ c≤2*t-s ∧ c≤s))
    (hcert : halfGapChargeBound (1/t) ((2*t-s)/t) (c/t)≤
      halfGapThreshold (1/t) ((2*t-s)/t)) :
    let q := realBridgeQ n t (2*t-s)
    realBridgeA q+realBridgeB q*
      (qutritPhysicalEdgeZ n s t (c-1)+qutritPhysicalEdgeZ n s t (c+1)) ≤
      realBridgeThreshold t (realBridgeD n t s) := by
  dsimp only
  let n₀ := (72/17:ℝ)*t
  let x : ℝ := 1/t
  let u := (2*t-s)/t
  let w := c/t
  let q₀ := realBridgeQ n₀ t (2*t-s)
  let q := realBridgeQ n t (2*t-s)
  have ht0 : 0<t := by linarith
  have hx : 0<x := by positivity
  have hu : 0<u := by dsimp [u]; exact div_pos (by linarith) ht0
  have hSig : 2-u=s/t := by dsimp [u]; field_simp [ht0.ne'] <;> ring
  have hU : u≤2-2*x := by
    have hh : 2-2*x=(2*t-2)/t := by dsimp [x]; field_simp [ht0.ne'] <;> ring
    rw [hh]
    exact div_le_div_of_nonneg_right (by linarith) ht0.le
  have hW : w=0 ∨ (x≤w ∧ w≤u ∧ w≤2-u) := by
    rcases hc with h|⟨hc1,hcr,hcs⟩
    · left; simp [w,h]
    · right
      rw [hSig]
      exact ⟨div_le_div_of_nonneg_right hc1 ht0.le,div_le_div_of_nonneg_right hcr ht0.le,
        div_le_div_of_nonneg_right hcs ht0.le⟩
  have v₁ : (c-1)/t=w-x := by dsimp [w,x]; rw [sub_div]
  have v₂ : (c+1)/t=w+x := by dsimp [w,x]; rw [add_div]
  obtain ⟨hZ₁,hZ₂⟩ := halfGapZ_pair_pos x u w hx hu hU hW
  have hd (e : ℝ) (he : 0<(coreHalfGapZ x u (e/t)).2) :
      0<qutritPhysicalEdgeDen n₀ s t e := by
    have hh := (halfGapZ_normalizes t s e ht0.ne').2
    change t^3*(coreHalfGapZ x u (e/t)).2=qutritPhysicalEdgeDen n₀ s t e at hh
    rw [←hh]
    positivity
  have hd₁ := hd (c-1) (by rwa [v₁])
  have hd₂ := hd (c+1) (by rwa [v₂])
  have hz₁ := qutrit_edge_at_endpoint t s (c-1) ht0.ne' (by rw [v₁]; exact hZ₁.ne')
  have hz₂ := qutrit_edge_at_endpoint t s (c+1) ht0.ne' (by rw [v₂]; exact hZ₂.ne')
  rw [v₁] at hz₁
  rw [v₂] at hz₂
  have e₁ : 0≤c-1 ∨ c-1 = -1 := by
    rcases hc with h|⟨h,_,_⟩
    · right; linarith
    · left; linarith
  have e₂ : 0≤c+1 ∨ c+1 = -1 := by left; rcases hc with h|⟨h,_,_⟩ <;> linarith
  have hsC : c≤s := by rcases hc with h|⟨_,_,h⟩ <;> linarith
  have hrC : c≤2*t-s := by rcases hc with h|⟨_,h,_⟩ <;> linarith
  have hza := qutrit_physical_edgeZ_anti n₀ n s t (c-1) hn e₁ (by linarith) (by linarith) hd₁
  have hzb := qutrit_physical_edgeZ_anti n₀ n s t (c+1) hn e₂ (by linarith) (by linarith) hd₂
  have h0a := qutrit_edgeZ_nonneg_physical n₀ s t (c-1) e₁ (by linarith) (by linarith) hd₁
  have h0b := qutrit_edgeZ_nonneg_physical n₀ s t (c+1) e₂ (by linarith) (by linarith) hd₂
  have hq : 0≤q := by
    unfold q realBridgeQ
    have h : 0≤2*n-4*t+(2*t-s) := by linarith [show n₀=(72/17:ℝ)*t by rfl]
    exact div_nonneg (by linarith) (by positivity)
  have hq₀ : q₀<1 := by
    unfold q₀ realBridgeQ
    have h : 0<8*(2*n₀-4*t+(2*t-s)) := by dsimp [n₀]; linarith
    apply (div_lt_one h).2
    dsimp [n₀]
    linarith
  have hqm : q≤q₀ := realBridgeQ_antimono n₀ n t (2*t-s) (by linarith) hn (by dsimp [n₀]; linarith)
  have hBq : 0≤realBridgeB q := by unfold realBridgeB; positivity
  have hprod : realBridgeB q*(qutritPhysicalEdgeZ n s t (c-1)+qutritPhysicalEdgeZ n s t (c+1)) ≤
      realBridgeB q₀*(qutritPhysicalEdgeZ n₀ s t (c-1)+qutritPhysicalEdgeZ n₀ s t (c+1)) :=
    (mul_le_mul_of_nonneg_left (add_le_add hza hzb) hBq).trans
      (mul_le_mul_of_nonneg_right (realBridgeB_mono _ _ hq hqm hq₀) (add_nonneg h0a h0b))
  refine (add_le_add (realBridgeA_mono _ _ hq hqm hq₀) hprod).trans ?_
  have hqu : q₀=u/(8*(76/17+u)) := coreEndpointQ_normalize t s ht0.ne'
  change halfGapChargeBound x u w≤_ at hcert
  rw [halfGapChargeBound_eq_AB x u w hu.le,←hqu,←hz₁,←hz₂,
    qutrit_halfGap_threshold_at_endpoint t s ht hs hr] at hcert
  refine hcert.trans (realBridgeThreshold_mono _ _ _ ht0
    (qutrit_core_D_gt n₀ s t ht (by rfl) (by linarith) hr).le ?_)
  have hDen : 0<8*n₀-25*t+9*(2*t-s)+8 := by dsimp [n₀]; linarith
  have hk : realBridgeKappa n₀ t (2*t-s)<1 := by
    unfold realBridgeKappa
    apply (div_lt_one hDen).2
    dsimp [n₀]; linarith
  exact realBridgeD_mono n₀ n t s (by linarith) (by linarith) hn hDen hk

#print axioms qutrit_halfGap_node_transport
end QuantumFormalizations.HammingBound

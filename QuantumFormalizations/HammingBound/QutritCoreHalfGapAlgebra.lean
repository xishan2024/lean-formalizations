module

public import Mathlib.Tactic

@[expose] public section

/-! Exact normalization and denominator signs for the core half-gap
certificate in Zhang--Chen v2. -/
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

noncomputable def coreHalfGapZ (x u v : ℝ) : ℝ × ℝ :=
  let A := v+x
  let M := 2-u-v+x
  let R := u-v+x
  let N := 38/17+(u+v-x)/2
  (7*A*M*R,32*v*A*N+(49/2)*M^2*R)

noncomputable def coreHalfGapNumerator (x u w : ℝ) : ℝ :=
  let a : ℝ := 76/17
  let Z₁ := coreHalfGapZ x u (w-x)
  let Z₂ := coreHalfGapZ x u (w+x)
  let kd := 151/17+9*u+8*x
  let om := kd-2*(1-x)
  let dn := (576/17-8*x)*om-9*(2-u-x)*kd
  let tn := dn^2
  let td := 9*om*(2*dn-9*om)
  let nc := 64*(a+2*u)*(a+u)
  let dc := (8*a+7*u)^2
  let nb := 8*a+9*u
  let db := 8*(a+u)
  let ln := nc*(nb*Z₁.2*Z₂.2+2*db*(Z₁.1*Z₂.2+Z₂.1*Z₁.2))
  let ld := dc*db*Z₁.2*Z₂.2
  tn*ld-ln*td
noncomputable def halfGapThreshold (x u : ℝ) : ℝ :=
  let kd := 151/17+9*u+8*x
  let om := kd-2*(1-x)
  let dn := (576/17-8*x)*om-9*(2-u-x)*kd
  dn^2/(9*om*(2*dn-9*om))

noncomputable def halfGapChargeBound (x u w : ℝ) : ℝ :=
  let a : ℝ := 76/17
  let Z₁ := coreHalfGapZ x u (w-x)
  let Z₂ := coreHalfGapZ x u (w+x)
  (64*(a+2*u)*(a+u)/(8*a+7*u)^2) *
    ((8*a+9*u)/(8*(a+u)) + 2*(Z₁.1/Z₁.2+Z₂.1/Z₂.2))

theorem halfGapThreshold_denom_pos (x u : ℝ) (hx : 0≤x) (hx' : x≤1/10)
    (hu : 29/200≤u) (hu' : u≤2-2*x) :
    let kd := (151/17:ℝ)+9*u+8*x
    let om := kd-2*(1-x)
    let dn := (576/17-8*x)*om-9*(2-u-x)*kd
    0 < 9*om*(2*dn-9*om) := by
  dsimp only
  let kd : ℝ := 151/17+9*u+8*x
  let om := kd-2*(1-x)
  let dn := (576/17-8*x)*om-9*(2-u-x)*kd
  have hkd : 0<kd := by dsimp [kd]; linarith
  have hom : (4/5:ℝ)*kd≤om := by dsimp [om,kd]; linarith
  have hom0 : 0<om := lt_of_lt_of_le (by positivity) hom
  have hm : (0:ℝ)≤576/17-4/5-9 := by norm_num
  have hp := mul_le_mul_of_nonneg_right (show (576/17:ℝ)-4/5-9≤576/17-8*x-9 by linarith) hom0.le
  have hq := mul_le_mul_of_nonneg_left hom hm
  have hr := mul_le_mul_of_nonneg_right (show (2-u-x)≤371/200 by linarith) hkd.le
  have hs := mul_pos (show 0<(576/17-4/5-9)*(4/5:ℝ)-9*371/200 by norm_num) hkd
  have hd : 9*om<dn := by dsimp [dn]; linarith only [hp,hq,hr,hs]
  change 0<9*om*(2*dn-9*om)
  have ht : 0<2*dn-9*om := by linarith
  positivity

theorem halfGapZ_pair_pos (x u w : ℝ) (hx : 0<x) (hu : 0<u)
    (hu' : u≤2-2*x)
    (hw : w=0 ∨ (x≤w ∧ w≤u ∧ w≤2-u)) :
    0<(coreHalfGapZ x u (w-x)).2 ∧ 0<(coreHalfGapZ x u (w+x)).2 := by
  rcases hw with rfl | ⟨hw,hwu,hws⟩
  · constructor
    · unfold coreHalfGapZ
      simp only [zero_sub,zero_add,neg_add_cancel,mul_zero,zero_mul,zero_add]
      have ha : 0<2-u-(-x)+x := by linarith
      have hb : 0<u-(-x)+x := by linarith
      positivity
    · unfold coreHalfGapZ
      dsimp only
      have ha : 0<32*(0+x)*(0+x+x)*(38/17+(u+(0+x)-x)/2) := by
        have : 0<(38/17:ℝ)+(u+(0+x)-x)/2 := by linarith
        positivity
      have hb : 0≤u-(0+x)+x := by linarith
      have hc : 0≤(49/2:ℝ)*(2-u-(0+x)+x)^2*(u-(0+x)+x) := by positivity
      exact add_pos_of_pos_of_nonneg ha hc
  · unfold coreHalfGapZ
    dsimp only
    constructor
    · have ha : 0≤w-x := sub_nonneg.mpr hw
      have hA : 0≤w-x+x := by linarith
      have hn : 0≤(38/17:ℝ)+(u+(w-x)-x)/2 := by linarith
      have hm : 0<2-u-(w-x)+x := by linarith
      have hr : 0<u-(w-x)+x := by linarith
      positivity
    · have ha : 0<w+x := by linarith
      have hA : 0<w+x+x := by linarith
      have hn : 0<(38/17:ℝ)+(u+(w+x)-x)/2 := by linarith
      have hr : 0≤u-(w+x)+x := by linarith
      positivity

/-- The checked Bernstein sign implies the original factored comparison:
none of the cleared denominators are introduced as code assumptions. -/
theorem halfGap_charge_le_threshold (x u w : ℝ) (hx : 0<x) (hx' : x≤1/10)
    (hu : 29/200≤u) (hu' : u≤2-2*x)
    (hw : w=0 ∨ (x≤w ∧ w≤u ∧ w≤2-u))
    (hcert : 0≤coreHalfGapNumerator x u w) :
    halfGapChargeBound x u w≤halfGapThreshold x u := by
  have ⟨hz₁,hz₂⟩ := halfGapZ_pair_pos x u w hx (by linarith) hu' hw
  have ht := halfGapThreshold_denom_pos x u hx.le hx' hu hu'
  let a : ℝ := 76/17
  have ha : 0<8*a+7*u := by dsimp [a]; linarith
  have hb : 0<8*(a+u) := by dsimp [a]; linarith
  let b₁ : ℝ := (coreHalfGapZ x u (w-x)).2
  let b₂ : ℝ := (coreHalfGapZ x u (w+x)).2
  let n₁ : ℝ := (coreHalfGapZ x u (w-x)).1
  let n₂ : ℝ := (coreHalfGapZ x u (w+x)).1
  let kd : ℝ := 151/17+9*u+8*x
  let om := kd-2*(1-x)
  let dn := (576/17-8*x)*om-9*(2-u-x)*kd
  let td := 9*om*(2*dn-9*om)
  let dc := (8*a+7*u)^2
  let db := 8*(a+u)
  let nc := 64*(a+2*u)*(a+u)
  let nb := 8*a+9*u
  let ld := dc*db*b₁*b₂
  have htd : 0<td := ht
  have hdc : 0<dc := by dsimp [dc]; positivity
  have hld : 0<ld := by
    change 0<dc*db*b₁*b₂
    have hb₁ : 0<b₁ := hz₁
    have hb₂ : 0<b₂ := hz₂
    have hdb : 0<db := hb
    positivity
  change nc/dc*(nb/db+2*(n₁/b₁+n₂/b₂))≤dn^2/td
  have he : nc/dc*(nb/db+2*(n₁/b₁+n₂/b₂)) =
      (nc*(nb*b₁*b₂+2*db*(n₁*b₂+n₂*b₁)))/ld := by
    have hb₁ : b₁≠0 := hz₁.ne'
    have hb₂ : b₂≠0 := hz₂.ne'
    have hdb : db≠0 := hb.ne'
    dsimp only [ld]
    field_simp [hdc.ne',hdb,hb₁,hb₂]
  rw [he,div_le_div_iff₀ hld htd]
  exact sub_nonneg.mp hcert

#print axioms QuantumFormalizations.HammingBound.halfGap_charge_le_threshold

/-- Physical numerator and denominator of the ordinary edge charge
at length n = 72 t / 17. Division by t^3 gives the polynomial pair
used by the Bernstein certificate. -/
theorem halfGapZ_normalizes (t s e : ℝ) (ht : t≠0) :
    let r := 2*t-s
    let N := (72/17:ℝ)*t-s-1
    let m := s-e
    let rho := (r-e-1)/2
    let Z := coreHalfGapZ (1/t) (r/t) (e/t)
    (t^3*Z.1=14*(e+1)*(m+1)*(rho+1)) ∧
    (t^3*Z.2=32*e*(e+1)*(N-rho)+49*(m+1)^2*(rho+1)) := by
  dsimp [coreHalfGapZ]
  constructor <;> field_simp [ht] <;> ring

#print axioms QuantumFormalizations.HammingBound.halfGapZ_normalizes

end QuantumFormalizations.HammingBound

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

/-! Scalar inequalities for the analytic qutrit bridge tail in v2. -/
namespace QuantumFormalizations.HammingBound

theorem qutrit_tail_ratio_bound (t R : ℝ) (ht : 225≤t) (hR : 0≤R)
    (hR' : R≤29*t/200+2) :
    R*(2*t-R+1) < (9/160:ℝ)* (7*(t-R+1)^2) := by
  let B : ℝ := 29*t/200+2
  have hB : R≤B := hR'
  have hprod := mul_nonneg (sub_nonneg.mpr hB) (show 0≤2*t+1-B-R by dsimp [B] at *; linarith)
  have hsq := mul_nonneg (sub_nonneg.mpr hB) (show 0≤2*t+2-B-R by dsimp [B] at *; linarith)
  have hmargin : B*(2*t-B+1)<(9/160:ℝ)*(7*(t-B+1)^2) := by
    dsimp [B]
    have u := sq_nonneg (t-225)
    have v : 0≤t-225 := sub_nonneg.mpr ht
    nlinarith only [u,v]
  calc
    R*(2*t-R+1) ≤ B*(2*t-B+1) := by
      apply sub_nonneg.mp
      convert hprod using 1 <;> ring
    _ < (9/160:ℝ)*(7*(t-B+1)^2) := hmargin
    _ ≤ (9/160:ℝ)*(7*(t-R+1)^2) := by
      apply sub_nonneg.mp
      convert mul_nonneg (by norm_num : 0≤(63:ℝ)/160) hsq using 1 <;> ring

noncomputable def tailG (n t s : ℝ) : ℝ :=
  n*(n+7*t-1)/(1-9/160) + 8*(n-s)*(6*s-7*t)/9 +
  (64*(n-s)*(n-s-1)/9)*(9/160) +
  (s*(8*n-15*s+7*t+7)/9)/(9/160) -
  (s*(s-1)/9)/(9/160)^2

theorem qutrit_tail_G_negative (n t r : ℝ) (ht : 225≤t)
    (hn : 4*t≤n) (hn' : n≤1+373*t/84) (hr : 0≤r) (hr' : r≤29*t/200) :
    tailG n t (2*t-r)<0 := by
  let N : ℝ := 1+373*t/84
  let R : ℝ := 29*t/200
  have hN : n≤N := hn'
  have hR : r≤R := hr'
  have hnprod := mul_nonneg (sub_nonneg.mpr hN)
    (show 0≤1539*(n+N)-21442*r+44144*t-1539 by linarith)
  have hrprod := mul_nonneg (sub_nonneg.mpr hR)
    (show 0≤16256*t-1278*N-4379*(r+R)-3101 by dsimp [N,R] at *; linarith)
  have h1 : tailG n t (2*t-r)≤tailG N t (2*t-r) := by
    apply sub_nonneg.mp
    convert mul_nonneg (by norm_num : 0≤(58:ℝ)/61155) hnprod using 1 <;> unfold tailG <;> ring
  have h2 : tailG N t (2*t-r)≤tailG N t (2*t-R) := by
    apply sub_nonneg.mp
    convert mul_nonneg (by norm_num : 0≤(58:ℝ)/3645) hrprod using 1 <;> unfold tailG <;> ring
  have h3 : tailG N t (2*t-R)<0 := by
    unfold tailG
    dsimp [N,R]
    have hp := mul_pos (show 0<t by linarith) (show 0<18288182861*t-2546872668200 by linarith)
    convert mul_neg_of_neg_of_pos (by norm_num : (-29:ℝ)/539387100000<0) hp using 1 <;> ring
  linarith

theorem qutrit_tail_filtered_scalar (n t s C Im2 Im1 I Ip1 : ℝ)
    (ht : 225≤t) (hn : 4*t≤n) (hn' : n≤1+373*t/84)
    (hs : 0≤2*t-s) (hs' : 2*t-s≤29*t/200)
    (hI : 0≤I) (hC : C≤I/(1-9/160))
    (hm2 : Im1≤(9/160:ℝ)*Im2) (hm1 : I≤(9/160:ℝ)*Im1)
    (hp1 : Ip1≤(9/160:ℝ)*I) :
    n*(n+7*t-1)*C - (s*(s-1)/9)*Im2 +
      (s*(8*n-15*s+7*t+7)/9)*Im1 + (8*(n-s)*(6*s-7*t)/9)*I +
      (64*(n-s)*(n-s-1)/9)*Ip1 ≤ 0 := by
  let q : ℝ := 9/160
  let a : ℝ := s*(8*n-15*s+7*t+7)/9
  let b : ℝ := s*(s-1)/9
  have hs0 : 0≤s := by linarith
  have hn0 : 0≤n := by linarith
  have hb : 0≤b := by
    have : 0≤s-1 := by linarith
    dsimp [b]
    positivity
  have hc : 0≤n*(n+7*t-1) := by
    have : 0≤n+7*t-1 := by linarith
    positivity
  have hp : 0≤64*(n-s)*(n-s-1)/9 := by
    have : 0≤n-s := by linarith
    have : 0≤n-s-1 := by linarith
    positivity
  have ha : a-b/q≤0 := by
    have hx : 0≤-72*n+295*s-63*t-223 := by linarith
    have hy := mul_nonneg hs0 hx
    dsimp [a,b,q]
    nlinarith only [hy]
  have hb' := mul_le_mul_of_nonpos_left (show Im1/q≤Im2 by dsimp [q]; linarith) (neg_nonpos.mpr hb)
  have ha' := mul_le_mul_of_nonpos_left (show I/q≤Im1 by dsimp [q]; linarith) ha
  have hg := qutrit_tail_G_negative n t (2*t-s) ht hn hn' hs hs'
  rw [show 2*t-(2*t-s)=s by ring] at hg
  have hg' := mul_nonpos_of_nonpos_of_nonneg hg.le hI
  have hC' := mul_le_mul_of_nonneg_left hC hc
  have hp' := mul_le_mul_of_nonneg_left hp1 hp
  change n*(n+7*t-1)*C-b*Im2+a*Im1+_+_≤0
  dsimp [a,b,q] at hb' ha'
  dsimp [a,b]
  unfold tailG at hg'
  ring_nf at hb' ha' hg' hC' hp' ⊢
  linarith only [hb',ha',hg',hC',hp']

#print axioms QuantumFormalizations.HammingBound.qutrit_tail_ratio_bound
#print axioms QuantumFormalizations.HammingBound.qutrit_tail_filtered_scalar
end QuantumFormalizations.HammingBound

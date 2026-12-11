module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

namespace QuantumFormalizations.HammingBound

noncomputable def realBridgeKappa (n t r : ℝ) : ℝ :=
  2*(t-1)/(8*n-25*t+9*r+8)

noncomputable def realBridgeD (n t s : ℝ) : ℝ :=
  8*(n-1)-9*(s-1)/(1-realBridgeKappa n t (2*t-s))

noncomputable def realBridgeThreshold (t D : ℝ) : ℝ :=
  D^2/(9*t*(2*D-9*t))

theorem realBridgeKappa_mono (n N t r : ℝ) (ht : 1≤t) (hn : n≤N)
    (hp : 0<8*n-25*t+9*r+8) :
    realBridgeKappa N t r≤realBridgeKappa n t r := by
  unfold realBridgeKappa
  have hp' : 0<8*N-25*t+9*r+8 := by linarith
  exact div_le_div_of_nonneg_left (by linarith) hp (by linarith)

theorem realBridgeD_mono (n N t s : ℝ) (ht : 1≤t) (hs : 1≤s) (hn : n≤N)
    (hp : 0<8*n-25*t+9*(2*t-s)+8) (hk : realBridgeKappa n t (2*t-s)<1) :
    realBridgeD n t s≤realBridgeD N t s := by
  have hk' := realBridgeKappa_mono n N t (2*t-s) ht hn hp
  have hd : 0<1-realBridgeKappa n t (2*t-s) := by linarith
  have hq := div_le_div_of_nonneg_left
    (show 0≤9*(s-1) by linarith) hd
    (show 1-realBridgeKappa n t (2*t-s)≤1-realBridgeKappa N t (2*t-s) by linarith)
  unfold realBridgeD
  linarith

theorem realBridgeThreshold_mono (D E t : ℝ) (ht : 0<t) (hD : 9*t≤D) (hDE : D≤E) :
    realBridgeThreshold t D≤realBridgeThreshold t E := by
  have hDt : 0<2*D-9*t := by linarith
  have hEt : 0<2*E-9*t := by linarith
  have hD' : 0<9*t*(2*D-9*t) := by positivity
  have hE' : 0<9*t*(2*E-9*t) := by positivity
  unfold realBridgeThreshold
  apply (div_le_div_iff₀ hD' hE').mpr
  apply sub_nonneg.mp
  have hE : 9*t≤E := hD.trans hDE
  have hp1 := mul_nonneg (sub_nonneg.mpr hD) (show 0≤E by linarith)
  have hp2 := mul_nonneg (sub_nonneg.mpr hE) (show 0≤D by linarith)
  have hq : 0≤2*D*E-9*t*(D+E) := by nlinarith only [hp1,hp2]
  have hh := mul_nonneg (mul_nonneg (show 0≤9*t by positivity) (sub_nonneg.mpr hDE)) hq
  convert hh using 1 <;> ring

noncomputable def realBridgeQ (n t r : ℝ) : ℝ := r/(8*(2*n-4*t+r))

noncomputable def realBridgeA (q : ℝ) : ℝ := ((1+8*q)*(1+q))/(1-q)^2

noncomputable def realBridgeB (q : ℝ) : ℝ := (2*(1+8*q))/(1-q)^2

theorem realBridgeQ_antimono (n N t r : ℝ) (hr : 0≤r) (hn : n≤N)
    (hp : 0<2*n-4*t+r) :
    realBridgeQ N t r≤realBridgeQ n t r := by
  unfold realBridgeQ
  exact div_le_div_of_nonneg_left hr (by positivity) (by linarith)

theorem realBridgeA_mono (q r : ℝ) (hq : 0≤q) (hqr : q≤r) (hr : r<1) :
    realBridgeA q≤realBridgeA r := by
  unfold realBridgeA
  have hq' : 0<1-q := by linarith
  have hr' : 0<1-r := by linarith
  have hn : 0≤(1+8*q)*(1+q) := by positivity
  have hd : (1-r)^2≤(1-q)^2 :=
    pow_le_pow_left₀ hr'.le (by linarith) 2
  have hp : 0<(1-r)^2 := by positivity
  refine (div_le_div_of_nonneg_left hn hp hd).trans ?_
  apply div_le_div_of_nonneg_right _ hp.le
  gcongr <;> linarith

theorem realBridgeB_mono (q r : ℝ) (hq : 0≤q) (hqr : q≤r) (hr : r<1) :
    realBridgeB q≤realBridgeB r := by
  unfold realBridgeB
  have hq' : 0<1-q := by linarith
  have hr' : 0<1-r := by linarith
  have hn : 0≤2*(1+8*q) := by positivity
  have hd : (1-r)^2≤(1-q)^2 :=
    pow_le_pow_left₀ hr'.le (by linarith) 2
  have hp : 0<(1-r)^2 := by positivity
  refine (div_le_div_of_nonneg_left hn hp hd).trans ?_
  apply div_le_div_of_nonneg_right _ hp.le
  linarith

#print axioms QuantumFormalizations.HammingBound.realBridgeThreshold_mono
#print axioms QuantumFormalizations.HammingBound.realBridgeD_mono
#print axioms QuantumFormalizations.HammingBound.realBridgeA_mono
end QuantumFormalizations.HammingBound

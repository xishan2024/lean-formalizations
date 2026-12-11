module

public import QuantumFormalizations.HammingBound.VolumeDecay
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

/-- Fixed-rational-parameter binomial estimate. Multiplying by the
denominator rather than taking logarithms permits an exact final check. -/
theorem weighted_short_volume (b n t : ℕ) (ht : t≤n) (z : ℝ) (hz : 0≤z) (hz1 : z≤1) :
    z^t*(binomialVolume b n t:ℝ)≤(1+(b:ℝ)*z)^n := by
  unfold binomialVolume
  push_cast
  rw [Finset.mul_sum,add_comm (1:ℝ),add_pow]
  calc
    _ ≤ ∑ j ∈ Finset.range (t+1), ((b:ℝ)*z)^j*1^(n-j)*(n.choose j:ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hpow := pow_le_pow_of_le_one hz hz1
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have hh := mul_le_mul_of_nonneg_right hpow (show 0 ≤ (n.choose j:ℝ)*(b:ℝ)^j by positivity)
      simpa only [binomialWeight,Nat.cast_mul,Nat.cast_pow,one_pow,mul_one,mul_pow,mul_assoc,mul_left_comm,mul_comm] using hh
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.succ_le_succ ht)) (fun j _ _ => by positivity)

/-- S161 by using precisely the fixed rational parameter at the endpoint
alpha=17/72. The final inequality is the exact integer check S167. -/
theorem qutrit_short_volume (n t : ℕ) (ht : t≤n) (hn : 17*n≤72*t) :
    binomialVolume 8 n t≤3^(4*t) := by
  let z : ℝ := 17/440
  let c : ℝ := 72/55
  have hz : 0<z := by norm_num [z]
  have hz1 : z≤1 := by norm_num [z]
  have hc : 1≤c := by norm_num [c]
  have he : 1+(8:ℝ)*z=c := by norm_num [z,c]
  have hv : z^t*(binomialVolume 8 n t:ℝ)≤c^n := by
    simpa only [Nat.cast_ofNat,he] using weighted_short_volume 8 n t ht z hz.le hz1
  have hraised := pow_le_pow_left₀ (show 0≤z^t*(binomialVolume 8 n t:ℝ) by positivity) hv 17
  rw [mul_pow,←pow_mul, ←pow_mul] at hraised
  have hexp : t*17=17*t := Nat.mul_comm _ _
  rw [hexp] at hraised
  have hstep : c^(n*17)≤c^(72*t) :=
    pow_le_pow_right₀ hc (by omega)
  have hnum : c^72≤z^17*(81:ℝ)^17 := by norm_num [c,z]
  have hnumt := pow_le_pow_left₀ (show 0≤c^72 by positivity) hnum t
  rw [←pow_mul,mul_pow,←pow_mul,←pow_mul] at hnumt
  have hpre := hraised.trans (hstep.trans hnumt)
  have hvle : (binomialVolume 8 n t:ℝ)^17≤(81:ℝ)^(17*t) :=
    le_of_mul_le_mul_left hpre (by positivity)
  have hvle' : (binomialVolume 8 n t:ℝ)≤(81:ℝ)^t := by
    rw [show 17*t=t*17 by omega,pow_mul] at hvle
    exact le_of_pow_le_pow_left₀ (by norm_num : (17:ℕ)≠0) (by positivity : 0≤(81:ℝ)^t) hvle
  have hlast : (81:ℝ)^t=(3:ℝ)^(4*t) := by rw [pow_mul]; norm_num
  rw [hlast] at hvle'
  exact_mod_cast hvle'

#print axioms QuantumFormalizations.HammingBound.qutrit_short_volume
end QuantumFormalizations.HammingBound

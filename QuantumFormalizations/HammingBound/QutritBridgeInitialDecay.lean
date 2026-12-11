module

public import QuantumFormalizations.HammingBound.VolumeDecay
public import Mathlib.Tactic

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

/-- Exact volume decay with the unrounded adjacent-weight multiplier. -/
theorem qutrit_binomialVolume_ratio_cleared (b n j : ℕ) (hj : j≤n) :
    (b:ℝ)*((n:ℝ)-j)*(binomialVolume b n j:ℝ) ≤
      ((j:ℝ)+1)*(binomialVolume b n (j+1):ℝ) := by
  rw [binomialVolume_succ_head]
  unfold binomialVolume
  push_cast
  rw [Finset.mul_sum, mul_add, Finset.mul_sum]
  refine (Finset.sum_le_sum ?_).trans (le_add_of_nonneg_right (by positivity))
  intro i hi
  have hij : i≤j := by have h := Finset.mem_range.mp hi; omega
  have hijn : i≤n := hij.trans hj
  have hrec : (binomialWeight b n (i+1):ℝ)*((i:ℝ)+1) =
      (binomialWeight b n i:ℝ)*(b:ℝ)*((n:ℝ)-i) := by
    have hh := binomialWeight_succ_mul b n i
    push_cast [Nat.cast_sub hijn] at hh
    exact_mod_cast hh
  have hi' : (i:ℝ)≤j := by exact_mod_cast hij
  have h₁ := mul_nonneg (show 0≤(b:ℝ)*(binomialWeight b n i:ℝ) by positivity)
      (sub_nonneg.mpr hi')
  have h₂ := mul_nonneg (show 0≤(binomialWeight b n (i+1):ℝ) by positivity)
      (sub_nonneg.mpr hi')
  nlinarith only [hrec,h₁,h₂]

/-- The first half-gap starting shell uses the tighter lower bridge length. -/
theorem qutrit_bridge_initial_one_ratio_scalar (v u : ℝ) (hv : 0<v) (hu : 0≤u)
    (hd : (440:ℝ)*u≤17*v) :
    (v+8*u)*(9*u)/(v-u)^2<1/2 := by
  have hw : 0<v-u := by linarith
  have hA : v+8*u≤(576/440:ℝ)*v := by linarith
  have hB : 9*u≤(153/440:ℝ)*v := by linarith
  have hC : (423/440:ℝ)*v≤v-u := by linarith
  have hn : (v+8*u)*(9*u)≤((576/440:ℝ)*v)*((153/440:ℝ)*v) :=
    mul_le_mul hA hB (by positivity) (by positivity)
  have hD : ((423/440:ℝ)*v)^2≤(v-u)^2 :=
    pow_le_pow_left₀ (by positivity) hC 2
  apply (div_lt_iff₀ (sq_pos_of_pos hw)).2
  nlinarith only [hn,hD,sq_pos_of_pos hv]

/-- The second half-gap starting shell; the weaker denominator bound
v−2u is already sufficient to obtain a strict one-half bound. -/
theorem qutrit_bridge_initial_two_ratio_scalar (v u z : ℝ) (hv : 0<v)
    (hu : 0≤u) (hz : 0≤z)
    (hd : (2132:ℝ)*u≤85*v) (he : (2132:ℝ)*z≤85*u) :
    (v+16*u+64*z)*(2*u+79*z)/(v-2*u+z)^2<1/2 := by
  have hZ : z≤((85/2132:ℝ)^2)*v := by linarith
  have hA : v+16*u+64*z≤(1+8*(85/2132:ℝ))^2*v := by nlinarith only [hZ,hd]
  have hB : 2*u+79*z≤(2*(85/2132:ℝ)+79*(85/2132:ℝ)^2)*v := by nlinarith only [hZ,hd]
  have hC : (1-2*(85/2132:ℝ))*v≤v-2*u+z := by linarith
  have hW : 0<v-2*u+z := by linarith
  have hn := mul_le_mul hA hB (show 0≤2*u+79*z by positivity) (by positivity)
  have hD : ((1-2*(85/2132:ℝ))*v)^2≤(v-2*u+z)^2 :=
    pow_le_pow_left₀ (by linarith) hC 2
  apply (div_lt_iff₀ (sq_pos_of_pos hW)).2
  nlinarith only [hn,hD,sq_pos_of_pos hv]

#print axioms qutrit_binomialVolume_ratio_cleared
#print axioms qutrit_bridge_initial_one_ratio_scalar
#print axioms qutrit_bridge_initial_two_ratio_scalar
end QuantumFormalizations.HammingBound

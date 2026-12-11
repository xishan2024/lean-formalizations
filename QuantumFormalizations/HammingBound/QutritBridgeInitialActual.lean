module

public import QuantumFormalizations.HammingBound.QutritBridgeInitialDecay
public import QuantumFormalizations.HammingBound.SecondRatio

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

private theorem qutrit_volume_pos_real (n t : ℕ) :
    0<(alignedVolume 7 n (t:ℤ):ℝ) := by
  rw [alignedVolume_eq_binomialVolume]
  have h : 0<binomialVolume 8 n t := by
    unfold binomialVolume
    refine lt_of_lt_of_le (show 0<binomialWeight 8 n 0 by simp [binomialWeight]) ?_
    exact Finset.single_le_sum (f := binomialWeight 8 n) (fun _ _ => Nat.zero_le _) (by simp)
  exact_mod_cast h

private theorem qutrit_alignedVolume_ratio_step (N j : ℕ) (h : j≤N) :
    8*((N:ℝ)-j)*(alignedVolume 7 N (j:ℤ):ℝ) ≤
      ((j:ℝ)+1)*(alignedVolume 7 N ((j+1:ℕ):ℤ):ℝ) := by
  rw [alignedVolume_eq_binomialVolume,alignedVolume_eq_binomialVolume]
  push_cast
  exact qutrit_binomialVolume_ratio_cleared 8 N j h

theorem qutrit_core_initial_one (n t : ℕ) (ht : 10≤t) (hlo : 72*t≤17*n) :
    0<(lloydAt 7 n 1 (t:ℤ):ℝ) ∧ overlapRatio 7 n 1 (t:ℤ)<1/2 := by
  let N := n-1
  let j := t-1
  let v : ℝ := alignedVolume 7 N (t:ℤ)
  let u : ℝ := alignedVolume 7 N (j:ℤ)
  have hn : n=N+1 := by dsimp [N]; omega
  have ht' : t=j+1 := by dsimp [j]; omega
  have hNj : (N:ℝ)-(j:ℝ)=(n:ℝ)-t := by
    dsimp [N,j]
    push_cast [Nat.cast_sub (show 1≤n by omega),Nat.cast_sub (show 1≤t by omega)]
    ring
  have htR : ((j:ℝ)+1)=(t:ℝ) := by exact_mod_cast ht'.symm
  have hbase := qutrit_alignedVolume_ratio_step N j (by dsimp [N,j]; omega)
  rw [←ht',hNj,htR] at hbase
  change 8*((n:ℝ)-t)*u≤(t:ℝ)*v at hbase
  have hrate : (72:ℝ)*t≤17*(n:ℝ) := by exact_mod_cast hlo
  have hu : 0≤u := by dsimp [u]; exact_mod_cast alignedVolume_nonneg 7 N (j:ℤ)
  have hv : 0<v := qutrit_volume_pos_real N t
  have hmass : (440:ℝ)*u≤17*v := by
    have hK : (440:ℝ)*t≤17*(8*((n:ℝ)-t)) := by linarith
    have hw := mul_le_mul_of_nonneg_right hK hu
    apply le_of_mul_le_mul_left _ (show 0<(t:ℝ) by exact_mod_cast (show 0<t by omega))
    nlinarith only [hbase,hw]
  have h := qutrit_bridge_initial_one_ratio_scalar v u hv hu hmass
  have hlag : (t:ℤ)-1=(j:ℤ) := by dsimp [j]; omega
  constructor
  · rw [hn,lloydAt_one,hlag]
    push_cast
    change 0<v-u
    linarith
  unfold overlapRatio
  rw [hn,alignedVolume_succ,overlapAt_one,lloydAt_one,hlag]
  push_cast
  simpa only [v,u] using h

theorem qutrit_core_initial_two (n t : ℕ) (ht : 10≤t) (hlo : 72*t≤17*n) :
    overlapRatio 7 n 2 (t:ℤ)<1/2 := by
  let N := n-2
  let j := t-1
  let i := t-2
  let v : ℝ := alignedVolume 7 N (t:ℤ)
  let u : ℝ := alignedVolume 7 N (j:ℤ)
  let z : ℝ := alignedVolume 7 N (i:ℤ)
  have hn : n=N+2 := by dsimp [N]; omega
  have hNj : (N:ℝ)-(j:ℝ)=(n:ℝ)-t-1 := by
    dsimp [N,j]
    push_cast [Nat.cast_sub (show 2≤n by omega),Nat.cast_sub (show 1≤t by omega)]
    ring
  have hNi : (N:ℝ)-(i:ℝ)=(n:ℝ)-t := by
    dsimp [N,i]
    push_cast [Nat.cast_sub (show 2≤n by omega),Nat.cast_sub (show 2≤t by omega)]
    ring
  have htj : j+1=t := by dsimp [j]; omega
  have hij : i+1=j := by dsimp [i,j]; omega
  have htjR : (j:ℝ)+1=(t:ℝ) := by exact_mod_cast htj
  have hijR : (i:ℝ)+1=(j:ℝ) := by exact_mod_cast hij
  have hjR : (j:ℝ)≤t := by exact_mod_cast (show j≤t by dsimp [j]; omega)
  have hbase := qutrit_alignedVolume_ratio_step N j (by dsimp [N,j]; omega)
  have hbase' := qutrit_alignedVolume_ratio_step N i (by dsimp [N,i]; omega)
  rw [htj,hNj,htjR] at hbase
  rw [hij,hNi,hijR] at hbase'
  change 8*((n:ℝ)-t-1)*u≤(t:ℝ)*v at hbase
  change 8*((n:ℝ)-t)*z≤(j:ℝ)*u at hbase'
  have hrate : (72:ℝ)*t≤17*(n:ℝ) := by exact_mod_cast hlo
  have htR : (10:ℝ)≤t := by exact_mod_cast ht
  have ht0 : 0<(t:ℝ) := by linarith
  have hu : 0≤u := by dsimp [u]; exact_mod_cast alignedVolume_nonneg 7 N (j:ℤ)
  have hz : 0≤z := by dsimp [z]; exact_mod_cast alignedVolume_nonneg 7 N (i:ℤ)
  have hv : 0<v := qutrit_volume_pos_real N t
  have hK : (2132:ℝ)*t≤85*(8*((n:ℝ)-t-1)) := by linarith
  have hmass : (2132:ℝ)*u≤85*v := by
    have hw := mul_le_mul_of_nonneg_right hK hu
    apply le_of_mul_le_mul_left _ ht0
    nlinarith only [hbase,hw]
  have hmass' : (2132:ℝ)*z≤85*u := by
    have hK' : (2132:ℝ)*t≤85*(8*((n:ℝ)-t)) := by linarith
    have hzK := mul_le_mul_of_nonneg_right hK' hz
    have huK := mul_le_mul_of_nonneg_right hjR hu
    apply le_of_mul_le_mul_left _ ht0
    nlinarith only [hbase',hzK,huK]
  have h := qutrit_bridge_initial_two_ratio_scalar v u z hv hu hz hmass hmass'
  have hjl : (t:ℤ)-1=(j:ℤ) := by dsimp [j]; omega
  have hil : (t:ℤ)-2=(i:ℤ) := by dsimp [i]; omega
  have hijl : (j:ℤ)-1=(i:ℤ) := by dsimp [i,j]; omega
  unfold overlapRatio
  rw [hn,overlapAt_two,lloydAt_two,show N+2=N+1+1 by omega,
    alignedVolume_succ 7 (N+1) (t:ℤ),alignedVolume_succ 7 N (t:ℤ),hjl,
    alignedVolume_succ 7 N (j:ℤ),hijl,hil]
  push_cast
  convert h using 1 <;> dsimp only [v,u,z] <;> ring_nf

#print axioms qutrit_core_initial_one
#print axioms qutrit_core_initial_two
end QuantumFormalizations.HammingBound

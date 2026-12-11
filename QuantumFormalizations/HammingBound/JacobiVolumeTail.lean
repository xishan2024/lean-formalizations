module

public import QuantumFormalizations.HammingBound.BalancedNodes

@[expose] public section

/-! Iterating the volume recurrence (S46) gives the geometric bound (S127)
on the ratio of ball volume to shell size. -/
namespace QuantumFormalizations.HammingBound

private noncomputable def V (b n j : ℕ) : ℝ := binomialVolume b n j
private noncomputable def W (b n j : ℕ) : ℝ := binomialWeight b n j
noncomputable def tailZeta (b n r : ℕ) : ℝ :=
  (r:ℝ)/((b:ℝ)*((n-r+1:ℕ):ℝ))

private theorem V_nonneg (b n j : ℕ) : 0 ≤ V b n j := by unfold V; positivity

private theorem tailZeta_nonneg (b n r : ℕ) : 0 ≤ tailZeta b n r := by
  unfold tailZeta
  positivity

private theorem volume_succ_tail (b n r j : ℕ) (hb : 0 < b)
    (hr : r ≤ n) (hj : j+1 ≤ r) :
    V b n j ≤ tailZeta b n r * V b n (j+1) := by
  have hnj : 0 < ((n-j:ℕ):ℝ) := by
    exact_mod_cast (show 0<n-j by omega)
  have hnr : 0 < ((n-r+1:ℕ):ℝ) := by positivity
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  have h := binomialVolume_decay_general b n j
  have hR : ((b:ℝ)*((n-j:ℕ):ℝ))*V b n j ≤ ((j:ℝ)+1)*V b n (j+1) := by
    unfold V
    exact_mod_cast h
  have h' : V b n j ≤ (((j:ℝ)+1)/((b:ℝ)*((n-j:ℕ):ℝ)))*V b n (j+1) := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (mul_pos hbR hnj)).2
    nlinarith only [hR]
  refine h'.trans (mul_le_mul_of_nonneg_right ?_ (V_nonneg _ _ _))
  unfold tailZeta
  have hc : ((j:ℝ)+1) ≤ r := by exact_mod_cast hj
  have hd : ((n-r+1:ℕ):ℝ) ≤ ((n-j:ℕ):ℝ) := by
    exact_mod_cast (show n-r+1≤n-j by omega)
  exact div_le_div₀ (by positivity) hc (mul_pos hbR hnr) (mul_le_mul_of_nonneg_left hd hbR.le)

private theorem volume_tail_iterate (b n r j : ℕ) (hb : 0 < b)
    (hr : r ≤ n) (hj : j ≤ r) :
    V b n (r-j) ≤ (tailZeta b n r)^j*V b n r := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hh := ih (by omega)
    have he : r-(j+1)+1=r-j := by omega
    have hs := volume_succ_tail b n r (r-(j+1)) hb hr (by omega)
    rw [he] at hs
    refine hs.trans ?_
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_left hh (tailZeta_nonneg _ _ _)).trans_eq (by ring)

private theorem volume_base_shell (b n r : ℕ) (hb : 0 < b)
    (hr : r ≤ n) (hz : tailZeta b n r<1) :
    V b n r ≤ W b n r/(1-tailZeta b n r) := by
  cases r with
  | zero => simp [V,W,binomialWeight,binomialVolume_zero,tailZeta]
  | succ u =>
    have h := volume_succ_tail b n (u+1) u hb hr le_rfl
    have hadd : V b n (u+1)=V b n u+W b n (u+1) := by
      unfold V W binomialVolume
      rw [Finset.sum_range_succ]
      push_cast
      rfl
    apply (le_div_iff₀ (by linarith : 0 < 1-tailZeta b n (u+1))).2
    nlinarith only [h,hadd]

/-- (S127), with an arbitrary nonzero alphabet weight b. -/
theorem volume_to_shell_geometric (b n r j : ℕ) (hb : 0 < b)
    (hr : r ≤ n) (hj : j ≤ r) (hz : tailZeta b n r<1) :
    (binomialVolume b (n+1) (r-j):ℝ) ≤
      (1+(b:ℝ)*tailZeta b n r)*(tailZeta b n r)^j *
        ((binomialWeight b n r:ℝ)/(1-tailZeta b n r)) := by
  have hbase := volume_base_shell b n r hb hr hz
  have hz0 := tailZeta_nonneg b n r
  have h₁ : V b (n+1) (r-j) ≤ (1+(b:ℝ)*tailZeta b n r)*V b n (r-j) := by
    cases he : r-j with
    | zero =>
      simp only [V,binomialVolume_zero,Nat.cast_one,mul_one]
      have h : 0≤(b:ℝ)*tailZeta b n r := mul_nonneg (by positivity) hz0
      linarith
    | succ u =>
      have h := volume_succ_tail b n r u hb hr (by omega)
      have hlen : V b (n+1) (u+1)=V b n (u+1)+(b:ℝ)*V b n u := by
        unfold V
        rw [binomialVolume_succ_length]
        push_cast
        rfl
      rw [hlen]
      have h' := mul_le_mul_of_nonneg_left h (show 0≤(b:ℝ) by positivity)
      nlinarith only [h']
  calc
    _ ≤ _ := h₁
    _ ≤ (1+(b:ℝ)*tailZeta b n r)*((tailZeta b n r)^j*V b n r) :=
      mul_le_mul_of_nonneg_left (volume_tail_iterate b n r j hb hr hj) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hbase (by positivity)

#print axioms QuantumFormalizations.HammingBound.volume_to_shell_geometric
end QuantumFormalizations.HammingBound

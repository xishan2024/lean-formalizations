module

public import QuantumFormalizations.HammingBound.JacobiImbalance

@[expose] public section

/-! Apply geometric tails to each local weight, then sum the exact
imbalance multiplicities. Scalar hypotheses are explicit and reusable
for both alphabet regimes. -/
namespace QuantumFormalizations.HammingBound

open scoped BigOperators

noncomputable def localOverlapInner (k N m c t : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (m+1), (m.choose p:ℝ) *
    (alignedVolume k (N+1) (min ((t:ℤ)-c-p) ((t:ℤ)-c-(m-p:ℕ))):ℝ)

theorem budget_imbalance (m c t p : ℕ) (hp : p≤m) (ht : c+(m+1)/2≤t) :
    min ((t:ℤ)-c-p) ((t:ℤ)-c-(m-p:ℕ)) =
      ((t-c-(m+1)/2:ℕ):ℤ)-(imbalanceDepth m p:ℤ) := by
  have hmid : min p (m-p)≤m/2 := by
    simp only [min_def]
    split <;> omega
  unfold imbalanceDepth
  simp only [min_def]
  split <;> split <;> omega

theorem localOverlapInner_bound (k N m c t : ℕ) (η L : ℝ)
    (ht : c+(m+1)/2≤t) (hN : t-c-(m+1)/2≤N)
    (hη : 0≤η) (hη1 : η<1)
    (hz : tailZeta (k+1) N (t-c-(m+1)/2)≤η)
    (hL : 1+((k:ℝ)+1)*tailZeta (k+1) N (t-c-(m+1)/2)≤L) :
    localOverlapInner k N m c t ≤
      ((m.choose (m/2):ℝ) * (binomialWeight (k+1) N (t-c-(m+1)/2):ℝ) *
        (L/(1-η))) * imbalanceSum η m := by
  let r := t-c-(m+1)/2
  let z := tailZeta (k+1) N r
  let W : ℝ := binomialWeight (k+1) N r
  let B : ℝ := m.choose (m/2)
  have hz0 : 0≤z := by dsimp [z,tailZeta]; positivity
  have hz1 : z<1 := lt_of_le_of_lt hz hη1
  have hW : 0≤W := by dsimp [W]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have hL0 : 0≤L := le_trans (by positivity : 0≤1+((k:ℝ)+1)*z) hL
  have hd : 0<1-η := sub_pos.mpr hη1
  have hdz : 0<1-z := sub_pos.mpr hz1
  have hquot : W/(1-z) ≤ W/(1-η) := by
    exact div_le_div_of_nonneg_left hW hd (by linarith only [hz])
  unfold localOverlapInner imbalanceSum
  change _ ≤ (B*W*(L/(1-η)))*_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hp' : p≤m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
  rw [budget_imbalance m c t p hp' ht]
  let j := imbalanceDepth m p
  have hchoose : (m.choose p:ℝ)≤B := by dsimp [B]; exact_mod_cast Nat.choose_le_middle p m
  have hpow : z^j≤η^j := pow_le_pow_left₀ hz0 hz j
  have hMp (a : ℤ) : 0≤(alignedVolume k (N+1) a:ℝ) := by
    exact_mod_cast alignedVolume_nonneg k (N+1) a
  change (m.choose p:ℝ)*(alignedVolume k (N+1) ((r:ℤ)-j):ℝ) ≤ (B*W*(L/(1-η)))*η^j
  by_cases hj : j≤r
  · have he : (r:ℤ)-j=((r-j:ℕ):ℤ) := by omega
    have hvol := volume_to_shell_geometric (k+1) N r j (by omega) hN hj hz1
    have hvol' : (alignedVolume k (N+1) ((r:ℤ)-j):ℝ) ≤
        (1+((k:ℝ)+1)*z)*z^j*(W/(1-z)) := by
      rw [he]
      have hh := alignedVolume_eq_binomialVolume k (N+1) (r-j)
      have hhR : (alignedVolume k (N+1) ((r-j:ℕ):ℤ):ℝ) =
          (binomialVolume (k+1) (N+1) (r-j):ℝ) := by exact_mod_cast hh
      rw [hhR]
      push_cast at hvol
      exact hvol
    calc
      _ ≤ B*(alignedVolume k (N+1) ((r:ℤ)-j):ℝ) := mul_le_mul_of_nonneg_right hchoose (hMp _)
      _ ≤ B*((1+((k:ℝ)+1)*z)*z^j*(W/(1-z))) := mul_le_mul_of_nonneg_left hvol' hB
      _ ≤ B*(L*η^j*(W/(1-η))) := by
        apply mul_le_mul_of_nonneg_left _ hB
        have hmul := mul_le_mul hL hpow (pow_nonneg hz0 _) hL0
        exact mul_le_mul hmul hquot (div_nonneg hW hdz.le) (mul_nonneg hL0 (pow_nonneg hη _))
      _ = _ := by ring
  · have hneg : (r:ℤ)-j<0 := by omega
    rw [alignedVolume_neg _ _ _ hneg]
    push_cast
    simp only [mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hB hW) (div_nonneg hL0 hd.le)) (pow_nonneg hη _)

#print axioms QuantumFormalizations.HammingBound.localOverlapInner_bound
end QuantumFormalizations.HammingBound

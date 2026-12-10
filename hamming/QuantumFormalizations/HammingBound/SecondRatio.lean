import QuantumFormalizations.HammingBound.FirstRatio

/-! Second initial-separation ratio bound (S152), for radius at least two. -/
namespace QuantumFormalizations.HammingBound

private theorem critical_weight_relation (k j : ℕ) :
    (3*(k+1)) * binomialWeight (k+1) (4*j+7) (j+1) =
      binomialWeight (k+1) (4*j+7) (j+2) := by
  have h := binomialWeight_succ_mul (k+1) (4*j+7) (j+1)
  rw [show 4*j+7-(j+1) = 3*(j+2) by omega] at h
  have he :
      binomialWeight (k+1) (4*j+7) (j+2) * (j+2) =
      (3*(k+1)*binomialWeight (k+1) (4*j+7) (j+1)) * (j+2) := by
    calc
      _ = binomialWeight (k+1) (4*j+7) (j+1)*(k+1)*(3*(j+2)) := h
      _ = _ := by ring
  exact (Nat.eq_of_mul_eq_mul_right (by omega) he).symm

private theorem second_normalized (Q x y : ℝ) (hq : 2 ≤ Q)
    (hx : x ≤ 1/(3*Q-4)) (hy : y ≤ 1/(3*(Q-1)*(3*Q-4)))
    (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) :
    (1+(2*Q-1)*x+(Q-1)^2*y) * (2*x+(Q^2-2)*y) /
          ((3*Q-4)/(3*(Q-1)))^2 ≤
      16*(Q-1)^2*(Q^2+6*Q-8)/(3*Q-4)^4 := by
  have hd : 0 < 3*Q-4 := by linarith
  have hb : 0 < Q-1 := by linarith
  have hc : 0 ≤ Q^2-2 := by nlinarith
  have hV : 1+(2*Q-1)*x+(Q-1)^2*y ≤ 16*(Q-1)/(3*(3*Q-4)) := by
    calc
      _ ≤ 1+(2*Q-1)*(1/(3*Q-4))+(Q-1)^2*(1/(3*(Q-1)*(3*Q-4))) :=
        add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hx (by linarith)) 1)
          (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
      _ = _ := by field_simp [hd.ne', hb.ne']; ring
  have hC : 2*x+(Q^2-2)*y ≤ (Q^2+6*Q-8)/(3*(Q-1)*(3*Q-4)) := by
    calc
      _ ≤ 2*(1/(3*Q-4))+(Q^2-2)*(1/(3*(Q-1)*(3*Q-4))) :=
        add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num))
          (mul_le_mul_of_nonneg_left hy hc)
      _ = _ := by field_simp [hd.ne', hb.ne']; ring
  have hC0 : 0 ≤ 2*x+(Q^2-2)*y := add_nonneg (mul_nonneg (by norm_num) hx0) (mul_nonneg hc hy0)
  exact initialRatio_two Q _ _ hq hC0 hV hC

theorem overlapRatio_second (k j : ℕ) :
    overlapRatio k (4*(j+2)+1) 2 ((j+2:ℕ):ℤ) ≤
      16*(((k:ℝ)+2)-1)^2*(((k:ℝ)+2)^2+6*((k:ℝ)+2)-8)/(3*((k:ℝ)+2)-4)^4 := by
  let n := 4*j+7
  let a : ℤ := ((j+2:ℕ):ℤ)
  let Q : ℝ := (k:ℝ)+2
  let z : ℝ := (alignedVolume k n (j:ℤ):ℝ)
  let u : ℝ := (alignedVolume k n ((j+1:ℕ):ℤ):ℝ)
  let v : ℝ := (alignedVolume k n a:ℝ)
  let w : ℝ := v-u
  let x : ℝ := u/w
  let y : ℝ := z/w
  have hq : 2 ≤ Q := by dsimp [Q]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hd : 0 < 3*Q-4 := by linarith
  have hb : 0 < Q-1 := by linarith
  have hu0 : 0 ≤ u := by dsimp [u]; exact_mod_cast alignedVolume_nonneg k n ((j+1:ℕ):ℤ)
  have hz0 : 0 ≤ z := by dsimp [z]; exact_mod_cast alignedVolume_nonneg k n (j:ℤ)
  have hv : 3*(Q-1)*u ≤ v := by
    have hh := alignedVolume_decay_critical k n (j+1) (by dsimp [n]; omega)
    have hh' : (3:ℝ)*((k:ℝ)+1)*(alignedVolume k n ((j+1:ℕ):ℤ):ℝ) ≤
        (alignedVolume k n ((j+2:ℕ):ℤ):ℝ) := by exact_mod_cast hh
    dsimp [Q,u,v,a]; convert hh' using 1 <;> ring
  have hzu : 3*(Q-1)*z ≤ u := by
    have hh := alignedVolume_decay_critical k n j (by dsimp [n]; omega)
    have hh' : (3:ℝ)*((k:ℝ)+1)*(alignedVolume k n (j:ℤ):ℝ) ≤
        (alignedVolume k n ((j+1:ℕ):ℤ):ℝ) := by exact_mod_cast hh
    dsimp [Q,z,u]; convert hh' using 1 <;> ring
  have hwt : w = (binomialWeight (k+1) n (j+2):ℝ) := by
    dsimp [w,v,u,a]
    exact_mod_cast aligned_weight_int k n (j+1)
  have hw : 0 < w := by
    rw [hwt]
    have hpos : 0 < binomialWeight (k+1) n (j+2) := by
      unfold binomialWeight
      exact Nat.mul_pos (Nat.choose_pos (by dsimp [n]; omega)) (Nat.pow_pos (by omega))
    exact_mod_cast hpos
  have hwu : (3*Q-4)*u ≤ w := by dsimp [w]; nlinarith
  have hx : x ≤ 1/(3*Q-4) := by
    apply (div_le_div_iff₀ hw hd).2
    simpa [mul_comm] using hwu
  have hy : y ≤ 1/(3*(Q-1)*(3*Q-4)) := by
    apply (div_le_div_iff₀ hw (by positivity)).2
    have h := mul_le_mul_of_nonneg_right hzu hd.le
    nlinarith
  have hwprev : u-z = (binomialWeight (k+1) n (j+1):ℝ) := by
    dsimp [u,z]
    exact_mod_cast aligned_weight_int k n j
  have hwrel : 3*(Q-1)*(u-z) = w := by
    rw [hwprev,hwt]
    have hh : (3:ℝ)*((k:ℝ)+1)*(binomialWeight (k+1) n (j+1):ℝ) =
        (binomialWeight (k+1) n (j+2):ℝ) := by exact_mod_cast critical_weight_relation k j
    dsimp [Q]; convert hh using 1 <;> ring
  have hll : w-(u-z) = w*((3*Q-4)/(3*(Q-1))) := by
    have h : u-z = w/(3*(Q-1)) := (eq_div_iff (by positivity)).2 (by linarith only [hwrel])
    rw [h]; field_simp [hb.ne']; ring
  have ha1 : a-1 = ((j+1:ℕ):ℤ) := by dsimp [a]; omega
  have ha2 : a-2 = (j:ℤ) := by dsimp [a]; omega
  have haa : a-1-1 = (j:ℤ) := by omega
  have hlen : 4*(j+2)+1 = n+2 := by dsimp [n]; omega
  rw [hlen]
  change overlapRatio k (n+2) 2 a ≤ _
  rw [overlapRatio, overlapAt_two k n a, lloydAt_two k n a]
  rw [show n+2 = (n+1)+1 by omega, alignedVolume_succ k (n+1) a,
    alignedVolume_succ k n a, alignedVolume_succ k n (a-1), ha1, ha2]
  try rw [haa]
  push_cast
  have hnorm : (((v+((k:ℝ)+1)*u)+((k:ℝ)+1)*(u+((k:ℝ)+1)*z)) *
      (2*u+(((k:ℝ)+2)^2-2)*z))/( (v-u-(u-z))^2) =
      (1+(2*Q-1)*x+(Q-1)^2*y)*(2*x+(Q^2-2)*y)/((3*Q-4)/(3*(Q-1)))^2 := by
    change _ / (w-(u-z))^2 = _
    rw [hll]
    dsimp [x,y,Q] at *
    have hQ : (3:ℝ)*((k:ℝ)+2)-4 ≠ 0 := hd.ne'
    have hB : ((k:ℝ)+2)-1 ≠ 0 := hb.ne'
    have hw0 : w ≠ 0 := hw.ne'
    field_simp [hQ,hB,hw0]
    simp only [w]
    ring
  rw [show (j:ℤ)+1-1 = (j:ℤ) by omega]
  change ((((v+((k:ℝ)+1)*u)+((k:ℝ)+1)*(u+((k:ℝ)+1)*z)) *
      (2*u+(((k:ℝ)+2)^2-2)*z))/( (v-u-(u-z))^2)) ≤ _
  rw [hnorm]
  exact second_normalized Q x y hq hx hy (div_nonneg hu0 hw.le) (div_nonneg hz0 hw.le)

#print axioms QuantumFormalizations.HammingBound.overlapRatio_second
end QuantumFormalizations.HammingBound

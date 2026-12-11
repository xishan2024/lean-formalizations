module

public import QuantumFormalizations.HammingBound.BinaryLength

@[expose] public section

namespace QuantumFormalizations.HammingBound

private theorem binaryVolume_shell (m j : ℕ) :
    alignedVolume 2 m ((j+1:ℕ):ℤ) - alignedVolume 2 m (j:ℤ) =
      (binomialWeight 3 m (j+1):ℤ) := by
  rw [alignedVolume_eq_binomialVolume,alignedVolume_eq_binomialVolume]
  simp only [binomialVolume, Finset.sum_range_succ, Nat.cast_add]
  ring

/-- Separation one at and above the critical length in the binary case. -/
theorem binary_ratio_sep_one (m j : ℕ) (hm : 6*(j+1)-2 ≤ m) :
    overlapRatio 2 (m+1) 1 ((j+1:ℕ):ℤ) ≤ 1 := by
  let v : ℝ := alignedVolume 2 m (j:ℤ)
  let w : ℝ := binomialWeight 3 m (j+1)
  have hv : 0 ≤ v := by
    dsimp [v]
    exact_mod_cast alignedVolume_nonneg 2 m (j:ℤ)
  have hw : 0 < w := by
    have hh : 0 < binomialWeight 3 m (j+1) := by
      unfold binomialWeight
      exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
    dsimp [w]
    exact_mod_cast hh
  have hV : (alignedVolume 2 m ((j+1:ℕ):ℤ):ℝ) = w+v := by
    have h := congrArg (fun x : ℤ => (x:ℝ)) (binaryVolume_shell m j)
    push_cast at h
    simp only [w,v,Nat.cast_add,Nat.cast_one]
    linarith only [h]
  have hB : 11*v ≤ w := by
    have h := binomialVolume_decay 3 m j 4 (by omega)
    have h' : 12*(binomialVolume 3 m j:ℝ) ≤ (binomialVolume 3 m (j+1):ℝ) := by
      exact_mod_cast h
    have he : (binomialVolume 3 m (j+1):ℝ) = w+v := by
      simpa only [alignedVolume_eq_binomialVolume, Int.cast_natCast] using hV
    have hv' : v=(binomialVolume 3 m j:ℝ) := by simp [v, alignedVolume_eq_binomialVolume]
    linarith only [h',he,hv']
  have hcast : ((j+1:ℕ):ℤ)-1 = (j:ℤ) := by omega
  rw [overlapRatio, alignedVolume_succ, overlapAt_one, lloydAt_one, hcast]
  push_cast
  have hV' : (alignedVolume 2 m ((j:ℤ)+1):ℝ) = w+v := by simpa only [Nat.cast_add,Nat.cast_one] using hV
  rw [hV']
  change (w+v+3*v)*(4*v)/(w+v-v)^2 ≤ 1
  rw [add_sub_cancel_right]
  apply (div_le_iff₀ (sq_pos_of_pos hw)).2
  have h₁ : w+v+3*v ≤ (15/11:ℝ)*w := by linarith
  have h₂ : 4*v ≤ (4/11:ℝ)*w := by linarith
  have hp := mul_le_mul h₁ h₂ (by positivity : 0 ≤ 4*v) (by positivity : 0 ≤ (15/11:ℝ)*w)
  nlinarith only [hp,sq_nonneg w]


/-- Separation two at and above the critical length, at radius at least two. -/
theorem binary_ratio_sep_two (m j : ℕ) (hm : 6*(j+2)-3 ≤ m) :
    overlapRatio 2 (m+2) 2 ((j+2:ℕ):ℤ) ≤ 1 := by
  let A : ℝ := alignedVolume 2 m ((j+1:ℕ):ℤ)
  let B : ℝ := alignedVolume 2 m (j:ℤ)
  let T : ℝ := binomialWeight 3 m (j+2)
  let H : ℝ := binomialWeight 3 m (j+1)
  have hA : 0 ≤ A := by dsimp [A]; exact_mod_cast alignedVolume_nonneg 2 m _
  have hB : 0 ≤ B := by dsimp [B]; exact_mod_cast alignedVolume_nonneg 2 m _
  have hT : 0 < T := by
    have hh : 0 < binomialWeight 3 m (j+2) := by
      unfold binomialWeight
      exact Nat.mul_pos (Nat.choose_pos (by omega)) (by positivity)
    dsimp [T]
    exact_mod_cast hh
  have hAc : A = (binomialVolume 3 m (j+1):ℝ) := by
    dsimp only [A]
    rw [alignedVolume_eq_binomialVolume]
    norm_num
  have hBc : B = (binomialVolume 3 m j:ℝ) := by simp [B,alignedVolume_eq_binomialVolume]
  have he (a : ℕ) :
      (alignedVolume 2 m ((a+1:ℕ):ℤ):ℝ) =
        (binomialWeight 3 m (a+1):ℝ) + (alignedVolume 2 m (a:ℤ):ℝ) := by
    have h := congrArg (fun x : ℤ => (x:ℝ)) (binaryVolume_shell m a)
    push_cast at h ⊢
    linarith only [h]
  have hVA : (alignedVolume 2 m ((j+2:ℕ):ℤ):ℝ) = T+A := by
    exact he (j+1)
  have hAB : A-B=H := by
    have h := he j
    change A=H+B at h
    linarith only [h]
  have hAT : 11*A ≤ T := by
    have h := binomialVolume_decay 3 m (j+1) 4 (by omega)
    have h' : 12*(binomialVolume 3 m (j+1):ℝ) ≤ (binomialVolume 3 m (j+2):ℝ) := by exact_mod_cast h
    have h'' : (binomialVolume 3 m (j+2):ℝ)=T+A := by
      simpa only [alignedVolume_eq_binomialVolume, Int.cast_natCast] using hVA
    linarith only [h',h'',hAc]
  have hBA : 12*B ≤ A := by
    have h := binomialVolume_decay 3 m j 4 (by omega)
    rw [hAc,hBc]
    exact_mod_cast h
  have hHT : 12*H ≤ T := by
    have h := binomialWeight_lower 3 m (j+1) 4 (by omega)
    dsimp [H,T]
    exact_mod_cast h
  let a : ℤ := ((j+2:ℕ):ℤ)
  have ha₁ : a-1 = ((j+1:ℕ):ℤ) := by dsimp [a]; omega
  have ha₂ : a-2 = (j:ℤ) := by dsimp [a]; omega
  have hin : (alignedVolume 2 (m+2) a:ℝ)=T+7*A+9*B := by
    rw [show m+2=(m+1)+1 by omega,alignedVolume_succ,alignedVolume_succ,alignedVolume_succ]
    rw [ha₁,show ((j+1:ℕ):ℤ)-1 = (j:ℤ) by omega]
    push_cast
    change (alignedVolume 2 m a:ℝ) + 3*A + 3*(A+3*B) = _
    change (alignedVolume 2 m a:ℝ) = T+A at hVA
    rw [hVA]
    ring
  have hC : (overlapAt 2 (m+2) 2 a a:ℝ)=2*A+14*B := by
    rw [overlapAt_two,ha₁,ha₂]
    push_cast
    change 2*A+14*B=_
    ring
  have hL : (lloydAt 2 (m+2) 2 a:ℝ)=T-H := by
    rw [lloydAt_two,ha₁,ha₂]
    push_cast
    change (alignedVolume 2 m a:ℝ)-A-(A-B)=T-H
    change (alignedVolume 2 m a:ℝ)=T+A at hVA
    rw [hVA,hAB]
    ring
  change overlapRatio 2 (m+2) 2 a ≤ 1
  rw [overlapRatio,hin,hC,hL]
  have hp : 0<T-H := by linarith only [hHT,hT]
  apply (div_le_iff₀ (sq_pos_of_pos hp)).2
  have hvol : T+7*A+9*B ≤ 2*T := by linarith only [hAT,hBA,hA]
  have hc : 2*A+14*B≤(4/11:ℝ)*T := by linarith only [hAT,hBA,hA]
  have hprod := mul_le_mul hvol hc (by positivity : 0 ≤ 2*A+14*B)
    (by positivity : 0 ≤ 2*T)
  have hll : (11/12:ℝ)*T ≤ T-H := by linarith only [hHT]
  have hsq := mul_le_mul hll hll (by positivity : 0 ≤ (11/12:ℝ)*T) hp.le
  nlinarith only [hprod,hsq,mul_self_nonneg T]

#print axioms binary_ratio_sep_one
#print axioms binary_ratio_sep_two
end QuantumFormalizations.HammingBound

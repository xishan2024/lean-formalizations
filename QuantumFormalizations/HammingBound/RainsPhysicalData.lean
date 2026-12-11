module

public import QuantumFormalizations.HammingBound.PhysicalFramePolynomial
public import QuantumFormalizations.HammingBound.RainsShadowFrame
public import QuantumFormalizations.HammingBound.RainsHomogeneous

@[expose] public section

namespace QuantumFormalizations.HammingBound
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option linter.unusedSectionVars false

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]

private theorem rains_div_form (n : ℕ) (a : ℕ → ℝ) (x y k : ℝ) :
    rainsForm n (fun j => a j / k) x y = rainsForm n a x y / k := by
  unfold rainsForm
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem rains_sub_form (n : ℕ) (a b : ℕ → ℝ) (x y : ℝ) :
    rainsForm n (fun j => a j - b j) x y = rainsForm n a x y - rainsForm n b x y := by
  unfold rainsForm
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Coefficients of the anti-invariant normalized enumerator A−B/K. -/
def rainsPhysicalF {n : ℕ} (U : Matrix (Fin n → Fin 2) κ ℂ) (j : ℕ) : ℝ :=
  codeNormA n U j - codeNormB n U j / (Fintype.card κ : ℝ)

/-- Shadow coefficients are explicitly sums of nonnegative trace terms. -/
def rainsPhysicalShadow {n : ℕ} (U : Matrix (Fin n → Fin 2) κ ℂ) (j : ℕ) : ℝ :=
  (∑ o ∈ frameShell (Fin 2) n j, canonicalFrameWeight o *
    (globalFrameMatrix n o * (U * Uᴴ) * (globalFrameMatrix n o)ᴴ *
      shadowFlip (U * Uᴴ)).trace.re) / (Fintype.card κ : ℝ)^2

theorem rainsPhysicalShadow_nonneg {n : ℕ} (U : Matrix (Fin n → Fin 2) κ ℂ) (j : ℕ) :
    0 ≤ rainsPhysicalShadow U j := by
  apply div_nonneg _ (sq_nonneg _)
  apply Finset.sum_nonneg
  intro o _
  exact mul_nonneg (by unfold canonicalFrameWeight; positivity) (shadowBTerm_nonneg U o)

theorem rainsPhysicalF_zero_pos {n : ℕ} (U : Matrix (Fin n → Fin 2) κ ℂ)
    (hK : 2 ≤ Fintype.card κ) (hU : Uᴴ * U = 1) :
    0 < rainsPhysicalF U 0 := by
  have hK' : (2:ℝ) ≤ Fintype.card κ := by exact_mod_cast hK
  have hpos : (0:ℝ) < Fintype.card κ := by linarith
  obtain ⟨hA,hB⟩ := canonicalFrame_normalized_zero (Fin 2) n U hU
  unfold rainsPhysicalF codeNormA codeNormB
  rw [hA,hB]
  apply sub_pos.mpr
  exact (div_lt_one hpos).2 (by linarith)

theorem rainsPhysicalF_low_nonneg {n d j : ℕ} (U : Matrix (Fin n → Fin 2) κ ℂ)
    (hK : 2 ≤ Fintype.card κ) (hU : Uᴴ * U = 1)
    (hd : quantumCodeDistanceAtLeast n d U) (_hjn : j ≤ n) (hjd : j < d) :
    0 ≤ rainsPhysicalF U j := by
  have hK' : (2:ℝ) ≤ Fintype.card κ := by exact_mod_cast hK
  have hpos : (0:ℝ) < Fintype.card κ := by linarith
  have hab : codeNormA n U j = codeNormB n U j := by
    apply normalized_frame_eq_of_KL U hU
    intro o ho
    have hw : (frameSupport o).card = j := (Finset.mem_filter.mp ho).2
    exact hd _ (hw ▸ hjd) _ (frameOperator_supported n o)
  have ha : 0 ≤ codeNormA n U j :=
    (normalized_frame_nonneg_le U (globalFrameMatrix n) canonicalFrameWeight
      (frameShell (Fin 2) n j) (fun o _ => by unfold canonicalFrameWeight; positivity)).1
  unfold rainsPhysicalF
  rw [← hab]
  apply sub_nonneg.mpr
  apply (div_le_iff₀ hpos).2
  simpa using mul_le_mul_of_nonneg_left (show (1:ℝ) ≤ Fintype.card κ by linarith) ha

private theorem rainsA_eval {n : ℕ} (U : Matrix (Fin n → Fin 2) κ ℂ) (x y : ℝ) :
    rainsForm n (codeNormA n U) x y =
      (frameTraceA n (U*Uᴴ) (U*Uᴴ) x y).re / (Fintype.card κ:ℝ)^2 := by
  rw [frameTraceA_shell_re n _ (by simp [Matrix.conjTranspose_mul])]
  change rainsForm n (fun j => canonicalRawA n (U*Uᴴ) j / (Fintype.card κ:ℝ)^2) x y = _
  rw [rains_div_form]
  congr 1
  unfold rainsForm canonicalRawA
  simp only [mul_assoc]

private theorem rainsB_eval {n : ℕ} (U : Matrix (Fin n → Fin 2) κ ℂ) (x y : ℝ) :
    rainsForm n (fun j => codeNormB n U j / (Fintype.card κ:ℝ)) x y =
      (frameTraceB n (U*Uᴴ) (U*Uᴴ) x y).re / (Fintype.card κ:ℝ)^2 := by
  rw [frameTraceB_shell_re n]
  change rainsForm n (fun j => canonicalRawB n (U*Uᴴ) j / (Fintype.card κ:ℝ) / (Fintype.card κ:ℝ)) x y = _
  simp_rw [div_div, ←pow_two]
  rw [rains_div_form]
  congr 1
  unfold rainsForm canonicalRawB
  simp only [mul_assoc]

private theorem rainsFrameTraceB_half {n : ℕ}
    (P : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ) (x y : ℂ) :
    frameTraceB n P P x y = frameTraceA n P P ((x+3*y)/2) ((x-y)/2) := by
  have hh := weighted_frame_macwilliams_forward n P P ((x + 3*y)/4) ((x-y)/4)
  simp only [Fintype.card_fin,Nat.cast_ofNat] at hh
  have hx : (x+3*y)/4 + ((2:ℂ)^2-1)*((x-y)/4) = x := by ring
  have hy : (x+3*y)/4 - (x-y)/4 = y := by ring
  rw [hx,hy] at hh
  rw [hh]
  have hx' : (x+3*y)/4 = (1/2:ℂ)*((x+3*y)/2) := by ring
  have hy' : (x-y)/4 = (1/2:ℂ)*((x-y)/2) := by ring
  rw [hx',hy',binaryFrameTraceA_scale,← mul_assoc,← mul_pow]
  norm_num

theorem rainsPhysicalB_T {n : ℕ} (U : Matrix (Fin n → Fin 2) κ ℂ) (x y : ℝ) :
    rainsForm n (fun j => codeNormB n U j / (Fintype.card κ:ℝ)) x y =
      rainsForm n (codeNormA n U) ((x+3*y)/2) ((x-y)/2) := by
  rw [rainsB_eval,rainsA_eval,rainsFrameTraceB_half]
  push_cast
  rfl

private theorem rainsPhysicalF_eval {n : ℕ} (U : Matrix (Fin n → Fin 2) κ ℂ) (x y : ℝ) :
    rainsForm n (rainsPhysicalF U) x y =
      rainsForm n (codeNormA n U) x y -
        rainsForm n (codeNormA n U) ((x+3*y)/2) ((x-y)/2) := by
  unfold rainsPhysicalF
  rw [rains_sub_form,rainsPhysicalB_T]

theorem rainsPhysicalF_anti {n : ℕ} (U : Matrix (Fin n → Fin 2) κ ℂ) (x y : ℝ) :
    rainsForm n (rainsPhysicalF U) ((x+3*y)/2) ((x-y)/2) =
      -rainsForm n (rainsPhysicalF U) x y := by
  rw [rainsPhysicalF_eval,rainsPhysicalF_eval]
  have hx : ((x+3*y)/2+3*((x-y)/2))/2 = x := by ring
  have hy : ((x+3*y)/2-(x-y)/2)/2 = y := by ring
  rw [hx,hy, neg_sub]

private theorem rainsShadow_eval {n : ℕ} (U : Matrix (Fin n → Fin 2) κ ℂ) (x y : ℝ) :
    rainsForm n (rainsPhysicalShadow U) x y =
      (frameTraceB n (U*Uᴴ) (shadowFlip (U*Uᴴ)) x y).re / (Fintype.card κ:ℝ)^2 := by
  unfold rainsPhysicalShadow
  rw [rains_div_form]
  congr 1
  rw [frameTraceB_weighted_traces]
  unfold rainsForm
  simp only [mul_assoc,Finset.sum_mul]
  rw [sum_frame_shells]
  have hsum (f : (Fin n → Option (Fin 2 × Fin 2)) → ℂ) :
      (∑ o, f o).re = ∑ o, (f o).re := map_sum Complex.reAddGroupHom f Finset.univ
  rw [hsum]
  apply Finset.sum_congr rfl
  intro o _
  let j := (frameSupport o).card
  let z := (globalFrameMatrix n o * ((U * Uᴴ) * ((globalFrameMatrix n o)ᴴ * shadowFlip (U * Uᴴ)))).trace
  have hp : ((1/(Fintype.card (Fin 2):ℝ))^j*(x^(n-j)*y^j):ℝ) =
      x^(n-j)*(y/(Fintype.card (Fin 2):ℝ))^j := by rw [div_pow,div_pow,one_pow]; ring
  have hcast : (x:ℂ)^(n-j)*((y:ℂ)/(Fintype.card (Fin 2):ℂ))^j =
      (((1/(Fintype.card (Fin 2):ℝ))^j*(x^(n-j)*y^j):ℝ):ℂ) := by
    rw [hp]
    push_cast
    rfl
  change canonicalFrameWeight o * (z.re*(x^(n-j)*y^j)) =
    ((x:ℂ)^(n-j)*(((y:ℂ)/(Fintype.card (Fin 2):ℂ))^j*z)).re
  conv_rhs =>
    arg 1
    rw [←mul_assoc,hcast]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    canonicalFrameWeight]
  ring

theorem rainsPhysicalShadow_V {n : ℕ} (U : Matrix (Fin n → Fin 2) κ ℂ) (x y : ℝ) :
    rainsForm n (rainsPhysicalShadow U) x y =
      rainsForm n (codeNormA n U) ((x+3*y)/2) ((y-x)/2) := by
  rw [rainsShadow_eval,rainsA_eval,shadowFrameTraceB_half]
  push_cast
  rfl

theorem rainsPhysicalF_shadow_diff {n : ℕ} (U : Matrix (Fin n → Fin 2) κ ℂ) (x y : ℝ) :
    rainsForm n (rainsPhysicalF U) ((x+3*y)/2) ((y-x)/2) =
      rainsForm n (rainsPhysicalShadow U) x y -
        rainsForm n (rainsPhysicalShadow U) (-x) y := by
  rw [rainsPhysicalF_eval,rainsPhysicalShadow_V,rainsPhysicalShadow_V]
  have hx : ((x+3*y)/2+3*((y-x)/2))/2 = (-x+3*y)/2 := by ring
  have hy : ((x+3*y)/2-(y-x)/2)/2 = (y- -x)/2 := by ring
  rw [hx,hy]

#print axioms rainsPhysicalF_low_nonneg
#print axioms rainsPhysicalF_zero_pos
#print axioms rainsPhysicalF_anti
#print axioms rainsPhysicalF_shadow_diff
#print axioms rainsPhysicalShadow_nonneg
end
end QuantumFormalizations.HammingBound

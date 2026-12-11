module

public import QuantumFormalizations.HammingBound.LengthPropagation

@[expose] public section

/-! Compare the reduction of a Hamming ball radius at two lengths.
This is the per-local-type ingredient in (S43)-(S44). -/
namespace QuantumFormalizations.HammingBound

noncomputable def priorBall (b n : ℕ) : ℕ → ℝ
  | 0 => 0
  | j+1 => (binomialVolume b n j : ℝ)

noncomputable def priorShellRatio (b n j : ℕ) : ℝ :=
  priorBall b n j / (binomialWeight b n j : ℝ)

private theorem weight_pos (b n j : ℕ) (hb : 0 < b) (hj : j ≤ n) :
    0 < (binomialWeight b n j:ℝ) := by
  have h : 0 < binomialWeight b n j := Nat.mul_pos (Nat.choose_pos hj) (Nat.pow_pos hb)
  exact_mod_cast h

private theorem ball_eq_prior_add_shell (b n j : ℕ) :
    (binomialVolume b n j:ℝ) = priorBall b n j + (binomialWeight b n j:ℝ) := by
  cases j with
  | zero => simp [binomialVolume_zero, priorBall, binomialWeight]
  | succ j =>
    change (binomialVolume b n (j+1):ℝ) = (binomialVolume b n j:ℝ)+(binomialWeight b n (j+1):ℝ)
    have h : binomialVolume b n (j+1) = binomialVolume b n j + binomialWeight b n (j+1) := by
      unfold binomialVolume
      rw [Finset.sum_range_succ]
    exact_mod_cast h

theorem priorShellRatio_nonneg (b n j : ℕ) : 0 ≤ priorShellRatio b n j := by
  cases j <;> simp [priorShellRatio, priorBall] <;> positivity

private theorem priorShellRatio_succ (b n j : ℕ) (hb : 0 < b) (hj : j+1 ≤ n) :
    priorShellRatio b n (j+1) = (1+priorShellRatio b n j) *
      (((j:ℝ)+1)/((b:ℝ)*((n-j:ℕ):ℝ))) := by
  have h₀ := weight_pos b n j hb (by omega)
  have h₁ := weight_pos b n (j+1) hb hj
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  have hnj : 0 < ((n-j:ℕ):ℝ) := by
    have hi : 0 < n-j := by omega
    exact_mod_cast hi
  have hr : (binomialWeight b n (j+1):ℝ)*((j:ℝ)+1) =
       (binomialWeight b n j:ℝ)*(b:ℝ)*((n-j:ℕ):ℝ) := by
    exact_mod_cast binomialWeight_succ_mul b n j
  change (binomialVolume b n j:ℝ)/(binomialWeight b n (j+1):ℝ) = _
  rw [ball_eq_prior_add_shell]
  unfold priorShellRatio
  field_simp [h₀.ne', h₁.ne', hbR.ne', hnj.ne']
  nlinarith only [congrArg (fun z : ℝ => z*(priorBall b n j+(binomialWeight b n j : ℝ))) hr]

/-- The volume-to-last-shell ratio is ordered when increasing radius by h
and simultaneously increasing length by at most 2h. -/
theorem priorShellRatio_compare (b N M r h : ℕ) (hb : 0 < b)
    (hNm : M ≤ N+2*h) (hN : 2*r ≤ N) (hM : 2*(r+h) ≤ M) :
    priorShellRatio b N r ≤ priorShellRatio b M (r+h) := by
  induction r with
  | zero =>
    simpa [priorShellRatio, priorBall] using priorShellRatio_nonneg b M h
  | succ r ih =>
    have hi := ih (by omega) (by omega)
    rw [priorShellRatio_succ b N r hb (by omega)]
    rw [show r+1+h = (r+h)+1 by omega, priorShellRatio_succ b M (r+h) hb (by omega)]
    have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
    have hNr : 0 < ((N-r:ℕ):ℝ) := by
      have hz : 0 < N-r := by omega
      exact_mod_cast hz
    have hMr : 0 < ((M-(r+h):ℕ):ℝ) := by
      have hz : 0 < M-(r+h) := by omega
      exact_mod_cast hz
    have hfactor : (((r:ℝ)+1)/((b:ℝ)*((N-r:ℕ):ℝ))) ≤
        (((r+h:ℕ):ℝ)+1)/((b:ℝ)*((M-(r+h):ℕ):ℝ)) := by
      apply (div_le_div_iff₀ (mul_pos hbR hNr) (mul_pos hbR hMr)).2
      have hnat : (r+1)*(M-(r+h)) ≤ ((r+h)+1)*(N-r) := by
        have h₁ : M-(r+h) ≤ (N-r)+h := by omega
        have h₂ : r+1 ≤ N-r := by omega
        calc
          _ ≤ (r+1)*((N-r)+h) := Nat.mul_le_mul_left _ h₁
          _ = (r+1)*(N-r)+h*(r+1) := by ring
          _ ≤ (r+1)*(N-r)+h*(N-r) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h₂) _
          _ = _ := by ring
      have hreal : ((r:ℝ)+1)*((M-(r+h):ℕ):ℝ) ≤
          (((r+h:ℕ):ℝ)+1)*((N-r:ℕ):ℝ) := by exact_mod_cast hnat
      have hh := mul_le_mul_of_nonneg_left hreal hbR.le
      nlinarith only [hh]
    have hx : 0 ≤ (((r:ℝ)+1)/((b:ℝ)*((N-r:ℕ):ℝ))) := by positivity
    have hy : 0 ≤ 1+priorShellRatio b M (r+h) := by
      linarith [priorShellRatio_nonneg b M (r+h)]
    exact mul_le_mul (add_le_add_right hi 1) hfactor hx hy

/-- Cross-multiplied per-type comparison (S43), including a zero radius
through the signed-budget convention. -/
theorem alignedVolume_compare_shift (k N M r h : ℕ)
    (hNm : M ≤ N+2*h) (hN : 2*r ≤ N) (hM : 2*(r+h) ≤ M) :
    alignedVolume k N ((r:ℤ)-1) * alignedVolume k M ((r+h:ℕ):ℤ) ≤
      alignedVolume k M (((r+h:ℕ):ℤ)-1) * alignedVolume k N (r:ℤ) := by
  let b := k+1
  have hb : 0 < b := by dsimp [b]; omega
  have hh := priorShellRatio_compare b N M r h hb hNm hN hM
  have hNpos := weight_pos b N r hb (by omega)
  have hMpos := weight_pos b M (r+h) hb (by omega)
  have hraw := (div_le_div_iff₀ hNpos hMpos).mp hh
  have hcross : priorBall b N r * (binomialVolume b M (r+h):ℝ) ≤
      priorBall b M (r+h) * (binomialVolume b N r:ℝ) := by
    rw [ball_eq_prior_add_shell,ball_eq_prior_add_shell]
    nlinarith only [hraw]
  have hprior (m j : ℕ) : (alignedVolume k m ((j:ℤ)-1):ℝ) = priorBall b m j := by
    cases j with
    | zero =>
      change (alignedVolume k m (0-1):ℝ) = 0
      rw [alignedVolume_neg _ _ _ (by omega)]
      simp
    | succ j =>
      rw [show ((j+1:ℕ):ℤ)-1 = (j:ℤ) by omega]
      change (alignedVolume k m (j:ℤ):ℝ) = (binomialVolume b m j:ℝ)
      exact_mod_cast alignedVolume_eq_binomialVolume k m j
  have hmain (m j : ℕ) : (alignedVolume k m (j:ℤ):ℝ) = (binomialVolume b m j:ℝ) := by
    exact_mod_cast alignedVolume_eq_binomialVolume k m j
  rw [← hprior N r, ← hprior M (r+h), ← hmain M (r+h), ← hmain N r] at hcross
  exact_mod_cast hcross

#print axioms QuantumFormalizations.HammingBound.alignedVolume_compare_shift
#print axioms QuantumFormalizations.HammingBound.priorShellRatio_compare
end QuantumFormalizations.HammingBound

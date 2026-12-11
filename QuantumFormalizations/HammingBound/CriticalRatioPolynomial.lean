module

public import QuantumFormalizations.HammingBound.HighAlphabetInitial

@[expose] public section

/-! Polynomial certificates for the continued-fraction majorant in (S109).
The sign of (S111) is proved by a change to nonnegative coordinates. -/
namespace QuantumFormalizations.HammingBound

def criticalA (Q t x j : ℤ) : ℤ := (Q-1)*(4*t-j)+j-1-Q*x
def criticalB (Q t j : ℤ) : ℤ := (Q-1)*(4*t-j+1)
def criticalE (Q t x j : ℤ) : ℤ := 8*t*(Q-1)*(4*t-j)-Q*x*(8*t+j)
def criticalH (Q t x j : ℤ) : ℤ :=
  -8*Q*j^2*t-Q*j^2*x+32*Q*j*t^2-8*Q*j*t*x+8*Q*j*t+Q*j*x
  -96*j*t^2+8*j*t+64*t^2-8*t

theorem criticalE_pos (Q t x j : ℤ)
    (hQ : 16 ≤ Q) (ht : 2 ≤ t) (hx0 : 0 ≤ x) (hx : x ≤ 2*t-2)
    (hj : j ≤ t) :
    0 < criticalE Q t x j := by
  have h₁ : 0 ≤ (t-j)*(8*t*(Q-1)+Q*x) := by
    refine mul_nonneg (by omega) (add_nonneg ?_ ?_)
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg (by omega) hx0
  have h₂ : 0 ≤ (9*Q*t)*(2*t-2-x) := mul_nonneg
    (mul_nonneg (by omega) (by omega)) (by omega)
  have h₃ : 0 < t*(6*(Q-4)*t+18*Q) := by
    refine mul_pos (by omega) (add_pos_of_nonneg_of_pos ?_ (by omega))
    exact mul_nonneg (by omega) (by omega)
  have hh : criticalE Q t x j =
      (t-j)*(8*t*(Q-1)+Q*x)+(9*Q*t)*(2*t-2-x)+t*(6*(Q-4)*t+18*Q) := by
    unfold criticalE
    ring
  omega

theorem criticalH_pos (Q t x j : ℤ)
    (hQ : 16 ≤ Q) (hx : x ≤ 2*t-2) (hj : 2 ≤ j) (hjt : j ≤ t) :
    0 < criticalH Q t x j := by
  let u := j-2
  let v := t-j
  let w := Q-16
  let z := 2*t-2-x
  have hu : 0 ≤ u := by dsimp [u]; omega
  have hv : 0 ≤ v := by dsimp [v]; omega
  have hw : 0 ≤ w := by dsimp [w]; omega
  have hz : 0 ≤ z := by dsimp [z]; omega
  have he : criticalH Q t x j =
    6*u^3*w+22*u^2*v*w+160*u^2*v+9*u^2*w*z+64*u^2*w+144*u^2*z+520*u^2+
    16*u*v^2*w+160*u*v^2+8*u*v*w*z+114*u*v*w+128*u*v*z+1192*u*v+
    35*u*w*z+182*u*w+560*u*z+2040*u+32*v^2*w+384*v^2+
    16*v*w*z+140*v*w+256*v*z+1736*v+34*w*z+156*w+544*z+2000 := by
    dsimp [u,v,w,z,criticalH]
    ring
  rw [he]
  positivity

theorem critical_E_subcertificate (Q t x j : ℤ)
    (hQ : 16 ≤ Q) (ht : 2 ≤ t) (hx0 : 0 ≤ x) (hx : x ≤ 2*t-2)
    (hj : 1 ≤ j) (hjt : j ≤ t) :
    (8*t)^2*criticalB Q t j*(j-1) ≤
      (8*t*criticalA Q t x j-criticalE Q t x j)*criticalE Q t x (j-1) := by
  by_cases h : j = 1
  · subst j
    have hp := (criticalE_pos Q t x 0 hQ ht hx0 hx (by omega)).le
    have hE : 8*t*criticalA Q t x 1-criticalE Q t x 1 = Q*x := by
      unfold criticalA criticalE
      ring
    rw [hE, show (1:ℤ)-1=0 by decide, mul_zero]
    exact mul_nonneg (mul_nonneg (by omega) hx0) hp
  · have hH := (criticalH_pos Q t x j hQ hx (by omega) hjt).le
    have hp : 0 ≤ Q*x*criticalH Q t x j := mul_nonneg (mul_nonneg (by omega) hx0) hH
    have hh : (8*t*criticalA Q t x j-criticalE Q t x j)*criticalE Q t x (j-1) -
        (8*t)^2*criticalB Q t j*(j-1) = Q*x*criticalH Q t x j := by
      unfold criticalA criticalB criticalE criticalH
      ring
    omega

/-- The continued-fraction bound (S108), cleared of positive denominators,
for the actual Krawtchouk table. -/
theorem critical_kraw_bound (k t x j : ℕ)
    (hk : 14 ≤ k) (ht : 2 ≤ t) (hx : x ≤ 2*t-2) (hj : j ≤ t) :
    0 < krawtchoukAt k (4*t-1) x (j:ℤ) ∧
      criticalE ((k:ℤ)+2) (t:ℤ) (x:ℤ) (j:ℤ) *
        krawtchoukAt k (4*t-1) x ((j:ℤ)-1) ≤
      8*(t:ℤ)*(j:ℤ)*krawtchoukAt k (4*t-1) x (j:ℤ) := by
  let Q : ℤ := (k:ℤ)+2
  let P (y : ℤ) := krawtchoukAt k (4*t-1) x y
  let D : ℤ := 8*(t:ℤ)
  have hQ : 16 ≤ Q := by dsimp [Q]; omega
  have htr : (2:ℤ) ≤ (t:ℤ) := by omega
  have hxr : (x:ℤ) ≤ 2*(t:ℤ)-2 := by omega
  have hx0 : 0 ≤ (x:ℤ) := by omega
  have hD : 0 < D := by dsimp [D]; omega
  have hxs : x ≤ 4*t-1 := by omega
  induction j with
  | zero =>
    change 0 < shellResponse k (distanceMask (4*t-1) x) 0 ∧
      criticalE Q (t:ℤ) (x:ℤ) 0*shellResponse k (distanceMask (4*t-1) x) (0-1) ≤
      8*(t:ℤ)*0*shellResponse k (distanceMask (4*t-1) x) 0
    rw [shellResponse_zero, shellResponse_neg _ _ _ (by omega)]
    simp
  | succ j ih =>
    let J := (j:ℤ)+1
    let A := criticalA Q (t:ℤ) (x:ℤ) J
    let B := criticalB Q (t:ℤ) J
    let E := criticalE Q (t:ℤ) (x:ℤ) J
    let E₀ := criticalE Q (t:ℤ) (x:ℤ) (j:ℤ)
    obtain ⟨hp,hpbd⟩ := ih (by omega)
    change 0 < P (j:ℤ) at hp
    change E₀*P ((j:ℤ)-1) ≤ D*(j:ℤ)*P (j:ℤ) at hpbd
    have hJ : 0 < J := by dsimp [J]; omega
    have hE : 0 < E := criticalE_pos Q _ _ _ hQ htr hx0 hxr (by dsimp [J]; omega)
    have hE₀ : 0 < E₀ := criticalE_pos Q _ _ _ hQ htr hx0 hxr (by omega)
    have hB : 0 ≤ B := by
      dsimp [B,criticalB,J]
      exact mul_nonneg (by omega) (by omega)
    have hcert : D^2*B*(j:ℤ) ≤ (D*A-E)*E₀ := by
      have hh := critical_E_subcertificate Q (t:ℤ) (x:ℤ) J hQ htr hx0 hxr
        (by dsimp [J]; omega) (by dsimp [J]; omega)
      have heq : J-1 = (j:ℤ) := by dsimp [J]; omega
      rw [heq] at hh
      exact hh
    have hrec : J*P J = A*P (j:ℤ)-B*P ((j:ℤ)-1) := by
      have h := krawtchoukAt_degree k (4*t-1) x hxs (j:ℤ)
      change J*P J =
        (((k:ℤ)+1)*((4*t-1:ℕ):ℤ)-((k:ℤ)+2)*(x:ℤ)-(k:ℤ)*(j:ℤ))*P (j:ℤ) -
        ((k:ℤ)+1)*(((4*t-1:ℕ):ℤ)-(j:ℤ)+1)*P ((j:ℤ)-1) at h
      rw [Nat.cast_sub (by omega : 1 ≤ 4*t)] at h
      push_cast at h
      dsimp [A,B,Q,J,criticalA,criticalB]
      convert h using 1 <;> ring
    have hstep : E*P (j:ℤ) ≤ D*J*P J := by
      have h₁ := mul_le_mul_of_nonneg_left hpbd (mul_nonneg hD.le hB)
      have h₂ := mul_le_mul_of_nonneg_right hcert hp.le
      apply le_of_mul_le_mul_left _ hE₀
      nlinarith only [h₁,h₂,congrArg (fun y : ℤ => D*E₀*y) hrec]
    have hP : 0 < P J := by
      have hpos : 0 < E*P (j:ℤ) := mul_pos hE hp
      have hprod : 0 < (D*J)*P J := lt_of_lt_of_le hpos hstep
      exact pos_of_mul_pos_right hprod (mul_nonneg hD.le hJ.le)
    push_cast
    rw [show (j:ℤ)+1-1 = (j:ℤ) by omega]
    exact ⟨hP,hstep⟩

#print axioms QuantumFormalizations.HammingBound.critical_kraw_bound
#print axioms QuantumFormalizations.HammingBound.critical_E_subcertificate
end QuantumFormalizations.HammingBound

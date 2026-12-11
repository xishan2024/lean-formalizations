module

public import QuantumFormalizations.HammingBound.JacobiAssembly

@[expose] public section

/-! The numerical comparisons for the high-alphabet Jacobi bound:
unified geometric parameter, odd boundary, and target monotonicity. -/
namespace QuantumFormalizations.HammingBound

noncomputable def jacobiZeta (t r : ℕ) : ℝ :=
  (r:ℝ)/(15*(4*(t:ℝ)+(r:ℝ)+2))

theorem jacobiZeta_nonneg (t r : ℕ) : 0≤jacobiZeta t r := by
  unfold jacobiZeta
  positivity

theorem jacobiZeta_le (t r : ℕ) (hr : r≤2*t) : jacobiZeta t r≤1/45 := by
  unfold jacobiZeta
  apply (div_le_iff₀ (by positivity)).2
  have h : (r:ℝ)≤2*(t:ℝ) := by exact_mod_cast hr
  linarith

/-- Both the actual tail parameter and its alphabet-rescaled form are
controlled by the common worst-case parameter at alphabet size 16. -/
theorem jacobi_tail_parameters (k t r l : ℕ) (hk : 14≤k) (hl : 2*l≤r) :
    tailZeta (k+1) (2*t+r) l ≤ jacobiZeta t r ∧
    ((k:ℝ)+1)*tailZeta (k+1) (2*t+r) l ≤ 15*jacobiZeta t r := by
  let b : ℝ := (k:ℝ)+1
  let v : ℝ := ((2*t+r-l+1:ℕ):ℝ)
  let C : ℝ := 4*(t:ℝ)+(r:ℝ)+2
  have hb : (15:ℝ)≤b := by dsimp [b]; exact_mod_cast (show 15≤k+1 by omega)
  have hv : 0<v := by dsimp [v]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  have hlR : 2*(l:ℝ)≤r := by exact_mod_cast hl
  have hvC : C≤2*v := by
    dsimp [C,v]
    rw [Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega : l≤2*t+r)]
    push_cast
    linarith
  have hbase : (l:ℝ)/v ≤ (r:ℝ)/C := by
    apply (div_le_div_iff₀ hv hC).2
    have h₁ := mul_le_mul_of_nonneg_left hvC (show 0≤(l:ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hlR hv.le
    nlinarith only [h₁,h₂]
  constructor
  · change (l:ℝ)/(((k+1:ℕ):ℝ)*v) ≤ (r:ℝ)/(15*C)
    push_cast
    apply (div_le_div_iff₀ (mul_pos (by dsimp [b] at hb; linarith) hv) (by positivity)).2
    have h₁ := (div_le_div_iff₀ hv hC).mp hbase
    have h₂ := mul_le_mul_of_nonneg_right hb (show 0≤(r:ℝ)*v by positivity)
    dsimp [b] at h₂
    nlinarith only [h₁,h₂]
  · change b*((l:ℝ)/(((k+1:ℕ):ℝ)*v)) ≤ 15*((r:ℝ)/(15*C))
    push_cast
    change b*((l:ℝ)/(b*v)) ≤ 15*((r:ℝ)/(15*C))
    have hleft : b*((l:ℝ)/(b*v))=(l:ℝ)/v := by
      field_simp [show b≠0 by linarith,hv.ne']
    have hright : 15*((r:ℝ)/(15*C))=(r:ℝ)/C := by
      field_simp [hC.ne']
    rwa [hleft,hright]

/-- (S134), by shifting the two natural parameters to their endpoints. -/
theorem odd_boundary_polynomial (r s : ℝ) (hr : 3≤r) (hs : 3≤s) :
    120*(3*r+2*s+2) < 49*r*(s+1)^2 := by
  let u := r-3
  let v := s-3
  have hu : 0≤u := by dsimp [u]; linarith
  have hv : 0≤v := by dsimp [v]; linarith
  have h :
      49*r*(s+1)^2-120*(3*r+2*s+2) =
        49*u*v^2+392*u*v+424*u+147*v^2+936*v+312 := by
    dsimp [u,v]
    ring
  have hp : 0<49*u*v^2+392*u*v+424*u+147*v^2+936*v+312 := by positivity
  linarith only [h,hp]

noncomputable def jacobiTargetFun (x : ℝ) : ℝ := x^2/(2*x-1)

theorem jacobiTargetFun_mono (x y : ℝ) (hx : 1≤x) (hxy : x≤y) :
    jacobiTargetFun x≤jacobiTargetFun y := by
  unfold jacobiTargetFun
  apply (div_le_div_iff₀ (by linarith) (by linarith)).2
  have h₁ : 0≤(x-1)*y+(y-1)*x := add_nonneg (mul_nonneg (by linarith) (by linarith))
    (mul_nonneg (by linarith) (by linarith))
  have h₂ := mul_nonneg (show 0≤y-x by linarith) h₁
  nlinarith only [h₂]

/-- The closed form (S140) rewrites as the target function at a smaller input. -/
theorem jacobiTheta_bar (u : ℝ) (hu : 0≤u) :
    jacobiTheta (u/(15*(4+u))) = jacobiTargetFun (3*(4+3*u)/8) := by
  have hd : 0<4+u := by linarith
  have h1 : 0<1-15*(u/(15*(4+u))) := by
    apply sub_pos.mpr
    have h : 15*(u/(15*(4+u)))=u/(4+u) := by field_simp<;> ring
    rw [h]
    exact (div_lt_one hd).2 (by linarith)
  have h2 : 0<8+420*(u/(15*(4+u))) := by positivity
  have h3 : 0<2*(3*(4+3*u)/8)-1 := by linarith
  unfold jacobiTheta jacobiTargetFun
  have h₁ : 0<103680000+u*168480000+u^2*64800000+u^3*7290000 := by positivity
  have h₂ : 0<1024+u*1152 := by positivity
  field_simp [hd.ne',h1.ne',h2.ne',h3.ne']
  ring_nf
  field_simp [h₁.ne',h₂.ne']
  ring

#print axioms QuantumFormalizations.HammingBound.jacobi_tail_parameters
#print axioms QuantumFormalizations.HammingBound.jacobiTheta_bar
end QuantumFormalizations.HammingBound

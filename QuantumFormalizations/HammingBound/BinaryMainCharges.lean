module

public import QuantumFormalizations.HammingBound.BinaryChargeAssembly
public import QuantumFormalizations.HammingBound.BinaryScalar

@[expose] public section

namespace QuantumFormalizations.HammingBound

private theorem binary_localA_frac (u v : ℝ) (hv : v≠0) (huv : v-u≠0) :
    jacobiLocalA (u/v) (1+3*(u/v))=(v+3*u)*(v+u)/(v-u)^2 := by
  have e₁ : 1+3*(u/v)=(v+3*u)/v := by field_simp [hv] <;> ring
  have e₂ : 1+u/v=(v+u)/v := by field_simp [hv] <;> ring
  have e₃ : 1-u/v=(v-u)/v := by field_simp [hv] <;> ring
  rw [jacobiLocalA,e₂,e₃,e₁]
  field_simp [hv,huv]
  <;> ring

private theorem binary_localB_frac (u v : ℝ) (hv : v≠0) (huv : v-u≠0) :
    jacobiLocalB (u/v) (1+3*(u/v))=2*(v+3*u)*v/(v-u)^2 := by
  have e₁ : 1+3*(u/v)=(v+3*u)/v := by field_simp [hv] <;> ring
  have e₂ : 1-u/v=(v-u)/v := by field_simp [hv] <;> ring
  rw [jacobiLocalB,e₂,e₁]
  field_simp [hv,huv]
  <;> ring

private theorem binary_of_gap_square (A B G H T : ℝ)
    (hg : 0≤G) (hb : 0≤B) (hgap : 0<T-A-H)
    (hsq : 0<(T-A-H)^2-B^2*G) : A+B*Real.sqrt G+H≤T := by
  have hsq' : (B*Real.sqrt G)^2<(T-A-H)^2 := by
    rw [mul_pow,Real.sq_sqrt hg]
    linarith
  have hpos : 0≤B*Real.sqrt G := by positivity
  have h := (sq_lt_sq₀ hpos hgap.le).1 hsq'
  linarith

private theorem binary_internal_chart_a (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    binaryNodeLoad ((x+y+6)/2) (y+4)=binary_internal_a x y := by
  unfold binaryNodeLoad
  have he : binaryNodeTail ((x+y+6)/2) (y+4)=(x+2)/(3*(5*x+4*y+24)) := by
    unfold binaryNodeTail
    congr 1 <;> ring
  rw [he]
  have hu : (0:ℝ)<(3*(5*x+4*y+24))-(x+2) := by linarith
  rw [binary_localA_frac _ _ (by positivity) hu.ne']
  unfold binary_internal_a
  field_simp (disch := positivity) [hu.ne']
  <;> ring

private theorem binary_internal_chart_b (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    jacobiLocalB (binaryEdgeTail ((x+y+6)/2) (y+4)) (1+3*binaryEdgeTail ((x+y+6)/2) (y+4))=binary_internal_b x y := by
  have he : binaryEdgeTail ((x+y+6)/2) (y+4)=(x+0)/(3*(5*x+4*y+26)) := by
    unfold binaryEdgeTail
    congr 1 <;> ring
  rw [he]
  have hu : (0:ℝ)<(3*(5*x+4*y+26))-(x+0) := by linarith
  rw [binary_localB_frac _ _ (by positivity) hu.ne']
  unfold binary_internal_b
  rw [show (3*(5*x+4*y+26)-(x+0):ℝ) = 2*(7*x+6*y+39) by ring, mul_pow]
  apply (eq_div_iff (show ((7*x+6*y+39)^2 : ℝ) ≠ 0 by positivity)).2
  field_simp (disch := positivity) [hu.ne']
  <;> ring

private theorem binary_internal_chart_g (x y : ℝ) :
    2*binaryNodeTail ((x+y+6)/2) (y+4)=binary_internal_g x y := by
  unfold binaryNodeTail binary_internal_g
  rw [show 2*((x+y+6)/2)-(y+4) = x+2 by ring,
      show 10*((x+y+6)/2)-(y+4)-2=5*x+4*y+24 by ring]
  ring

private theorem binary_internal_chart_t (x y : ℝ) :
    binaryCriticalLoad ((x+y+6)/2) (y+4)=binary_internal_t x y := by
  unfold binaryCriticalLoad binary_internal_t
  congr 1 <;> ring

theorem binary_internal_load (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    binaryNodeLoad ((x+y+6)/2) (y+4)+binaryEdgeLoad ((x+y+6)/2) (y+4)≤binaryCriticalLoad ((x+y+6)/2) (y+4) := by
  unfold binaryEdgeLoad
  rw [binary_internal_chart_a x y hx hy,binary_internal_chart_b x y hx hy,
    binary_internal_chart_g, binary_internal_chart_t]
  have hg : 0≤binary_internal_g x y := by unfold binary_internal_g; positivity
  have hb : 0≤binary_internal_b x y := by unfold binary_internal_b; positivity
  have hg0 := binary_internal_gap_pos x y hx hy
  have hs0 := binary_internal_square_pos x y hx hy
  have hh := binary_of_gap_square _ _ _ 0 _ hg hb (by simpa using hg0) (by simpa using hs0)
  simpa using hh

private theorem binary_left_chart_a (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    binaryNodeLoad ((x+y+10)/2) (y+7)=binary_left_a x y := by
  unfold binaryNodeLoad
  have he : binaryNodeTail ((x+y+10)/2) (y+7)=(x+3)/(3*(5*x+4*y+41)) := by
    unfold binaryNodeTail
    congr 1 <;> ring
  rw [he]
  have hu : (0:ℝ)<(3*(5*x+4*y+41))-(x+3) := by linarith
  rw [binary_localA_frac _ _ (by positivity) hu.ne']
  unfold binary_left_a
  field_simp (disch := positivity) [hu.ne']
  <;> ring

private theorem binary_left_chart_b (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    jacobiLocalB (binaryEdgeTail ((x+y+10)/2) (y+7)) (1+3*binaryEdgeTail ((x+y+10)/2) (y+7))=binary_left_b x y := by
  have he : binaryEdgeTail ((x+y+10)/2) (y+7)=(x+1)/(3*(5*x+4*y+43)) := by
    unfold binaryEdgeTail
    congr 1 <;> ring
  rw [he]
  have hu : (0:ℝ)<(3*(5*x+4*y+43))-(x+1) := by linarith
  rw [binary_localB_frac _ _ (by positivity) hu.ne']
  unfold binary_left_b
  field_simp (disch := positivity) [hu.ne']
  <;> ring

private theorem binary_left_chart_h (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    binaryLeftLoad ((x+y+10)/2) (y+7)=binary_left_h x y := by
  unfold binaryLeftLoad
  have he : binaryLeftTail ((x+y+10)/2) (y+7)=(x+2)/(3*(5*x+4*y+42)) := by
    unfold binaryLeftTail
    congr 1 <;> ring
  rw [he]
  have hu : (0:ℝ)<(3*(5*x+4*y+42))-(x+2) := by linarith
  rw [binary_localB_frac _ _ (by positivity) hu.ne']
  unfold binary_left_h
  field_simp (disch := positivity) [hu.ne']
  <;> ring

private theorem binary_left_chart_g (x y : ℝ) :
    2*binaryNodeTail ((x+y+10)/2) (y+7)=binary_left_g x y := by
  unfold binaryNodeTail binary_left_g
  rw [show 2*((x+y+10)/2)-(y+7) = x+3 by ring,
      show 10*((x+y+10)/2)-(y+7)-2=5*x+4*y+41 by ring]
  ring

private theorem binary_left_chart_t (x y : ℝ) :
    binaryCriticalLoad ((x+y+10)/2) (y+7)=binary_left_t x y := by
  unfold binaryCriticalLoad binary_left_t
  congr 1 <;> ring

theorem binary_left_load (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    binaryNodeLoad ((x+y+10)/2) (y+7)+binaryEdgeLoad ((x+y+10)/2) (y+7)/2+binaryLeftLoad ((x+y+10)/2) (y+7)≤binaryCriticalLoad ((x+y+10)/2) (y+7) := by
  unfold binaryEdgeLoad
  rw [binary_left_chart_a x y hx hy,binary_left_chart_b x y hx hy,
    binary_left_chart_g, binary_left_chart_t, binary_left_chart_h x y hx hy]
  have hg : 0≤binary_left_g x y := by unfold binary_left_g; positivity
  have hb : 0≤binary_left_b x y := by unfold binary_left_b; positivity
  have hg0 := binary_left_gap_pos x y hx hy
  have hs0 := binary_left_square_pos x y hx hy
  have hs1 : 0<(binary_left_t x y-binary_left_a x y-binary_left_h x y)^2-(binary_left_b x y/2)^2*binary_left_g x y := by nlinarith only [hs0]
  have hh := binary_of_gap_square _ _ _ _ _ hg (div_nonneg hb (by norm_num) : 0≤binary_left_b x y/2) hg0 hs1
  nlinarith only [hh]


/-- All even supports at least four and all odd supports at least seven
(with nonterminal gap) satisfy the uniform node and edge loads. -/
theorem binary_main_nodeEdge (t s : ℕ) (ht : 2≤t) (hs : 4≤s) (hst : s+2≤2*t)
    (ho : s%2=1 → 7≤s) : BinaryNodeEdge t s := by
  let r := 2*t-s
  have hr : 2≤r := by dsimp [r]; omega
  have hr' : (r:ℝ)=2*(t:ℝ)-(s:ℝ) := by
    dsimp [r]
    rw [Nat.cast_sub (by omega : s≤2*t)]
    push_cast
    ring
  let x := (r:ℝ)-2
  let y := (s:ℝ)-4
  have hx : 0≤x := by simpa [x] using sub_nonneg.mpr (show (2:ℝ)≤r by exact_mod_cast hr)
  have hy : 0≤y := by simpa [y] using sub_nonneg.mpr (show (4:ℝ)≤s by exact_mod_cast hs)
  apply binary_nodeEdge_of_load t s ht (by omega) hst
  · have hh := binary_internal_load x y hx hy
    have hnt : (x+y+6)/2=(t:ℝ) := by dsimp [x,y]; linarith only [hr']
    have hns : y+4=(s:ℝ) := by dsimp [y]; ring
    rwa [hnt,hns] at hh
  · intro hodd
    have hs7 : 7≤s := ho hodd
    have hr3 : 3≤r := by dsimp [r]; omega
    let xx := (r:ℝ)-3
    let yy := (s:ℝ)-7
    have hxx : 0≤xx := by simpa [xx] using sub_nonneg.mpr (show (3:ℝ)≤r by exact_mod_cast hr3)
    have hyy : 0≤yy := by simpa [yy] using sub_nonneg.mpr (show (7:ℝ)≤s by exact_mod_cast hs7)
    have hh := binary_left_load xx yy hxx hyy
    have hnt : (xx+yy+10)/2=(t:ℝ) := by dsimp [xx,yy]; linarith only [hr']
    have hns : yy+7=(s:ℝ) := by dsimp [yy]; ring
    rwa [hnt,hns] at hh

#print axioms binary_main_nodeEdge

#print axioms binary_internal_load
#print axioms binary_left_load
end QuantumFormalizations.HammingBound

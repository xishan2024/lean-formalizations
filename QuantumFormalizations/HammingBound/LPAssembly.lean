module

public import QuantumFormalizations.HammingBound.RadialTransform
public import QuantumFormalizations.HammingBound.QutritLong
public import QuantumFormalizations.HammingBound.QutritShort

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

private theorem overlap_origin (k n t : ℕ) :
    overlapAt k n 0 (t:ℤ) (t:ℤ)=alignedVolume k n (t:ℤ) := by
  unfold overlapAt
  simpa only [distanceMask,List.replicate_zero,List.nil_append,Nat.sub_zero,min_self] using
    ballCount_aligned k n (t:ℤ) (t:ℤ)

private theorem alignedVolume_pos (k n t : ℕ) : 0<(alignedVolume k n (t:ℤ):ℝ) := by
  rw [alignedVolume_eq_binomialVolume]
  push_cast
  have h : 0<binomialVolume (k+1) n t := by
    unfold binomialVolume
    have hh : binomialWeight (k+1) n 0 ≤
        ∑ j ∈ Finset.range (t+1), binomialWeight (k+1) n j :=
      Finset.single_le_sum (by omega) (by simp)
    exact lt_of_lt_of_le Nat.zero_lt_one (by simpa only [binomialWeight,Nat.choose_zero_right,pow_zero,mul_one] using hh)
  exact_mod_cast h

/-- Raw Lloyd-square Hamming conclusion from the proven radial inequalities,
for data satisfying the quantum enumerator relations. -/
theorem hamming_of_raw {q k n d t : ℕ} {K : ℝ}
    (D : QuantumLPData n d ((q:ℝ)^n) K)
    (hD : ∀ i s, D.transform i s=(krawtchoukAt k n s (i:ℤ):ℝ))
    (hq : 2≤q) (hk : k+2=q^2) (hcut : 2*t<d)
    (hshell : ∀ s, 1≤s → s≤2*t → 0<lloydAt k n s (t:ℤ) ∧
        overlapRatio k n s (t:ℤ)≤1) :
    K*(alignedVolume k n (t:ℤ):ℝ)≤(q:ℝ)^n := by
  let V : ℝ := alignedVolume k n (t:ℤ)
  let f (j : ℕ) : ℝ := (lloydAt k n j (t:ℤ):ℝ)^2
  have hV : 0<V := alignedVolume_pos k n t
  have hdim : 0<(q:ℝ)^n := by
    have h : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
    positivity
  have hQ : ((k:ℝ)+2)^n=((q:ℝ)^n)^2 := by
    have hQ' : (k:ℝ)+2=(q:ℝ)^2 := by exact_mod_cast hk
    rw [hQ',←pow_mul,←pow_mul,Nat.mul_comm 2 n]
  have hF (s : ℕ) (hs : s≤n) :
      D.dual f s=((q:ℝ)^n)^2*(overlapAt k n s (t:ℤ) (t:ℤ):ℝ) := by
    unfold QuantumLPData.dual f
    simp only [hD]
    rw [Finset.sum_congr rfl (fun j _ => mul_comm _ _),forward_lloyd_square k n s t hs,hQ]
  apply D.hamming f hcut hdim hV (sq_pos_of_pos hV) (fun j _ => sq_nonneg _)
  · rw [hF 0 (by omega),overlap_origin]
    change V^2=V/((q:ℝ)^n)^2*(((q:ℝ)^n)^2*V)
    field_simp
    <;> ring
  · intro s hs hso hst
    rw [hF s hs]
    obtain ⟨hl,hr⟩ := hshell s hso hst
    have hL : 0<(lloydAt k n s (t:ℤ):ℝ) := by exact_mod_cast hl
    unfold overlapRatio at hr
    have he := (div_le_iff₀ (sq_pos_of_pos hL)).mp hr
    have hf : V/((q:ℝ)^n)^2*(((q:ℝ)^n)^2*(overlapAt k n s (t:ℤ) (t:ℤ):ℝ)) =
        V*(overlapAt k n s (t:ℤ) (t:ℤ):ℝ) := by field_simp <;> ring
    rw [hf]
    dsimp [f,V] at *
    linarith only [he]
  · intro s hs hcut'
    rw [hF s hs,overlapAt_far_zero k n s t hcut',mul_zero]

/-- Remaining filtered overlap inequalities are exactly the bridge input;
all Fourier, exterior, and LP reductions in this step are proved here. -/
theorem qutrit_hamming_of_filtered {n d t : ℕ} {K : ℝ}
    (D : QuantumLPData n d ((3:ℝ)^n) K)
    (hD : ∀ i s, D.transform i s=(krawtchoukAt 7 n s (i:ℤ):ℝ))
    (ht : 2≤t) (hmin : 2*t<n) (hmax : (n:ℝ)<1+373/84*(t:ℝ)) (hcut : 2*t<d)
    (hbridge : ∀ s : ℕ, 1≤s → s≤2*t →
      0≤qutritFilter n t s*(lloydAt 7 n s (t:ℤ):ℝ)^2-
        (alignedVolume 7 n (t:ℤ):ℝ)*qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ)) :
    K*(alignedVolume 7 n (t:ℤ):ℝ)≤(3:ℝ)^n := by
  let V : ℝ := alignedVolume 7 n (t:ℤ)
  let f (j : ℕ) : ℝ := qutritFilter n t j*(lloydAt 7 n j (t:ℤ):ℝ)^2
  have hV : 0<V := alignedVolume_pos 7 n t
  have hdim : 0<(3:ℝ)^n := by positivity
  have hF (s : ℕ) (hs : s≤n) :
      D.dual f s=((3:ℝ)^n)^2*qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ) := by
    unfold QuantumLPData.dual f
    simp only [hD]
    rw [Finset.sum_congr rfl (fun j _ => mul_comm _ _),forward_qutrit_filtered n s t hs]
    have hQ : ((3:ℝ)^n)^2=(9:ℝ)^n := by rw [←pow_mul,Nat.mul_comm n 2,pow_mul]; norm_num
    rw [hQ]
  have hfn : ∀ j≤n, 0≤f j := by
    intro j hj
    have hN : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    have hJ : (j:ℝ)≤n := by exact_mod_cast hj
    dsimp [f]
    exact mul_nonneg (qutritFilter_nonneg n t j hN (by positivity) (by positivity) hJ) (sq_nonneg _)
  have hf0 : 0<f 0 := by
    dsimp [f,V]
    norm_num only [Nat.cast_zero]
    unfold qutritFilter
    have hnR : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have htR : (2:ℝ)≤t := by exact_mod_cast ht
    apply mul_pos _ (sq_pos_of_pos hV)
    simp only [sub_zero,mul_zero,zero_add]
    exact mul_pos hnR (by linarith)
  apply D.hamming f hcut hdim hV hf0 hfn
  · rw [hF 0 (by omega),Nat.cast_zero,qutrit_radial_origin n t ht (by omega) (by omega)]
    dsimp [f,V]
    norm_num only [Nat.cast_zero]
    change qutritFilter n t 0*(alignedVolume 7 n (t:ℤ):ℝ)^2 = _
    field_simp
  · intro s hs hso hst
    rw [hF s hs]
    have hf : V/((3:ℝ)^n)^2*
        (((3:ℝ)^n)^2*qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ)) =
        V*qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ) := by field_simp <;> ring
    rw [hf]
    exact hbridge s hso hst
  · intro s hs his
    rw [hF s hs]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _)
      (qutrit_radial_exterior n t ht hmin hmax _ (by exact_mod_cast his))

#print axioms QuantumFormalizations.HammingBound.hamming_of_raw
#print axioms QuantumFormalizations.HammingBound.qutrit_hamming_of_filtered
end QuantumFormalizations.HammingBound

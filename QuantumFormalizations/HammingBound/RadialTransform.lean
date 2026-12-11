module

public import QuantumFormalizations.HammingBound.QutritAdjoint
public import QuantumFormalizations.HammingBound.QuantumLP

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators

theorem shellResponse_of_large (k : ℕ) (ds : List Bool) (a : ℤ)
    (ha : (ds.length:ℤ)<a) : shellResponse k ds a=0 := by
  induction ds generalizing a with
  | nil => rw [shellResponse_nil,if_neg (by simpa using (ne_of_gt ha))]
  | cons d ds ih =>
    rw [shellResponse_cons,ih a (by simp at ha; omega),ih (a-1) (by simp at ha; omega)]
    ring

/-- Group the word Fourier transform by shell; the polynomial coefficients
are the actual Krawtchouk values, not independently assumed data. -/
theorem weightedTransform_radial (k : ℕ) (ds : List Bool) (g : ℕ → ℤ) :
    weightedTransform k ds (fun z => g (z.count true)) =
      ∑ j ∈ Finset.range (ds.length+1), shellResponse k ds (j:ℤ)*g j := by
  induction ds generalizing g with
  | nil =>
    simp only [weightedTransform,List.count_nil,List.length_nil,zero_add,Finset.sum_range_one,
      Nat.cast_zero,shellResponse_nil,if_true,one_mul]
  | cons d ds ih =>
    simp only [weightedTransform]
    have h0 : (fun z : List Bool => g ((false::z).count true))=(fun z => g (z.count true)) := by
      funext z; simp
    have h1 : (fun z : List Bool => g ((true::z).count true))=(fun z => g (z.count true+1)) := by
      funext z; simp [Nat.add_comm]
    rw [h0,h1,ih g,ih (fun j => g (j+1))]
    simp only [List.length_cons,shellResponse_cons,add_mul,Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [Finset.sum_range_succ]
      have hs := shellResponse_of_large k ds ((ds.length:ℤ)+1) (by omega)
      push_cast
      rw [hs,zero_mul,add_zero]
    · rw [Finset.sum_range_succ' (fun j => nonzeroWeight k d*shellResponse k ds ((j:ℤ)-1)*g j)]
      rw [shellResponse_neg _ _ _ (by omega : ((0:ℕ):ℤ)-1<0),mul_zero,zero_mul,add_zero,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hh : ((j+1:ℕ):ℤ)-1=(j:ℤ) := by omega
      rw [hh]
      ring

theorem weightedTransform_Krawtchouk (k : ℕ) (ds : List Bool) (g : ℕ → ℤ) :
    weightedTransform k ds (fun z => g (z.count true)) =
      ∑ j ∈ Finset.range (ds.length+1), krawtchoukAt k ds.length (ds.count true) (j:ℤ)*g j := by
  rw [weightedTransform_radial]
  apply Finset.sum_congr rfl
  intro j _
  unfold shellResponse krawtchoukAt
  rw [lloyd_eq_lloydAt,lloyd_eq_lloydAt]

/-- S26 as an actual Krawtchouk transform of the Lloyd-square shells. -/
theorem forward_lloyd_square (k n s t : ℕ) (hs : s≤n) :
    (∑ j ∈ Finset.range (n+1), (krawtchoukAt k n s (j:ℤ):ℝ)*(lloydAt k n j (t:ℤ):ℝ)^2) =
      ((k:ℝ)+2)^n*(overlapAt k n s (t:ℤ) (t:ℤ):ℝ) := by
  let ds := distanceMask n s
  have hlen : ds.length=n := by
    simpa [ds,distanceMask] using Nat.add_sub_of_le hs
  have hwt : ds.count true=s := by simp [ds,distanceMask,List.count_replicate]
  let g (j : ℕ) := (lloydAt k n j (t:ℤ))^2
  have hleft : weightedTransform k ds (fun z => g (z.count true)) =
      weightedTransform k ds (fun z => lloyd k z (t:ℤ)*lloyd k z (t:ℤ)) := by
    apply transform_on_length
    intro z hz
    simp only [g,pow_two,lloyd_eq_lloydAt,hz,hlen]
  rw [weightedTransform_Krawtchouk,transform_lloyd_product, ballCount_eq_overlapAt,hlen,hwt] at hleft
  have h := congrArg (fun z : ℤ => (z:ℝ)) hleft
  dsimp [g] at h
  push_cast at h
  exact h

/-- S234 and S238 connected on the same Krawtchouk shell transform. -/
theorem forward_qutrit_filtered (n s t : ℕ) (hs : s≤n) :
    (∑ j ∈ Finset.range (n+1), (krawtchoukAt 7 n s (j:ℤ):ℝ)*
       (qutritFilter (n:ℝ) (t:ℝ) (j:ℝ)*(lloydAt 7 n j (t:ℤ):ℝ)^2)) =
      (9:ℝ)^n * qutritFiltered n t (qutritRadialOverlap n t) (s:ℤ) := by
  let ds := distanceMask n s
  have hlen : ds.length=n := by simpa [ds,distanceMask] using Nat.add_sub_of_le hs
  have hwt : ds.count true=s := by simp [ds,distanceMask,List.count_replicate]
  let g (j : ℕ) := (((n:ℤ)-(j:ℤ))*(9*(j:ℤ)+(n:ℤ)+7*(t:ℤ)-1))*(lloydAt 7 n j (t:ℤ))^2
  have hleft : weightedTransform 7 ds (fun z =>
       9*((n:ℤ)-zWeight z)*(9*zWeight z+(n:ℤ)+7*(t:ℤ)-1)*(lloyd 7 z (t:ℤ))^2) =
       9*(∑ j ∈ Finset.range (n+1), krawtchoukAt 7 n s (j:ℤ)*g j) := by
    have h : weightedTransform 7 ds (fun z =>
        9*((n:ℤ)-zWeight z)*(9*zWeight z+(n:ℤ)+7*(t:ℤ)-1)*(lloyd 7 z (t:ℤ))^2) =
        weightedTransform 7 ds (fun z => 9*g (z.count true)) := by
      apply transform_on_length
      intro z hz
      dsimp [g,zWeight]
      rw [lloyd_eq_lloydAt,hz,hlen]
      ring
    rw [h,weightedTransform_Krawtchouk 7 ds (fun j => 9*g j),hlen,hwt,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have h := qutritWeighted_filtered_transform n t ds hlen
  rw [hleft] at h
  dsimp [zWeight,g] at h
  rw [hwt] at h
  push_cast at h
  unfold qutritFilter
  linarith only [h]

#print axioms QuantumFormalizations.HammingBound.forward_lloyd_square
#print axioms QuantumFormalizations.HammingBound.forward_qutrit_filtered
#print axioms QuantumFormalizations.HammingBound.weightedTransform_Krawtchouk
end QuantumFormalizations.HammingBound

module

public import QuantumFormalizations.HammingBound.QutritFilteredOperator

@[expose] public section

namespace QuantumFormalizations.HammingBound

def maskAdj (k : ℕ) (g : List Bool → ℤ) : List Bool → ℤ
  | [] => 0
  | d::ds => (if d then g (false::ds)+(k:ℤ)*g (true::ds)
              else ((k:ℤ)+1)*g (true::ds)) + maskAdj k (fun z => g (d::z)) ds

private theorem tr_add (k : ℕ) (ds : List Bool) (f g : List Bool → ℤ) :
    weightedTransform k ds (fun z => f z+g z)=weightedTransform k ds f+weightedTransform k ds g := by
  induction ds generalizing f g with
  | nil => rfl
  | cons d ds ih => simp only [weightedTransform,ih]; ring

private theorem tr_smul (k : ℕ) (ds : List Bool) (c : ℤ) (f : List Bool → ℤ) :
    weightedTransform k ds (fun z => c*f z)=c*weightedTransform k ds f := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih => simp only [weightedTransform,ih]; ring

private theorem adj_add (k : ℕ) (ds : List Bool) (f g : List Bool → ℤ) :
    maskAdj k (fun z => f z+g z) ds=maskAdj k f ds+maskAdj k g ds := by
  induction ds generalizing f g with
  | nil => simp [maskAdj]
  | cons d ds ih => cases d <;> simp only [maskAdj,ih,if_true,if_false,Bool.false_eq_true] <;> ring

private theorem adj_smul (k : ℕ) (ds : List Bool) (c : ℤ) (f : List Bool → ℤ) :
    maskAdj k (fun z => c*f z) ds=c*maskAdj k f ds := by
  induction ds generalizing f with
  | nil => simp [maskAdj]
  | cons d ds ih => cases d <;> simp only [maskAdj,ih,if_true,if_false,Bool.false_eq_true] <;> ring

private theorem coord_cons (k : ℕ) (d : Bool) (ds : List Bool) :
    coordinateWeightSum k (d::ds)=nonzeroWeight k d+coordinateWeightSum k ds := rfl

/-- Weighted Fourier transform intertwines the adjacency operator and the
sum of single-coordinate eigenvalues, without using the spectral theorem. -/
theorem weightedTransform_eigen_adjacency (k : ℕ) (ds : List Bool) (f : List Bool → ℤ) :
    weightedTransform k ds (fun z => coordinateWeightSum k z*f z) =
      maskAdj k (fun z => weightedTransform k z f) ds := by
  induction ds generalizing f with
  | nil => simp [weightedTransform,maskAdj,coordinateWeightSum]
  | cons d ds ih =>
    simp only [weightedTransform,coord_cons,add_mul,tr_add,tr_smul,ih]
    cases d <;> simp only [maskAdj,nonzeroWeight,if_true,if_false,Bool.false_eq_true,
      weightedTransform,adj_add,adj_smul] <;> ring

def zWeight (ds : List Bool) : ℤ := ds.count true

theorem coordinateWeightSum_radial (k : ℕ) (ds : List Bool) :
    coordinateWeightSum k ds=((k:ℤ)+1)*(ds.length:ℤ)-((k:ℤ)+2)*zWeight ds := by
  induction ds with
  | nil => simp [coordinateWeightSum,zWeight]
  | cons d ds ih =>
    cases d <;>
      simp only [coordinateWeightSum,List.map_cons,List.sum_cons,nonzeroWeight,
        Bool.false_eq_true,if_true,if_false,List.length_cons,zWeight,List.count_cons,
        add_zero,Nat.cast_add,Nat.cast_one] at ih ⊢ <;>
      rw [ih] <;> simp <;> push_cast <;> ring

/-- Radial form of the actual word adjacency. -/
theorem maskAdj_radial (k : ℕ) (ds : List Bool) (C : ℤ → ℤ) :
    maskAdj k (fun z => C (zWeight z)) ds =
      zWeight ds*C (zWeight ds-1)+(k:ℤ)*zWeight ds*C (zWeight ds)+
        ((k:ℤ)+1)*((ds.length:ℤ)-zWeight ds)*C (zWeight ds+1) := by
  induction ds generalizing C with
  | nil => simp [maskAdj,zWeight]
  | cons d ds ih =>
    cases d
    · have h (z : List Bool) : zWeight (false::z)=zWeight z := by simp [zWeight]
      simp only [maskAdj, Bool.false_eq_true,if_false,h,ih,List.length_cons,Nat.cast_add,Nat.cast_one]
      have hh : zWeight (true::ds)=zWeight ds+1 := by simp [zWeight]
      rw [hh]
      ring
    · have h (z : List Bool) : zWeight (true::z)=zWeight z+1 := by simp [zWeight]
      have h' (z : List Bool) : zWeight (false::z)=zWeight z := by simp [zWeight]
      simp only [maskAdj,if_true,h,h',ih,List.length_cons,Nat.cast_add,Nat.cast_one]
      rw [ih (fun q => C (q+1)),show zWeight ds-1+1=zWeight ds by ring]
      ring

theorem transform_on_length (k : ℕ) (ds : List Bool) (f g : List Bool → ℤ)
    (h : ∀ z, z.length=ds.length → f z=g z) :
    weightedTransform k ds f=weightedTransform k ds g := by
  induction ds generalizing f g with
  | nil => exact h [] rfl
  | cons d ds ih =>
    simp only [weightedTransform]
    rw [ih (fun z => f (false::z)) (fun z => g (false::z)) (fun z hz => h _ (by simp [hz])),
      ih (fun z => f (true::z)) (fun z => g (true::z)) (fun z hz => h _ (by simp [hz]))]

private theorem adj_on_length (k : ℕ) (ds : List Bool) (f g : List Bool → ℤ)
    (h : ∀ z, z.length=ds.length → f z=g z) :
    maskAdj k f ds=maskAdj k g ds := by
  induction ds generalizing f g with
  | nil => rfl
  | cons d ds ih =>
    rw [maskAdj,maskAdj,h (false::ds) (by simp),h (true::ds) (by simp),
      ih (fun z => f (d::z)) (fun z => g (d::z)) (fun z hz => h _ (by simp [hz]))]

private def signedOverlap (n t : ℕ) (s : ℤ) : ℤ :=
  if 0≤s ∧ s≤(n:ℤ) then overlapAt 7 n s.toNat (t:ℤ) (t:ℤ) else 0

private def signedAdj (n : ℕ) (C : ℤ → ℤ) (s : ℤ) : ℤ :=
  s*C (s-1)+7*s*C s+8*((n:ℤ)-s)*C (s+1)

private theorem signedOverlap_cast (n t : ℕ) (s : ℤ) :
    (signedOverlap n t s:ℝ)=qutritRadialOverlap n t s := by
  unfold signedOverlap qutritRadialOverlap
  split <;> simp_all only [if_pos,if_neg,Int.cast_zero]

private theorem signedAdj_cast (n : ℕ) (C : ℤ → ℤ) (s : ℤ) :
    (signedAdj n C s:ℝ)=qutritAdj (n:ℝ) (fun j => (C j:ℝ)) s := by
  unfold signedAdj qutritAdj
  push_cast
  ring

private theorem overlap_transform (n t : ℕ) (ds : List Bool) (hn : ds.length=n) :
    weightedTransform 7 ds (fun z => (lloyd 7 z (t:ℤ))^2) =
      (9:ℤ)^n*signedOverlap n t (zWeight ds) := by
  simp only [pow_two,transform_lloyd_product,ballCount_eq_overlapAt,hn]
  have hct : ds.count true≤ds.length := List.count_le_length
  unfold signedOverlap zWeight
  rw [if_pos (by omega),Int.toNat_natCast]
  norm_num

/-- S238: the exact filtered Fourier response equals the radial quadratic
operator on the actual overlap table, with no division in the transform. -/
theorem qutritWeighted_filtered_transform (n t : ℕ) (ds : List Bool) (hn : ds.length=n) :
    ((weightedTransform 7 ds (fun z =>
      9*((n:ℤ)-zWeight z)*(9*zWeight z+(n:ℤ)+7*(t:ℤ)-1)*(lloyd 7 z (t:ℤ))^2):ℤ):ℝ) =
      9*(9:ℝ)^n*qutritFiltered n t (qutritRadialOverlap n t) (zWeight ds) := by
  let f (z : List Bool) := (lloyd 7 z (t:ℤ))^2
  let eVal (z : List Bool) := coordinateWeightSum 7 z
  let C := signedOverlap n t
  let H (z : List Bool) := weightedTransform 7 z f
  let a : ℤ := (n:ℤ)*(9*(n:ℤ)+7*(t:ℤ)-1)
  let b : ℤ := 8*(n:ℤ)+7*(t:ℤ)-1
  have hf : weightedTransform 7 ds
      (fun z => 9*((n:ℤ)-zWeight z)*(9*zWeight z+(n:ℤ)+7*(t:ℤ)-1)*f z) =
      weightedTransform 7 ds (fun z => a*f z+b*(eVal z*f z)+(-1)*(eVal z*(eVal z*f z))) := by
    apply transform_on_length
    intro z hz
    dsimp [a,b,eVal]
    rw [coordinateWeightSum_radial, hz, hn]
    ring
  rw [hf,tr_add,tr_add,tr_smul,tr_smul,tr_smul,weightedTransform_eigen_adjacency,
    weightedTransform_eigen_adjacency]
  have hH (z : List Bool) (hz : z.length=n) : H z=(9:ℤ)^n*C (zWeight z) :=
    overlap_transform n t z hz
  have hAdj (z : List Bool) (hz : z.length=n) :
      maskAdj 7 H z=(9:ℤ)^n*signedAdj n C (zWeight z) := by
    rw [adj_on_length 7 z _ (fun x => (9:ℤ)^n*C (zWeight x))
      (fun x hx => hH x (hx.trans hz)),adj_smul,maskAdj_radial]
    unfold signedAdj
    rw [hz]
    norm_num
  have hAdj2 : maskAdj 7 (fun z => maskAdj 7 H z) ds =
      (9:ℤ)^n*signedAdj n (signedAdj n C) (zWeight ds) := by
    rw [adj_on_length 7 ds _ (fun x => (9:ℤ)^n*signedAdj n C (zWeight x))
      (fun x hx => hAdj x (hx.trans hn)),adj_smul,maskAdj_radial]
    unfold signedAdj
    rw [hn]
    norm_num
  rw [show (fun z => weightedTransform 7 z (fun x => eVal x*f x))=
      (fun z => maskAdj 7 H z) by funext z; exact weightedTransform_eigen_adjacency 7 z f]
  change ((a*H ds+b*maskAdj 7 H ds+(-1)*maskAdj 7 (fun z => maskAdj 7 H z) ds:ℤ):ℝ)=_
  rw [hH ds hn,hAdj ds hn,hAdj2]
  push_cast
  unfold qutritFiltered
  dsimp [a,b,C]
  push_cast
  simp only [signedAdj_cast,signedOverlap_cast]
  ring

#print axioms QuantumFormalizations.HammingBound.qutritWeighted_filtered_transform
#print axioms QuantumFormalizations.HammingBound.weightedTransform_eigen_adjacency
#print axioms QuantumFormalizations.HammingBound.maskAdj_radial
end QuantumFormalizations.HammingBound

module

public import QuantumFormalizations.HammingBound.BalancedIncrement

@[expose] public section

/-!
# Fourier transform of the product of two Lloyd responses

Zhang–Chen, arXiv:2606.22538v2, Eq. (3). The coordinate model uses the
integer character sums on one coordinate of a Hamming scheme: for a zero
frequency the weight is 1; for a nonzero frequency, summing over all
frequencies gives `Q-1` at a zero separation coordinate and `-1` otherwise.
We formalize the resulting finite, entirely integer convolution identity.
-/
namespace QuantumFormalizations.HammingBound

/-- One-coordinate nonzero-frequency weight. -/
def nonzeroWeight (k : Nat) (marked : Bool) : Int :=
  if marked then -1 else (k : Int)+1

/-- Sum a function of the support mask against coordinate character sums.
The exact count of the mask support gives a shell of Krawtchouk coefficients. -/
def weightedTransform (k : Nat) (distance : List Bool) (f : List Bool → Int) : Int :=
  match distance with
  | [] => f []
  | d :: ds =>
    weightedTransform k ds (fun z => f (false :: z)) +
      nonzeroWeight k d * weightedTransform k ds (fun z => f (true :: z))

/-- Lloyd response at a given support mask, with an integer radius to
accommodate the usual zero convention for negative radii. -/
def lloyd (k : Nat) (mask : List Bool) (a : Int) : Int :=
  match mask with
  | [] => if 0 ≤ a then 1 else 0
  | d :: ds => lloyd k ds a + nonzeroWeight k d * lloyd k ds (a-1)

private theorem transform_add (k : Nat) (ds : List Bool) (f g : List Bool → Int) :
    weightedTransform k ds (fun z => f z + g z) =
      weightedTransform k ds f + weightedTransform k ds g := by
  induction ds generalizing f g with
  | nil => rfl
  | cons d ds ih =>
    simp only [weightedTransform, ih, Int.mul_add]
    omega

private theorem transform_smul (k : Nat) (ds : List Bool) (c : Int) (f : List Bool → Int) :
    weightedTransform k ds (fun z => c * f z) = c * weightedTransform k ds f := by
  induction ds generalizing f with
  | nil => rfl
  | cons d ds ih =>
    simp only [weightedTransform, ih, Int.mul_add]
    ac_rfl

private theorem pull_two_right (a b : Int) : a*(b*2)=2*(a*b) := by ac_rfl
private theorem pull_two_left (a b : Int) : a*(2*b)=2*(a*b) := by ac_rfl

private theorem pair_step (k : Nat) (d : Bool) (A B C D : Int) :
    (A+((k:Int)+1)*B)*(C+((k:Int)+1)*D) +
      nonzeroWeight k d * ((A-B)*(C-D)) =
    ((k:Int)+2) * step k d (fun a b =>
      (if a = 0 then A else B) * (if b = 0 then C else D)) 0 0 := by
  cases d <;>
    simp only [step, nonzeroWeight, Bool.false_eq_true, ↓reduceIte, Int.zero_sub,
      Int.reduceNeg, Int.reduceEq, Int.neg_mul, Int.mul_add, Int.add_mul,
      Int.mul_sub, Int.sub_mul, Int.one_mul, Int.mul_one] <;>
    ac_nf <;>
    simp only [pull_two_right, pull_two_left] <;>
    omega

private theorem transform_step (k : Nat) (d : Bool) (ds : List Bool)
    (F : List Bool → Int → Int → Int) (a b : Int) :
    weightedTransform k ds (fun z => step k d (F z) a b) =
      step k d (fun x y => weightedTransform k ds (fun z => F z x y)) a b := by
  cases d <;> simp only [step, Bool.false_eq_true, ↓reduceIte, transform_add, transform_smul]

private theorem lloyd_pair_step (k : Nat) (d : Bool) (z : List Bool) (a b : Int) :
    lloyd k (false :: z) a * lloyd k (false :: z) b +
      nonzeroWeight k d * (lloyd k (true :: z) a * lloyd k (true :: z) b) =
    ((k:Int)+2) * step k d (fun x y => lloyd k z x * lloyd k z y) a b := by
  have h := pair_step k d (lloyd k z a) (lloyd k z (a-1))
    (lloyd k z b) (lloyd k z (b-1))
  cases d <;>
    simp only [lloyd, nonzeroWeight, step, Bool.false_eq_true, ↓reduceIte, Int.neg_mul,
      Int.one_mul, Int.zero_sub, Int.reduceNeg, Int.reduceEq, Int.sub_eq_add_neg] at h ⊢ <;>
    exact h

/-- Unnormalized Fourier/Lloyd convolution at arbitrary center separation.
Different radii are allowed; with equal radii this is the Lloyd square. -/
theorem transform_lloyd_product (k : Nat) (ds : List Bool) (a b : Int) :
    weightedTransform k ds (fun z => lloyd k z a * lloyd k z b) =
      ((k:Int)+2)^ds.length * ballCount k ds a b := by
  induction ds generalizing a b with
  | nil =>
    simp only [weightedTransform, lloyd, ballCount, walk, List.length_nil, Int.pow_zero, Int.one_mul]
    split <;> rename_i ha <;> split <;> rename_i hb <;> simp [ha,hb]
  | cons d ds ih =>
    rw [weightedTransform, ← transform_smul, ← transform_add]
    have h₁ : (fun z =>
        lloyd k (false :: z) a * lloyd k (false :: z) b +
          nonzeroWeight k d * (lloyd k (true :: z) a * lloyd k (true :: z) b)) =
      (fun z => ((k:Int)+2) * step k d (fun x y => lloyd k z x * lloyd k z y) a b) := by
      funext z
      exact lloyd_pair_step k d z a b
    rw [h₁, transform_smul, transform_step]
    have h₂ : (fun x y => weightedTransform k ds (fun z => lloyd k z x * lloyd k z y)) =
        (fun x y => ((k:Int)+2)^ds.length * ballCount k ds x y) := by
      funext x y
      exact ih x y
    rw [h₂, List.length_cons, Int.pow_succ]
    change ((k:Int)+2) * step k d
      (fun x y => ((k:Int)+2)^ds.length * ballCount k ds x y) a b =
      (((k:Int)+2)^ds.length * ((k:Int)+2)) * step k d (ballCount k ds) a b
    have hs (c : Int) (F : Int → Int → Int) : step k d (fun x y => c * F x y) a b =
        c * step k d F a b := by
      cases d <;> simp only [step, Bool.false_eq_true, ↓reduceIte, Int.mul_add] <;> ac_rfl
    rw [hs]
    ac_rfl

#print axioms QuantumFormalizations.HammingBound.transform_lloyd_product
end QuantumFormalizations.HammingBound

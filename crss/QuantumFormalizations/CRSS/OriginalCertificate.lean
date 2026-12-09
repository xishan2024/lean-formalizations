import QuantumFormalizations.CRSS.OriginalData

namespace QuantumFormalizations.CRSS

/-- Multiply a finite list of polynomial coefficients by 1+c z. -/
def linearFactor (c : Int) (a : List Int) : List Int :=
  List.zipWith (· + ·) (a ++ [0]) (0 :: a.map (c * ·))

/-- Coefficients in ascending order of (1+3z)^(n-j)(1-z)^j. -/
def krawColumn (n j : Nat) : List Int :=
  (List.replicate (n-j) (3 : Int) ++ List.replicate j (-1 : Int)).foldl
    (fun a c => linearFactor c a) [1]

/-- Unnormalized binary quantum MacWilliams matrix. -/
def kraw (n i j : Nat) : Int := ((krawColumn n j)[i]?).getD 0

def paritySign (j : Nat) : Int := if j % 2 = 0 then 1 else -1

def table121 : Array (Array Int) :=
  ((List.range 122).map (fun j => (krawColumn 121 j).toArray)).toArray

def intSum (n : Nat) (f : Nat → Int) : Int :=
  ((List.range n).map f).sum

theorem table121_get {i j : Nat} (hj : j < 122) :
    (table121[j]!)[i]! = kraw 121 i j := by
  have he : table121[j]! = (krawColumn 121 j).toArray := by
    change (((List.range 122).map (fun j => (krawColumn 121 j).toArray)).toArray)[j]!
      = (krawColumn 121 j).toArray
    simp [List.getElem?_range hj]
  rw [he, List.getElem!_toArray]
  exact List.getElem!_eq_getElem?_getD

def shadowColumnCoeff (i j : Nat) : Int := paritySign j * kraw 121 i j

def primalTransform (i : Nat) (shadow : Bool) : Int :=
  intSum 122 fun j =>
    primalNumerators[j]! * (if shadow then paritySign j else 1) * (table121[j]!)[i]!

def primalRowCheck (i : Nat) : Bool :=
  let a := primalNumerators[i]!
  let b := primalTransform i false
  let s := primalTransform i true
  decide (0 ≤ a ∧ 0 ≤ s ∧ 3 * (2 : Int)^121 * a ≤ 4*b ∧
    (i < 41 → 3 * (2 : Int)^121 * a = 4*b))

set_option maxHeartbeats 0 in
theorem primalNormCheck :
    0 < primalDenominator ∧ primalNumerators[0]! = primalDenominator ∧
    primalNumerators[40]! * 156431 =
      primalDenominator * 126126776423489750405 := by decide +kernel

set_option maxHeartbeats 0 in
theorem primalAllCheck : (List.range 122).all primalRowCheck = true := by
  native_decide

/-- Dynamically pad the residue vectors with zeros. -/
def cert (a : Array Int) (i : Nat) : Int := (a[i]?).getD 0

def identityColumn (u v w : Array Int) (j : Nat) : Int :=
  (2 : Int)^121 * cert u j + intSum 122 (fun i =>
    (cert v i + paritySign j * cert w i) * (table121[j]!)[i]!)

def pureSignCheck (i : Nat) : Bool := decide (
  0 ≤ cert pureW i ∧
  ((i = 0 ∨ 41 ≤ i) → 0 ≤ cert pureU i ∧ 0 ≤ cert pureV i))

def boundSignCheck (i : Nat) : Bool := decide (
  0 ≤ cert boundW i ∧ 0 ≤ 2 * cert boundU i + cert boundV i ∧
  (41 ≤ i → 0 ≤ cert boundV i))

theorem pureSigns : 0 < cert pureU 0 ∧ (List.range 122).all pureSignCheck = true := by
  decide +kernel

theorem boundSigns :
    0 < 2 * cert boundU 0 + cert boundV 0 ∧ (List.range 122).all boundSignCheck = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem pureIdentityCheck :
    (List.range 122).all (fun j => decide (identityColumn pureU pureV pureW j = 0))
      = true := by
  native_decide

set_option maxHeartbeats 0 in
theorem boundIdentityCheck :
    (List.range 122).all (fun j => decide (identityColumn boundU boundV boundW j = 0))
      = true := by
  native_decide

/-- The length-121 transform identities, checked on the entire integer matrix. -/
def involutionEntryCheck (i j : Nat) : Bool :=
  decide ((intSum 122 fun l => (table121[l]!)[i]! * (table121[j]!)[l]!) =
    if i = j then (2 : Int)^242 else 0)

def conjugacyEntryCheck (i j : Nat) : Bool :=
  decide ((intSum 122 fun l =>
      (table121[l]!)[i]! * paritySign l * (table121[j]!)[l]!) =
    -(2 : Int)^121 * paritySign i * paritySign j * (table121[j]!)[i]!)

set_option maxHeartbeats 0 in
theorem involutionCheck :
    (List.range 122).all (fun i => (List.range 122).all (involutionEntryCheck i)) = true := by
  native_decide

set_option maxHeartbeats 0 in
theorem conjugacyCheck :
    (List.range 122).all (fun i => (List.range 122).all (conjugacyEntryCheck i)) = true := by
  native_decide

set_option maxHeartbeats 0 in
theorem normalizationCheck :
    (List.range 122).all
      (fun j => decide ((table121[j]!)[0]! = 1)) = true := by native_decide

end QuantumFormalizations.CRSS

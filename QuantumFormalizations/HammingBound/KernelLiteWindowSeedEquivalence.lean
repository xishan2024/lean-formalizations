module

public import QuantumFormalizations.HammingBound.KernelLiteWindow
public import Mathlib.Data.Nat.Choose.Basic
@[expose] public section
namespace HammingKernelLiteWindow
open HammingKernelLite

def weight (c k : Nat) : Nat := Nat.choose (2*k+c) c * 7^c * Nat.choose (2*k) k

lemma fastChoose_eq (n j : Nat) : fastChoose n j = Nat.choose n j := by
  induction j with
  | zero => simp [fastChoose]
  | succ j ih =>
    rw [fastChoose, ih, ← Nat.choose_succ_right_eq]
    exact Nat.mul_div_cancel _ (Nat.succ_pos _)

lemma weight_factorial (c k : Nat) :
    weight c k * (c.factorial * k.factorial^2) = (2*k+c).factorial * 7^c := by
  have h₁ := Nat.choose_mul_factorial_mul_factorial (n := 2*k+c) (k := c) (by omega)
  have h₂ := Nat.choose_mul_factorial_mul_factorial (n := 2*k) (k := k) (by omega)
  rw [show 2*k+c-c=2*k by omega] at h₁
  rw [show 2*k-k=k by omega] at h₂
  calc
    _ = (Nat.choose (2*k+c) c * c.factorial) *
      (Nat.choose (2*k) k * k.factorial * k.factorial) * 7^c := by unfold weight; rw [Nat.pow_two]; ac_rfl
    _ = _ := by rw [h₂, h₁]

lemma weight_prev_mul (c k : Nat) :
    weight (c+1) k * ((2*k+c+2)*(c+1))
      = weight c (k+1) * (7*(k+1)^2) := by
  have h₁ := weight_factorial (c+1) k
  have h₂ := weight_factorial c (k+1)
  rw [show 2*k+(c+1)=2*k+c+1 by omega, Nat.factorial_succ c, Nat.pow_succ] at h₁
  rw [show 2*(k+1)+c=2*k+c+1+1 by omega, Nat.factorial_succ (2*k+c+1), Nat.factorial_succ k] at h₂
  apply Nat.mul_right_cancel (m := c.factorial*k.factorial^2)
    (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (Nat.factorial_pos _)))
  calc
    _ = (weight (c+1) k * ((c+1)*c.factorial*k.factorial^2)) * (2*k+c+2)  := by ac_rfl
    _ = ((2*k+c+1).factorial*(7^c*7)) * (2*k+c+2) := by
      exact congrArg (fun x => x*(2*k+c+2)) h₁
    _ = ((2*k+c+1+1)*(2*k+c+1).factorial*7^c)*7 := by
      rw [show 2*k+c+1+1=2*k+c+2 by omega]; ac_rfl
    _ = _ := by rw [← h₂]; simp only [Nat.pow_two]; ac_rfl

lemma weight_prev_div (c k : Nat) :
    weight c (k+1) * 7 * (k+1)^2 / ((2*k+c+2)*(c+1)) = weight (c+1) k := by
  rw [Nat.mul_assoc, ← weight_prev_mul]
  exact Nat.mul_div_cancel _ (Nat.mul_pos (by omega) (Nat.succ_pos _))

lemma seeded_high (n t s : Nat) (ht : t ≤ s) (hs : s ≤ 2*t) :
    fromSeedIncrement n t s (weight (2*t-s) (s-t)) = fastBalancedIncrement n t s := by
  have h₁ : s - 2*(s-t) = 2*t-s := by omega
  have h₂ : t+(s-t)-s = 0 := by omega
  have h₃ : 2*(s-t)+(2*t-s) = s := by omega
  simp [fromSeedIncrement, fastBalancedIncrement, h₁, h₂, h₃, fastChoose_eq, weight]

lemma prevSeed_high (t s : Nat) (ht : t < s) (hs : s ≤ 2*t) :
    prevBalancedSeed t s (weight (2*t-s) (s-t)) =
      weight (2*t-(s-1)) (s-1-t) := by
  let c := 2*t-s
  let k := s-1-t
  have h₁ : s-t=k+1 := by dsimp [k]; omega
  have h₂ : 2*t-(s-1)=c+1 := by dsimp [c]; omega
  have h₃ : s = 2*k+c+2 := by dsimp [c,k]; omega
  unfold prevBalancedSeed
  change weight c (s-t) * 7 * (s-t)^2 / (s*(c+1)) = weight (2*t-(s-1)) k
  rw [h₁, h₂]
  conv_lhs => rhs; lhs; rw [h₃]
  exact weight_prev_div c k

def baselineAcc (n t : Nat) : Nat → Nat → Int → List Int → List Int
  | 0, _s, _v, out => out
  | m+1, s, v, out =>
    let z := fastBalancedIncrement n t s + v
    baselineAcc n t m (s-1) z (z::out)

lemma suffixSeedAcc_eq (n t : Nat) (m s : Nat) (v : Int) (out : List Int)
    (hs : s ≤ 2*t) (hm : t+m ≤ s+1) :
    suffixSeedAcc n t m s (weight (2*t-s) (s-t)) v out = baselineAcc n t m s v out := by
  induction m generalizing s v out with
  | zero => rfl
  | succ m ih =>
    have ht : t ≤ s := by omega
    rw [suffixSeedAcc, baselineAcc, seeded_high n t s ht hs]
    cases m with
    | zero => rfl
    | succ m =>
      have ht' : t < s := by omega
      rw [prevSeed_high t s ht' hs]
      exact ih _ _ _ (by omega) (by omega)

lemma baselineAcc_eq (n t m r : Nat) :
    baselineAcc n t m (2*t-r) ((balancedSuffix n t r).headD 0) (balancedSuffix n t r) =
      balancedSuffix n t (r+m) := by
  induction m generalizing r with
  | zero => simp [baselineAcc]
  | succ m ih =>
    rw [baselineAcc, show 2*t-r-1=2*t-(r+1) by omega]
    change baselineAcc n t m (2*t-(r+1)) ((balancedSuffix n t (r+1)).headD 0)
      (balancedSuffix n t (r+1)) = balancedSuffix n t (r+(m+1))
    rw [ih, show r+1+m=r+(m+1) by omega]

lemma highStart (t : Nat) (ht : 100 ≤ t) : t ≤ finiteBridgeStart t := by
  unfold finiteBridgeStart
  rw [if_neg (by omega)]
  omega

theorem suffixSeed_eq (n t : Nat) (ht : 100 ≤ t) :
    suffixSeed n t = balancedSuffix n t (2*t+1-finiteBridgeStart t) := by
  let m := 2*t+1-finiteBridgeStart t
  have hb := highStart t ht
  have h₀ : weight (2*t-2*t) (2*t-t) = fastChoose (2*t) t := by
    simp [weight, fastChoose_eq, show 2*t-t=t by omega]
  unfold suffixSeed
  rw [← h₀, suffixSeedAcc_eq n t _ _ _ _ (by omega) (by omega)]
  simpa [m, balancedSuffix] using baselineAcc_eq n t m 0

theorem rowCheckSeed_eq (n t : Nat) (u : RowSeed) (ht : 100 ≤ t) :
    rowCheckSeed t n u = rowCheck t n u := by
  simp [rowCheckSeed, rowCheck, windowOverlaps, suffixSeed_eq n t ht]

theorem rowBlockSeed_eq (t n w : Nat) (ht : 100 ≤ t) :
    rowBlockSeed t n w = rowBlockReference t n w := by
  have h : rowCheckSeed t = rowCheck t := by
    funext n u
    exact rowCheckSeed_eq n t u ht
  rw [rowBlockSeed, rowBlockReference, h]

theorem rowBlock_eq_reference (t n w : Nat) :
    rowBlock t n w = rowBlockReference t n w := by
  by_cases h : 100 ≤ t
  · simpa only [rowBlock, if_pos h] using rowBlockSeed_eq t n w h
  · simp only [rowBlock, if_neg h]

#print axioms rowBlock_eq_reference
end HammingKernelLiteWindow
end

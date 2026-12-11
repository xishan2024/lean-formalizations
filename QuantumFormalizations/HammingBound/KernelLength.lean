module
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section
namespace HammingKernelLength
open scoped BigOperators

def weight (b n t : ℕ) : ℕ := n.choose t * b^t
def volume (b n t : ℕ) : ℕ := ∑ i ∈ Finset.range (t+1), weight b n i

theorem volume_succ (b n t : ℕ) :
    volume b n (t+1) = volume b n t + weight b n (t+1) := by
  unfold volume
  rw [Finset.sum_range_succ]

theorem weight_pascal (b n t : ℕ) :
    weight b (n+1) (t+1) = weight b n (t+1) + b*weight b n t := by
  unfold weight
  rw [Nat.choose_succ_succ', pow_succ]
  ring

theorem volume_pascal (b n t : ℕ) :
    volume b (n+1) t + b*weight b n t = (b+1)*volume b n t := by
  induction t with
  | zero => simp [volume, weight, Nat.add_comm]
  | succ t ih =>
    calc
      _ = (volume b (n+1) t + b*weight b n t)
            + (b+1)*weight b n (t+1) := by
          rw [volume_succ, weight_pascal]
          ring
      _ = _ := by
          rw [ih, volume_succ]
          ring

/-- One exact update for consecutive lengths. The old weight is kept by the caller
if it also needs the first Lloyd coefficient at the new length. -/
def step (b n t v w : ℕ) : ℕ × ℕ :=
  ((b+1)*v-b*w, (n+1)*w/(n+1-t))

theorem step_exact (b n t : ℕ) (ht : t ≤ n) :
    step b n t (volume b n t) (weight b n t) =
      (volume b (n+1) t, weight b (n+1) t) := by
  apply Prod.ext
  · change (b+1)*volume b n t - b*weight b n t = _
    rw [← volume_pascal]
    omega
  · change (n+1)*weight b n t / (n+1-t) = _
    have hmul : (n+1)*weight b n t = weight b (n+1) t*(n+1-t) := by
      unfold weight
      calc
        _ = (n.choose t*(n+1))*b^t := by ring
        _ = _ := by rw [Nat.choose_mul_succ_eq]; ring
    rw [hmul, Nat.mul_div_cancel _ (by omega : 0 < n+1-t)]

/-- With the preceding top-shell weight, each update supplies both Lloyd starting
values for the next length without recomputing the degree recurrence. -/
structure RowSeed where
  vol : ℕ
  edge : ℕ
  prevEdge : ℕ

def rowSeed (b n t : ℕ) : RowSeed :=
  ⟨volume b n t, weight b n t, weight b (n-1) t⟩

def nextRowSeed (b n t : ℕ) (u : RowSeed) : RowSeed :=
  let vw := step b n t u.vol u.edge
  ⟨vw.1, vw.2, u.edge⟩

theorem nextRowSeed_exact (b n t : ℕ) (ht : t ≤ n) :
    nextRowSeed b n t (rowSeed b n t) = rowSeed b (n+1) t := by
  unfold nextRowSeed rowSeed
  dsimp only
  rw [step_exact b n t ht, Nat.add_sub_cancel]

/-- Traverse one exact contiguous interval using a single expensive initial seed. -/
def checkRows (b t : ℕ) (test : ℕ → RowSeed → Bool) :
    ℕ → ℕ → RowSeed → Bool
  | 0, _, _ => true
  | m+1, n, u => test n u && checkRows b t test m (n+1) (nextRowSeed b n t u)

theorem checkRows_exact (b n t m : ℕ) (ht : t ≤ n) (test : ℕ → RowSeed → Bool) :
    checkRows b t test m n (rowSeed b n t) =
      (List.range m).all (fun i => test (n+i) (rowSeed b (n+i) t)) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [checkRows, nextRowSeed_exact b n t ht, ih (n+1) (by omega), List.range_succ_eq_map]
    simp only [List.all_cons, List.all_map, Function.comp_def, Nat.add_zero]
    congr 1
    apply congrArg ((List.range m).all)
    funext i
    rw [show n+1+i=n+(i+1) by omega]

#print axioms step_exact
#print axioms checkRows_exact
end HammingKernelLength

module
public import Std

@[expose] public section
namespace HammingKernelChunks

/-- Runs a Boolean certificate on a consecutive interval. -/
def checkInterval (test : Nat → Bool) (start length : Nat) : Bool :=
  (List.range length).all (fun i => test (start + i))

/-- Splitting certificates preserves the checked interval exactly. -/
theorem checkInterval_split (test : Nat → Bool) (start m n : Nat) :
    checkInterval test start (m+n) =
      (checkInterval test start m && checkInterval test (start+m) n) := by
  simp [checkInterval, List.range_add, Function.comp_def, Nat.add_assoc]

theorem checkInterval_of_split (test : Nat → Bool) (start m n : Nat)
    (a : checkInterval test start m = true)
    (b : checkInterval test (start+m) n = true) :
    checkInterval test start (m+n) = true := by
  simp [checkInterval_split, a, b]

def bridgeValid (t n : Nat) : Prop := 72*t < 17*n ∧ 84*n < 84 + 373*t
instance (t n : Nat) : Decidable (bridgeValid t n) := by unfold bridgeValid; infer_instance

def firstBridge (t : Nat) : Nat := 72*t/17 + 1
def countBridge (t : Nat) : Nat := (83+373*t)/84 + 1 - firstBridge t

/-- The native proof previously skipped invalid lengths inside a larger loop.
The compact interval tests precisely the same valid lengths and can be split
into short certificates with the kernel. -/
theorem tightBridge_eq (test : Nat → Bool) (t : Nat) :
    (List.range (5*t+2)).all (fun n => if bridgeValid t n then test n else true) =
      checkInterval test (firstBridge t) (countBridge t) := by
  apply Bool.eq_iff_iff.mpr
  simp only [checkInterval, List.all_eq_true, List.mem_range]
  constructor
  · intro h i hi
    have hvalid : bridgeValid t (firstBridge t + i) := by
      simp only [bridgeValid, firstBridge, countBridge] at *
      omega
    have hlt : firstBridge t + i < 5*t+2 := by
      simp only [bridgeValid, firstBridge] at hvalid ⊢
      omega
    simpa only [hvalid, ite_true] using h _ hlt
  · intro h n _
    by_cases hvalid : bridgeValid t n
    · have hlo : firstBridge t ≤ n := by
        simp only [bridgeValid, firstBridge] at hvalid ⊢
        omega
      have hidx : n - firstBridge t < countBridge t := by
        simp only [bridgeValid, firstBridge, countBridge] at hvalid hlo ⊢
        omega
      simpa only [hvalid, ite_true, Nat.add_sub_of_le hlo] using h _ hidx
    · simp only [hvalid, ite_false]

#print axioms checkInterval_of_split
#print axioms tightBridge_eq
end HammingKernelChunks

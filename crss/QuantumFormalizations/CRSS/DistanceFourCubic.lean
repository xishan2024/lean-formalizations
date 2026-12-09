import Mathlib.Tactic.Linarith
import QuantumFormalizations.CRSS.DistanceFourLargeData
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0
set_option maxRecDepth 1024

private def cubic4 (d : D4Data) (n : Nat) (x s : Int) : Int :=
  (d4CertW d 0-s*d4CertH d 0)*6 +
  (d4CertW d 1-s*d4CertH d 1)*(6*x) +
  (d4CertW d 2-s*d4CertH d 2)*(3*(x^2-2*x-3*(n:Int))) +
  (d4CertW d 3-s*d4CertH d 3)*(x^3-6*x^2+(14-9*(n:Int))*x+12*(n:Int))

private theorem pair_roots_nonnegative {x a b : Int}
    (hab : a ≤ b) (hx : x ≤ a ∨ b ≤ x) : 0 ≤ (x-a)*(x-b) := by
  rcases hx with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans hab))
  · exact mul_nonneg (sub_nonneg.mpr (hab.trans h)) (sub_nonneg.mpr h)

/-- Sign proof on both parity grids for the all-length cubic certificates.
The displayed identities are checked by polynomial normalization. -/
theorem d4_large_cubic_nonnegative (r k i : Nat) (hr : r<8) (hi : i ≤ 512+r+8*k) :
    d4CertSixF (512+r+8*k) (d4LargeData r k) i ≥ 0 := by
  let n : Nat := 512+r+8*k
  let t : Int := k
  let x : Int := 3*(n:Int)-4*(i:Int)
  have ht : 0 ≤ t := by positivity
  have htn : (n:Int) = 512+(r:Int)+8*t := by push_cast; rfl
  have hxdef : x = 3*(512+(r:Int)+8*t)-4*(i:Int) := by simp [x,htn]
  change d4CertSixF n (d4LargeData r k) i ≥ 0
  have hconv : d4CertSixF n (d4LargeData r k) i =
      cubic4 (d4LargeData r k) n x (paritySign i) := by
    norm_num [d4CertSixF,intSum,List.range_succ,sixKraw,cubic4,x] <;> ring
  rw [hconv]
  interval_cases r
  · by_cases hp : i%2 = 0
    · have he : 0 ≤ 8*t + x + 512 := by dsimp [n,t,x] at *; omega
      have hh : 0 ≤ (x-(0:Int))*(x-(8:Int)) :=
        pair_roots_nonnegative (by decide) (by dsimp [n,t,x] at *; omega)
      have hc : (0:Int) ≤ 21*t + 1338 := by positivity
      have hfact : cubic4 (d4LargeData 0 k) n x (paritySign i) =
          (21*t + 1338)*(8*t + x + 512)*((x-(0:Int))*(x-(8:Int))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
    · have he : 0 ≤ 8*t + x + 508 := by dsimp [n,t,x] at *; omega
      have hL : 0 ≤ 7*t + 446 := by positivity
      have hminus : 0 ≤ -(-108*t - 6888) := by ring_nf; positivity
      have hplus : 0 ≤ 4*t + 248 := by positivity
      have hsplit : x ≤ (-12:Int) ∨ x = (-4:Int) ∨ (4:Int) ≤ x := by
        dsimp [n,t,x] at *
        omega
      have hh : 0 ≤ (x-(-4:Int))*((7*t + 446)*x+(-24*t - 1536)) := by
        rcases hsplit with hl|hz|hr
        · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by omega))
          have h := mul_le_mul_of_nonneg_left hl hL
          linarith only [h,hminus]
        · rw [hz, sub_self, zero_mul]
        · apply mul_nonneg (sub_nonneg.mpr (by omega))
          have h := mul_le_mul_of_nonneg_left hr hL
          linarith only [h,hplus]
      have hc : (0:Int) ≤ 3 := by positivity
      have hfact : cubic4 (d4LargeData 0 k) n x (paritySign i) =
          (3)*(8*t + x + 508)*((x-(-4:Int))*((7*t + 446)*x+(-24*t - 1536))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
  · by_cases hp : i%2 = 0
    · have he : 0 ≤ 8*t + x + 509 := by dsimp [n,t,x] at *; omega
      have hL : 0 ≤ 4*t^2 + 509*t + 16191 := by positivity
      have hminus : 0 ≤ -(-28*t^2 - 3578*t - 114300) := by ring_nf; positivity
      have hplus : 0 ≤ 36*t^2 + 4566*t + 144756 := by positivity
      have hsplit : x ≤ (-5:Int) ∨ x = (3:Int) ∨ (11:Int) ≤ x := by
        dsimp [n,t,x] at *
        omega
      have hh : 0 ≤ (x-(3:Int))*((4*t^2 + 509*t + 16191)*x+(-8*t^2 - 1033*t - 33345)) := by
        rcases hsplit with hl|hz|hr
        · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by omega))
          have h := mul_le_mul_of_nonneg_left hl hL
          linarith only [h,hminus]
        · rw [hz, sub_self, zero_mul]
        · apply mul_nonneg (sub_nonneg.mpr (by omega))
          have h := mul_le_mul_of_nonneg_left hr hL
          linarith only [h,hplus]
      have hc : (0:Int) ≤ 3 := by positivity
      have hfact : cubic4 (d4LargeData 1 k) n x (paritySign i) =
          (3)*(8*t + x + 509)*((x-(3:Int))*((4*t^2 + 509*t + 16191)*x+(-8*t^2 - 1033*t - 33345))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
    · have he : 0 ≤ 8*t + x + 513 := by dsimp [n,t,x] at *; omega
      have hL : 0 ≤ 4*t^2 + 509*t + 16191 := by positivity
      have hminus : 0 ≤ -(-60*t^2 - 7638*t - 243060) := by ring_nf; positivity
      have hplus : 0 ≤ 4*t^2 + 506*t + 15996 := by positivity
      have hsplit : x ≤ (-9:Int) ∨ x = (-1:Int) ∨ (7:Int) ≤ x := by
        dsimp [n,t,x] at *
        omega
      have hh : 0 ≤ (x-(-1:Int))*((4*t^2 + 509*t + 16191)*x+(-24*t^2 - 3057*t - 97341)) := by
        rcases hsplit with hl|hz|hr
        · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by omega))
          have h := mul_le_mul_of_nonneg_left hl hL
          linarith only [h,hminus]
        · rw [hz, sub_self, zero_mul]
        · apply mul_nonneg (sub_nonneg.mpr (by omega))
          have h := mul_le_mul_of_nonneg_left hr hL
          linarith only [h,hplus]
      have hc : (0:Int) ≤ 3 := by positivity
      have hfact : cubic4 (d4LargeData 1 k) n x (paritySign i) =
          (3)*(8*t + x + 513)*((x-(-1:Int))*((4*t^2 + 509*t + 16191)*x+(-24*t^2 - 3057*t - 97341))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
  · by_cases hp : i%2 = 0
    · have he : 0 ≤ 8*t + x + 514 := by dsimp [n,t,x] at *; omega
      have hh : 0 ≤ (x-(-2:Int))*(x-(6:Int)) :=
        pair_roots_nonnegative (by decide) (by dsimp [n,t,x] at *; omega)
      have hc : (0:Int) ≤ 3 := by positivity
      have hfact : cubic4 (d4LargeData 2 k) n x (paritySign i) =
          (3)*(8*t + x + 514)*((x-(-2:Int))*(x-(6:Int))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
    · have he : 0 ≤ 8*t + x + 510 := by dsimp [n,t,x] at *; omega
      have hh : 0 ≤ (x-(-2:Int))*(x-(2:Int)) :=
        pair_roots_nonnegative (by decide) (by dsimp [n,t,x] at *; omega)
      have hc : (0:Int) ≤ 3 := by positivity
      have hfact : cubic4 (d4LargeData 2 k) n x (paritySign i) =
          (3)*(8*t + x + 510)*((x-(-2:Int))*(x-(2:Int))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
  · by_cases hp : i%2 = 0
    · have he : 0 ≤ 8*t + x + 511 := by dsimp [n,t,x] at *; omega
      have hh : 0 ≤ (x-(1:Int))*(x-(9:Int)) :=
        pair_roots_nonnegative (by decide) (by dsimp [n,t,x] at *; omega)
      have hc : (0:Int) ≤ 3 := by positivity
      have hfact : cubic4 (d4LargeData 3 k) n x (paritySign i) =
          (3)*(8*t + x + 511)*((x-(1:Int))*(x-(9:Int))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
    · have he : 0 ≤ 8*t + x + 515 := by dsimp [n,t,x] at *; omega
      have hh : 0 ≤ (x-(-3:Int))*(x-(5:Int)) :=
        pair_roots_nonnegative (by decide) (by dsimp [n,t,x] at *; omega)
      have hc : (0:Int) ≤ 3 := by positivity
      have hfact : cubic4 (d4LargeData 3 k) n x (paritySign i) =
          (3)*(8*t + x + 515)*((x-(-3:Int))*(x-(5:Int))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
  · by_cases hp : i%2 = 0
    · have he : 0 ≤ 8*t + x + 516 := by dsimp [n,t,x] at *; omega
      have hL : 0 ≤ 32*t^2 + 4084*t + 130293 := by positivity
      have hminus : 0 ≤ -(-128*t^2 - 16288*t - 518076) := by ring_nf; positivity
      have hplus : 0 ≤ 384*t^2 + 49056*t + 1566612 := by positivity
      have hsplit : x ≤ (-4:Int) ∨ x = (4:Int) ∨ (12:Int) ≤ x := by
        dsimp [n,t,x] at *
        omega
      have hh : 0 ≤ (x-(4:Int))*((32*t^2 + 4084*t + 130293)*x+(48*t + 3096)) := by
        rcases hsplit with hl|hz|hr
        · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by omega))
          have h := mul_le_mul_of_nonneg_left hl hL
          linarith only [h,hminus]
        · rw [hz, sub_self, zero_mul]
        · apply mul_nonneg (sub_nonneg.mpr (by omega))
          have h := mul_le_mul_of_nonneg_left hr hL
          linarith only [h,hplus]
      have hc : (0:Int) ≤ 3 := by positivity
      have hfact : cubic4 (d4LargeData 4 k) n x (paritySign i) =
          (3)*(8*t + x + 516)*((x-(4:Int))*((32*t^2 + 4084*t + 130293)*x+(48*t + 3096))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
    · have he : 0 ≤ 8*t + x + 512 := by dsimp [n,t,x] at *; omega
      have hL : 0 ≤ 4*t + 255 := by positivity
      have hminus : 0 ≤ -(-48*t - 3072) := by ring_nf; positivity
      have hplus : 0 ≤ 16*t + 1008 := by positivity
      have hsplit : x ≤ (-8:Int) ∨ x = (0:Int) ∨ (8:Int) ≤ x := by
        dsimp [n,t,x] at *
        omega
      have hh : 0 ≤ (x-(0:Int))*((4*t + 255)*x+(-16*t - 1032)) := by
        rcases hsplit with hl|hz|hr
        · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by omega))
          have h := mul_le_mul_of_nonneg_left hl hL
          linarith only [h,hminus]
        · rw [hz, sub_self, zero_mul]
        · apply mul_nonneg (sub_nonneg.mpr (by omega))
          have h := mul_le_mul_of_nonneg_left hr hL
          linarith only [h,hplus]
      have hc : (0:Int) ≤ 24*t + 1545 := by positivity
      have hfact : cubic4 (d4LargeData 4 k) n x (paritySign i) =
          (24*t + 1545)*(8*t + x + 512)*((x-(0:Int))*((4*t + 255)*x+(-16*t - 1032))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
  · by_cases hp : i%2 = 0
    · have he : 0 ≤ 8*t + x + 513 := by dsimp [n,t,x] at *; omega
      have hh : 0 ≤ (x-(-1:Int))*(x-(7:Int)) :=
        pair_roots_nonnegative (by decide) (by dsimp [n,t,x] at *; omega)
      have hc : (0:Int) ≤ 3 := by positivity
      have hfact : cubic4 (d4LargeData 5 k) n x (paritySign i) =
          (3)*(8*t + x + 513)*((x-(-1:Int))*(x-(7:Int))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
    · have he : 0 ≤ 8*t + x + 517 := by dsimp [n,t,x] at *; omega
      have hh : 0 ≤ (x - 3)^2 := sq_nonneg _
      have hc : (0:Int) ≤ 3 := by positivity
      have hfact : cubic4 (d4LargeData 5 k) n x (paritySign i) =
          (3)*(8*t + x + 517)*((x - 3)^2) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
  · by_cases hp : i%2 = 0
    · have he : 0 ≤ 8*t + x + 518 := by dsimp [n,t,x] at *; omega
      have hh : 0 ≤ (x-(-2:Int))*(x-(2:Int)) :=
        pair_roots_nonnegative (by decide) (by dsimp [n,t,x] at *; omega)
      have hc : (0:Int) ≤ 6 := by positivity
      have hfact : cubic4 (d4LargeData 6 k) n x (paritySign i) =
          (6)*(8*t + x + 518)*((x-(-2:Int))*(x-(2:Int))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
    · have he : 0 ≤ 8*t + x + 518 := by dsimp [n,t,x] at *; omega
      have hh : 0 ≤ (x-(-2:Int))*(x-(2:Int)) :=
        pair_roots_nonnegative (by decide) (by dsimp [n,t,x] at *; omega)
      have hc : (0:Int) ≤ 6 := by positivity
      have hfact : cubic4 (d4LargeData 6 k) n x (paritySign i) =
          (6)*(8*t + x + 518)*((x-(-2:Int))*(x-(2:Int))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
  · by_cases hp : i%2 = 0
    · have he : 0 ≤ 8*t + x + 515 := by dsimp [n,t,x] at *; omega
      have hh : 0 ≤ (x-(-3:Int))*(x-(5:Int)) :=
        pair_roots_nonnegative (by decide) (by dsimp [n,t,x] at *; omega)
      have hc : (0:Int) ≤ 3*t + 195 := by positivity
      have hfact : cubic4 (d4LargeData 7 k) n x (paritySign i) =
          (3*t + 195)*(8*t + x + 515)*((x-(-3:Int))*(x-(5:Int))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh
    · have he : 0 ≤ 8*t + x + 519 := by dsimp [n,t,x] at *; omega
      have hL : 0 ≤ t + 65 := by positivity
      have hminus : 0 ≤ -(-8*t - 522) := by ring_nf; positivity
      have hplus : 0 ≤ 8*t + 518 := by positivity
      have hsplit : x ≤ (-7:Int) ∨ x = (1:Int) ∨ (9:Int) ≤ x := by
        dsimp [n,t,x] at *
        omega
      have hh : 0 ≤ (x-(1:Int))*((t + 65)*x+(-t - 67)) := by
        rcases hsplit with hl|hz|hr
        · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (by omega))
          have h := mul_le_mul_of_nonneg_left hl hL
          linarith only [h,hminus]
        · rw [hz, sub_self, zero_mul]
        · apply mul_nonneg (sub_nonneg.mpr (by omega))
          have h := mul_le_mul_of_nonneg_left hr hL
          linarith only [h,hplus]
      have hc : (0:Int) ≤ 3 := by positivity
      have hfact : cubic4 (d4LargeData 7 k) n x (paritySign i) =
          (3)*(8*t + x + 519)*((x-(1:Int))*((t + 65)*x+(-t - 67))) := by
        simp [cubic4,d4LargeData,d4CertW,d4CertH,paritySign,hp,htn,t]
        ring
      rw [hfact]
      exact mul_nonneg (mul_nonneg hc he) hh

end QuantumFormalizations.CRSS

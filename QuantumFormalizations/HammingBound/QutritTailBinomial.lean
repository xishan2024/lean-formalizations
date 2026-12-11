module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- The combinatorial transfer used in the qutrit high-separation tail:
changing one joint-disagreement coordinate to two single disagreements has
the stated exact multinomial ratio. -/
theorem qutrit_tail_multinomial_transfer (c k : ℕ) :
    let j := c+2*k+1
    (j+1)*(c+1)*j.choose (c+1)*(2*k).choose k =
      (k+1)^2*(j+1).choose c*(2*(k+1)).choose (k+1) := by
  dsimp only
  let j := c+2*k+1
  have ej : c+1+2*k=j := by dsimp [j]; omega
  have ej' : c+2*(k+1)=j+1 := by dsimp [j]; omega
  change (j+1)*(c+1)*j.choose (c+1)*(2*k).choose k =
      (k+1)^2*(j+1).choose c*(2*(k+1)).choose (k+1)
  have e1 := Nat.choose_mul_factorial_mul_factorial (n:=j) (k:=c+1) (by omega)
  have e2 := Nat.choose_mul_factorial_mul_factorial (n:=2*k) (k:=k) (by omega)
  have e3 := Nat.choose_mul_factorial_mul_factorial (n:=j+1) (k:=c) (by omega)
  have e4 := Nat.choose_mul_factorial_mul_factorial (n:=2*(k+1)) (k:=k+1) (by omega)
  rw [show j-(c+1)=2*k by omega,Nat.factorial_succ c] at e1
  rw [show 2*k-k=k by omega] at e2
  rw [show j+1-c=2*(k+1) by omega,Nat.factorial_succ j] at e3
  rw [show 2*(k+1)-(k+1)=k+1 by omega,Nat.factorial_succ k] at e4
  apply Nat.eq_of_mul_eq_mul_right (show 0<c.factorial*k.factorial*k.factorial by positivity)
  calc
    _ = (j+1)*(j.choose (c+1)*((c+1)*c.factorial))*
        ((2*k).choose k*k.factorial*k.factorial) := by ring
    _ = (j+1)*j.factorial := by rw [e2,mul_assoc,e1]
    _ = ((j+1).choose c*c.factorial)*
        ((2*(k+1)).choose (k+1)*((k+1)*k.factorial)*((k+1)*k.factorial)) := by rw [e4,e3]
    _ = _ := by ring

theorem qutrit_tail_weight_transfer (c k N e : ℕ) :
    let j := c+2*k+1
    7*(k+1)^2*((j+1).choose c*7^c*(2*(k+1)).choose (k+1)*(N.choose e*8^e)) ≤
      (j+1)*(c+1)*(j.choose (c+1)*7^(c+1)*(2*k).choose k*((N+1).choose e*8^e)) := by
  dsimp only
  let j := c+2*k+1
  change 7*(k+1)^2*((j+1).choose c*7^c*(2*(k+1)).choose (k+1)*(N.choose e*8^e)) ≤
      (j+1)*(c+1)*(j.choose (c+1)*7^(c+1)*(2*k).choose k*((N+1).choose e*8^e))
  calc
    _ = ((k+1)^2*(j+1).choose c*(2*(k+1)).choose (k+1))*(7^(c+1)*8^e)*(N.choose e) := by ring
    _ = ((j+1)*(c+1)*j.choose (c+1)*(2*k).choose k)*(7^(c+1)*8^e)*(N.choose e) := by
      rw [←qutrit_tail_multinomial_transfer c k]
    _ ≤ ((j+1)*(c+1)*j.choose (c+1)*(2*k).choose k)*(7^(c+1)*8^e)*((N+1).choose e) :=
      Nat.mul_le_mul_left _ (Nat.choose_le_succ _ _)
    _ = _ := by ring

#print axioms QuantumFormalizations.HammingBound.qutrit_tail_weight_transfer
#print axioms QuantumFormalizations.HammingBound.qutrit_tail_multinomial_transfer
end QuantumFormalizations.HammingBound

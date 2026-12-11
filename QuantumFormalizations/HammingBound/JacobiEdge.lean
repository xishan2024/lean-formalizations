module

public import QuantumFormalizations.HammingBound.JacobiLocalBound

@[expose] public section

/-! Cancellation between a local edge and its two adjacent balanced nodes,
the exact algebra of (S69) and (S71). -/
namespace QuantumFormalizations.HammingBound

theorem central_odd_cast (m : ℕ) :
    ((m:ℤ)+1)*((2*m+1).choose m:ℤ) =
      (2*(m:ℤ)+1)*((2*m).choose m:ℤ) := by
  have h := Nat.choose_mul_succ_eq (2*m) m
  rw [show 2*m+1-m=m+1 by omega] at h
  have hh : (m+1)*(2*m+1).choose m=(2*m+1)*(2*m).choose m := by
    simpa only [mul_comm] using h.symm
  exact_mod_cast hh

theorem central_even_next (m : ℕ) :
    ((2*m+2).choose (m+1):ℤ)=2*((2*m+1).choose m:ℤ) := by
  rw [Nat.choose_succ_succ',Nat.choose_symm_half]
  push_cast
  ring

def typeWeight (s c : ℕ) : ℤ :=
  (s.choose c:ℤ)*((s-c).choose ((s-c)/2):ℤ)

theorem edge_local_ratio (i m : ℕ) :
    let s := i+2*m+2
    ((i:ℤ)+1)*typeWeight s (i+1)^2 =
      ((i:ℤ)+2)*typeWeight s i*typeWeight s (i+2) := by
  dsimp only
  let s := i+2*m+2
  let A := (s.choose i:ℤ)*((2*m+2).choose (m+1):ℤ)
  let U := (s.choose (i+1):ℤ)*((2*m+1).choose m:ℤ)
  let B := (s.choose (i+2):ℤ)*((2*m).choose m:ℤ)
  have hA : typeWeight s i=A := by
    unfold typeWeight
    rw [show s-i=2*m+2 by dsimp [s]; omega,show (2*m+2)/2=m+1 by omega]
  have hU : typeWeight s (i+1)=U := by
    unfold typeWeight
    rw [show s-(i+1)=2*m+1 by dsimp [s]; omega,show (2*m+1)/2=m by omega]
  have hB : typeWeight s (i+2)=B := by
    unfold typeWeight
    rw [show s-(i+2)=2*m by dsimp [s]; omega,show (2*m)/2=m by omega]
  have h₁ : ((i:ℤ)+1)*U=((m:ℤ)+1)*A := by
    have hx := Nat.choose_succ_right_eq s i
    rw [show s-i=2*m+2 by dsimp [s]; omega] at hx
    have hxZ : (s.choose (i+1):ℤ)*((i:ℤ)+1)=(s.choose i:ℤ)*(2*(m:ℤ)+2) := by
      exact_mod_cast hx
    dsimp [A,U]
    rw [central_even_next]
    linear_combination ((2*m+1).choose m:ℤ)*hxZ
  have h₂ : ((i:ℤ)+2)*B=((m:ℤ)+1)*U := by
    have hx := Nat.choose_succ_right_eq s (i+1)
    rw [show s-(i+1)=2*m+1 by dsimp [s]; omega] at hx
    have hxZ : (s.choose (i+2):ℤ)*((i:ℤ)+2)=(s.choose (i+1):ℤ)*(2*(m:ℤ)+1) := by
      exact_mod_cast hx
    dsimp [B,U]
    linear_combination ((2*m).choose m:ℤ)*hxZ - (s.choose (i+1):ℤ)*central_odd_cast m
  change ((i:ℤ)+1)*typeWeight s (i+1)^2 =
      ((i:ℤ)+2)*typeWeight s i*typeWeight s (i+2)
  rw [hA,hU,hB]
  linear_combination U*h₁-A*h₂

theorem edge_ratio_cleared (k N i m ρ : ℕ) :
    let s := i+2*m+2
    let dL := typeWeight s i * (k:ℤ)^i * (binomialWeight (k+1) N (ρ+1):ℤ)
    let e := typeWeight s (i+1) * (k:ℤ)^(i+1) * (binomialWeight (k+1) N ρ:ℤ)
    let dR := typeWeight s (i+2) * (k:ℤ)^(i+2) * (binomialWeight (k+1) N ρ:ℤ)
    ((i:ℤ)+1)*((k:ℤ)+1)*((N-ρ:ℕ):ℤ)*e^2 =
      ((i:ℤ)+2)*((ρ:ℤ)+1)*dL*dR := by
  dsimp only
  let s := i+2*m+2
  let w := (binomialWeight (k+1) N ρ:ℤ)
  let w' := (binomialWeight (k+1) N (ρ+1):ℤ)
  let l := typeWeight s i
  let e := typeWeight s (i+1)
  let r := typeWeight s (i+2)
  have hloc : ((i:ℤ)+1)*e^2=((i:ℤ)+2)*l*r := edge_local_ratio i m
  have hw : w'*((ρ:ℤ)+1)=w*((k:ℤ)+1)*((N-ρ:ℕ):ℤ) := by
    dsimp [w,w']
    exact_mod_cast binomialWeight_succ_mul (k+1) N ρ
  change ((i:ℤ)+1)*((k:ℤ)+1)*((N-ρ:ℕ):ℤ)*(e*(k:ℤ)^(i+1)*w)^2 =
    ((i:ℤ)+2)*((ρ:ℤ)+1)*(l*(k:ℤ)^i*w')*(r*(k:ℤ)^(i+2)*w)
  rw [show i+2=(i+1)+1 by omega, pow_succ (k:ℤ) (i+1),pow_succ (k:ℤ) i]
  linear_combination ((k:ℤ)^i)^2*(k:ℤ)^2*w^2*((k:ℤ)+1)*((N-ρ:ℕ):ℤ)*hloc -
    ((i:ℤ)+2)*l*r*((k:ℤ)^i)^2*(k:ℤ)^2*w*hw

#print axioms QuantumFormalizations.HammingBound.edge_local_ratio
#print axioms QuantumFormalizations.HammingBound.edge_ratio_cleared
end QuantumFormalizations.HammingBound

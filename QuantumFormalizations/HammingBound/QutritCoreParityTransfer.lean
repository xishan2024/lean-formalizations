module

public import QuantumFormalizations.HammingBound.JacobiEdge
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace QuantumFormalizations.HammingBound

private theorem cast_choose_length_step (n c : ℕ) (hc : c≤n+1) :
    (n.choose c:ℤ)*((n:ℤ)+1) =
      ((n+1).choose c:ℤ)*((n:ℤ)+1-c) := by
  have h := Nat.choose_mul_succ_eq n c
  push_cast [Nat.cast_sub hc,Nat.cast_add] at h ⊢
  exact_mod_cast h

private theorem binomialWeight_diag_succ (b n j : ℕ) :
    (binomialWeight b (n+1) (j+1):ℤ)*((j:ℤ)+1) =
      ((n:ℤ)+1)*(b:ℤ)*(binomialWeight b n j:ℤ) := by
  have h : (n+1)*n.choose j = (n+1).choose (j+1)*(j+1) := by
    calc
      _ = n.choose j*(n+1) := Nat.mul_comm _ _
      _ = (n+1).choose j*(n+1-j) := Nat.choose_mul_succ_eq n j
      _ = _ := (Nat.choose_succ_right_eq (n+1) j).symm
  have h' : ((n:ℤ)+1)*(n.choose j:ℤ) =
      ((n+1).choose (j+1):ℤ)*((j:ℤ)+1) := by exact_mod_cast h
  unfold binomialWeight
  push_cast
  rw [pow_succ]
  linear_combination -(b:ℤ)^(j+1)*h'

private theorem binomialWeight_length_succ (b n j : ℕ) (hj : j≤n+1) :
    (binomialWeight b n j:ℤ)*((n:ℤ)+1) =
      (binomialWeight b (n+1) j:ℤ)*((n:ℤ)+1-j) := by
  unfold binomialWeight
  push_cast
  linear_combination (b:ℤ)^j*cast_choose_length_step n j hj

/-- Exact transfer from an ordinary edge at shell s to the balanced node
at shell s−1, with all positive denominators cleared. -/
theorem qutrit_edge_to_minus_one (e m N ρ : ℕ) :
    let s := e+2*m+1
    let B := typeWeight s e*(7:ℤ)^e*(binomialWeight 8 N ρ:ℤ)
    let D := typeWeight (s-1) e*(7:ℤ)^e*(binomialWeight 8 (N+1) (ρ+1):ℤ)
    ((s:ℤ)*((ρ:ℤ)+1))*D = 8*((m:ℤ)+1)*((N:ℤ)+1)*B := by
  dsimp only
  let s := e+2*m+1
  have hs : (s-1)+1=s := by rfl
  have hd : s-1-e=2*m := by dsimp [s]; omega
  have hb : s-e=2*m+1 := by dsimp [s]; omega
  have hcast : ((s-1:ℕ):ℤ)+1=(s:ℤ) := by exact_mod_cast hs
  have hcast2 : (s:ℤ)-(e:ℤ)=2*(m:ℤ)+1 := by dsimp [s]; push_cast; ring
  have hC := cast_choose_length_step (s-1) e (by rw [hs]; dsimp [s]; omega)
  rw [hcast,hs,hcast2] at hC
  have hD : (s:ℤ)*typeWeight (s-1) e = ((m:ℤ)+1)*typeWeight s e := by
    unfold typeWeight
    rw [hd,hb,show 2*m/2=m by omega,show (2*m+1)/2=m by omega]
    linear_combination ((2*m).choose m:ℤ)*hC-(s.choose e:ℤ)*central_odd_cast m
  change _ * (typeWeight (s-1) e*(7:ℤ)^e*_) = _
  linear_combination ((ρ:ℤ)+1)*(7:ℤ)^e*(binomialWeight 8 (N+1) (ρ+1):ℤ)*hD +
     ((m:ℤ)+1)*(7:ℤ)^e*typeWeight s e*binomialWeight_diag_succ 8 N ρ

/-- Exact transfer from an ordinary edge at shell s to the balanced node
at shell s+1. Here N is written as N₀+1 to avoid truncated subtraction. -/
theorem qutrit_edge_to_plus_one (e m N₀ ρ : ℕ) (hρ : ρ≤N₀+1) :
    let s := e+2*m+1
    let B := typeWeight s e*(7:ℤ)^e*(binomialWeight 8 (N₀+1) ρ:ℤ)
    let D := typeWeight (s+1) e*(7:ℤ)^e*(binomialWeight 8 N₀ ρ:ℤ)
    (((N₀:ℤ)+1)*(2*(m:ℤ)+2))*D =
      2*((s:ℤ)+1)*((N₀:ℤ)+1-ρ)*B := by
  dsimp only
  let s := e+2*m+1
  have hd : s+1-e=2*m+2 := by dsimp [s]; omega
  have hd' : (s:ℤ)+1-e=2*(m:ℤ)+2 := by dsimp [s]; push_cast; ring
  have hb : s-e=2*m+1 := by dsimp [s]; omega
  have hC := cast_choose_length_step s e (by dsimp [s]; omega)
  rw [hd'] at hC
  have hD : (2*(m:ℤ)+2)*typeWeight (s+1) e = 2*((s:ℤ)+1)*typeWeight s e := by
    unfold typeWeight
    rw [hd,hb,show (2*m+2)/2=m+1 by omega,show (2*m+1)/2=m by omega,central_even_next]
    linear_combination -2*((2*m+1).choose m:ℤ)*hC
  change _ * (typeWeight (s+1) e*(7:ℤ)^e*_) = _
  linear_combination ((N₀:ℤ)+1)*(7:ℤ)^e*(binomialWeight 8 N₀ ρ:ℤ)*hD +
     2*((s:ℤ)+1)*(7:ℤ)^e*typeWeight s e*binomialWeight_length_succ 8 N₀ ρ hρ

private theorem lowerTwoType (c m : ℕ) :
    let s := c+2*m+2
    (s:ℤ)*((s:ℤ)-1)*typeWeight (s-2) c =
      ((m:ℤ)+1)^2*typeWeight s c := by
  dsimp only
  let s := c+2*m+2
  have hs1 : s-2+1=s-1 := by dsimp [s]; omega
  have hs2 : s-1+1=s := by rfl
  have hca1 : ((s-2:ℕ):ℤ)+1=(s:ℤ)-1 := by dsimp [s]; push_cast [Nat.cast_sub (by omega : 2≤c+2*m+2)]; ring
  have hca2 : ((s-1:ℕ):ℤ)+1=(s:ℤ) := by exact_mod_cast hs2
  have hr1 : (s:ℤ)-1-c=2*(m:ℤ)+1 := by dsimp [s]; push_cast; ring
  have hr2 : (s:ℤ)-c=2*(m:ℤ)+2 := by dsimp [s]; push_cast; ring
  have hb : s-2-c=2*m := by dsimp [s]; omega
  have ha : s-c=2*m+2 := by dsimp [s]; omega
  have h1 := cast_choose_length_step (s-2) c (by rw [hs1]; dsimp [s]; omega)
  have h2 := cast_choose_length_step (s-1) c (by rw [hs2]; dsimp [s]; omega)
  rw [hs1,hca1,hr1] at h1
  rw [hs2,hca2,hr2] at h2
  have hcentral : ((m:ℤ)+1)*((2*m+2).choose (m+1):ℤ)=
      2*(2*(m:ℤ)+1)*((2*m).choose m:ℤ) := by
    rw [central_even_next]
    linear_combination 2*central_odd_cast m
  change _ * _ * typeWeight (s-2) c = _ * typeWeight s c
  unfold typeWeight
  rw [ha,hb,show (2*m+2)/2=m+1 by omega,show 2*m/2=m by omega]
  linear_combination (s:ℤ)*((2*m).choose m:ℤ)*h1 +
     (2*(m:ℤ)+1)*((2*m).choose m:ℤ)*h2 -
     ((m:ℤ)+1)*(s.choose c:ℤ)*hcentral

private theorem lowerTwoWeight (N ρ : ℕ) (hρ : ρ≤N+1) :
    (binomialWeight 8 (N+2) (ρ+1):ℤ)*((ρ:ℤ)+1)*((N:ℤ)-ρ+1) =
      8*((N:ℤ)+1)*((N:ℤ)+2)*(binomialWeight 8 N ρ:ℤ) := by
  have h1 := binomialWeight_diag_succ 8 N ρ
  have h2 := binomialWeight_length_succ 8 (N+1) (ρ+1) (by omega)
  push_cast at h2
  linear_combination -((ρ:ℤ)+1)*h2 + ((N:ℤ)+2)*h1

/-- Exact ordinary node transfer to s−2. This is (S275) without
division, with s−c=2m+2. -/
theorem qutrit_node_to_minus_two (c m N ρ : ℕ) (hρ : ρ≤N+1) :
    let s := c+2*m+2
    let D := typeWeight s c*(7:ℤ)^c*(binomialWeight 8 N ρ:ℤ)
    let D' := typeWeight (s-2) c*(7:ℤ)^c*(binomialWeight 8 (N+2) (ρ+1):ℤ)
    ((s:ℤ)*((s:ℤ)-1)*((ρ:ℤ)+1)*((N:ℤ)-ρ+1))*D' =
      8*((m:ℤ)+1)^2*((N:ℤ)+1)*((N:ℤ)+2)*D := by
  dsimp only
  let s := c+2*m+2
  have h1 := lowerTwoType c m
  dsimp only at h1
  have h2 := lowerTwoWeight N ρ hρ
  change _ * (typeWeight (s-2) c*(7:ℤ)^c*_) = _
  linear_combination ((ρ:ℤ)+1)*((N:ℤ)-ρ+1)*(7:ℤ)^c*(binomialWeight 8 (N+2) (ρ+1):ℤ)*h1 +
    ((m:ℤ)+1)^2*(7:ℤ)^c*typeWeight s c*h2

private theorem cast_choose_index_step (n j : ℕ) (hj : j≤n) :
    ((n.choose (j+1):ℤ))*((j:ℤ)+1)=(n.choose j:ℤ)*((n:ℤ)-j) := by
  have h := Nat.choose_succ_right_eq n j
  exact_mod_cast (show n.choose (j+1)*(j+1)=n.choose j*(n-j) from h)

/-- Additional right endpoint in I_(s−1), when s−r is an even positive
number. The radial degree is zero at both terms. -/
theorem qutrit_extra_minus_one (r m : ℕ) :
    let s := r+2*m+2
    ((s:ℤ)*((r:ℤ)+1)) * (typeWeight (s-1) (r+1)*(7:ℤ)^(r+1)) =
      7*((m:ℤ)+1)^2*(typeWeight s r*(7:ℤ)^r) := by
  dsimp only
  let s := r+2*m+2
  have hs : s-1+1=s := by rfl
  have hca : ((s-1:ℕ):ℤ)+1=(s:ℤ) := by exact_mod_cast hs
  have h1 := cast_choose_length_step (s-1) (r+1) (by rw [hs]; dsimp [s]; omega)
  have h2 := cast_choose_index_step s r (by dsimp [s]; omega)
  rw [hs,hca] at h1
  have hD : s-1-(r+1)=2*m := by dsimp [s]; omega
  have hB : s-r=2*m+2 := by dsimp [s]; omega
  have hr1 : (s:ℤ)-((r+1:ℕ):ℤ)=2*(m:ℤ)+1 := by dsimp [s]; push_cast; ring
  have hr2 : (s:ℤ)-r=2*(m:ℤ)+2 := by dsimp [s]; push_cast; ring
  rw [hr1] at h1
  rw [hr2] at h2
  have hcentral : ((m:ℤ)+1)*((2*m+2).choose (m+1):ℤ)=
      2*(2*(m:ℤ)+1)*((2*m).choose m:ℤ) := by
    rw [central_even_next]
    linear_combination 2*central_odd_cast m
  change _ * (typeWeight (s-1) (r+1)*(7:ℤ)^(r+1)) = _
  unfold typeWeight
  rw [hD,hB,show (2*m+2)/2=m+1 by omega,show 2*m/2=m by omega,pow_succ 7 r]
  linear_combination 7*(7:ℤ)^r*((r:ℤ)+1)*((2*m).choose m:ℤ)*h1 +
    7*(7:ℤ)^r*(2*(m:ℤ)+1)*((2*m).choose m:ℤ)*h2 -
    7*(7:ℤ)^r*((m:ℤ)+1)*(s.choose r:ℤ)*hcentral

/-- Additional right endpoint in I_(s+1), with N and ell written
as successors. The balanced type factor is 1 on both ends. -/
theorem qutrit_extra_plus_one (s N ell : ℕ) :
    8*((N:ℤ)+1)*((7:ℤ)^(s+1)*(binomialWeight 8 N ell:ℤ)) =
    7*((ell:ℤ)+1)*((7:ℤ)^s*(binomialWeight 8 (N+1) (ell+1):ℤ)) := by
  rw [pow_succ]
  linear_combination -7*(7:ℤ)^s*binomialWeight_diag_succ 8 N ell

#print axioms QuantumFormalizations.HammingBound.qutrit_extra_minus_one
#print axioms QuantumFormalizations.HammingBound.qutrit_extra_plus_one
#print axioms QuantumFormalizations.HammingBound.qutrit_node_to_minus_two
#print axioms QuantumFormalizations.HammingBound.qutrit_edge_to_minus_one
#print axioms QuantumFormalizations.HammingBound.qutrit_edge_to_plus_one
end QuantumFormalizations.HammingBound

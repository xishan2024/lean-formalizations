module

public import QuantumFormalizations.HammingBound.QutritCoreEndpointSums

@[expose] public section

namespace QuantumFormalizations.HammingBound

/-- The two ordinary-edge ratios, with the paper's positive denominators
cleared. Here e=i+1, m_e=2m+1 and s=e+m_e. -/
theorem qutrit_core_edge_two_cross (i m N ρ : ℕ) :
    let s := i+2*m+2
    let B := coreParityWeight s N (i+1) ρ
    let DL := coreParityWeight s N i (ρ+1)
    let DR := coreParityWeight s N (i+2) ρ
    (16*((i:ℤ)+1)*((N-ρ:ℕ):ℤ)*B = 7*(2*(m:ℤ)+2)*((ρ:ℤ)+1)*DL) ∧
    (7*(2*(m:ℤ)+2)*B = 2*((i:ℤ)+2)*DR) := by
  dsimp only
  let s := i+2*m+2
  have hL := Nat.choose_succ_right_eq s i
  have hR := Nat.choose_succ_right_eq s (i+1)
  rw [show s-i=2*m+2 by dsimp [s]; omega] at hL
  rw [show s-(i+1)=2*m+1 by dsimp [s]; omega] at hR
  have hLZ : (s.choose (i+1):ℤ)*((i:ℤ)+1)=(s.choose i:ℤ)*(2*(m:ℤ)+2) := by exact_mod_cast hL
  have hRZ : (s.choose (i+2):ℤ)*((i:ℤ)+2)=(s.choose (i+1):ℤ)*(2*(m:ℤ)+1) := by exact_mod_cast hR
  have h1 : ((i:ℤ)+1)*typeWeight s (i+1)=((m:ℤ)+1)*typeWeight s i := by
    unfold typeWeight
    rw [show s-(i+1)=2*m+1 by dsimp [s]; omega,show s-i=2*m+2 by dsimp [s]; omega,
      show (2*m+1)/2=m by omega,show (2*m+2)/2=m+1 by omega,central_even_next]
    linear_combination ((2*m+1).choose m:ℤ)*hLZ
  have h2 : ((i:ℤ)+2)*typeWeight s (i+2)=((m:ℤ)+1)*typeWeight s (i+1) := by
    unfold typeWeight
    rw [show s-(i+2)=2*m by dsimp [s]; omega,show s-(i+1)=2*m+1 by dsimp [s]; omega,
      show 2*m/2=m by omega,show (2*m+1)/2=m by omega]
    linear_combination ((2*m).choose m:ℤ)*hRZ-(s.choose (i+1):ℤ)*central_odd_cast m
  have hw : (binomialWeight 8 N (ρ+1):ℤ)*((ρ:ℤ)+1) =
      (binomialWeight 8 N ρ:ℤ)*8*((N-ρ:ℕ):ℤ) := by
    exact_mod_cast binomialWeight_succ_mul 8 N ρ
  change (16*((i:ℤ)+1)*((N-ρ:ℕ):ℤ)*coreParityWeight s N (i+1) ρ =
      7*(2*(m:ℤ)+2)*((ρ:ℤ)+1)*coreParityWeight s N i (ρ+1)) ∧
    (7*(2*(m:ℤ)+2)*coreParityWeight s N (i+1) ρ =
      2*((i:ℤ)+2)*coreParityWeight s N (i+2) ρ)
  unfold coreParityWeight
  constructor
  · rw [pow_succ (7:ℤ) i]
    linear_combination 112*((N-ρ:ℕ):ℤ)*(7:ℤ)^i*(binomialWeight 8 N ρ:ℤ)*h1 -
      14*((m:ℤ)+1)*typeWeight s i*(7:ℤ)^i*hw
  · rw [show i+2=(i+1)+1 by omega, pow_succ (7:ℤ) (i+1)]
    linear_combination -14*(7:ℤ)^(i+1)*(binomialWeight 8 N ρ:ℤ)*h2

/-- Recombine the two cleared ratios without a square root or an
unjustified division by an individual node weight. -/
theorem qutrit_core_edge_charge_cleared (B DL DR e m N ρ : ℝ)
    (hl : 16*e*(N-ρ)*B = 7*(m+1)*(ρ+1)*DL)
    (hr : 7*(m+1)*B = 2*(e+1)*DR) :
    (32*e*(e+1)*(N-ρ)+49*(m+1)^2*(ρ+1))*B =
      (14*(e+1)*(m+1)*(ρ+1))*(DL+DR) := by
  linear_combination 2*(e+1)*hl + 7*(m+1)*(ρ+1)*hr

#print axioms qutrit_core_edge_two_cross
#print axioms qutrit_core_edge_charge_cleared

/-- The exact rational charge of an ordinary edge on the two neighboring
weights, in the physical radial range. -/
theorem qutrit_core_edge_charge (i m N ρ : ℕ) (hρ : ρ≤N) :
    let s := i+2*m+2
    let e : ℝ := (i:ℝ)+1
    let a : ℝ := 2*(m:ℝ)+2
    (coreParityWeight s N (i+1) ρ:ℝ) =
      (14*(e+1)*a*((ρ:ℝ)+1) /
        (32*e*(e+1)*((N:ℝ)-ρ)+49*a^2*((ρ:ℝ)+1))) *
        ((coreParityWeight s N i (ρ+1):ℝ)+(coreParityWeight s N (i+2) ρ:ℝ)) := by
  dsimp only
  obtain ⟨hl,hr⟩ := qutrit_core_edge_two_cross i m N ρ
  let s := i+2*m+2
  have hρR : (ρ:ℝ)≤N := by exact_mod_cast hρ
  have hrad : 0≤(N:ℝ)-ρ := sub_nonneg.mpr hρR
  have hlR : 16*((i:ℝ)+1)*((N:ℝ)-ρ)*(coreParityWeight s N (i+1) ρ:ℝ) =
      7*(2*(m:ℝ)+2)*((ρ:ℝ)+1)*(coreParityWeight s N i (ρ+1):ℝ) := by
    have h := congrArg (fun x : ℤ => (x:ℝ)) hl
    push_cast [Nat.cast_sub hρ] at h
    exact h
  have hrR : 7*(2*(m:ℝ)+2)*(coreParityWeight s N (i+1) ρ:ℝ) =
      2*((i:ℝ)+2)*(coreParityWeight s N (i+2) ρ:ℝ) := by exact_mod_cast hr
  let e : ℝ := (i:ℝ)+1
  let a : ℝ := 2*(m:ℝ)+2
  have hp : 0 < 49*a^2*((ρ:ℝ)+1) := by positivity
  have hz : 0 ≤ 32*e*(e+1)*((N:ℝ)-ρ) := by positivity
  have hden : 32*e*(e+1)*((N:ℝ)-ρ)+49*a^2*((ρ:ℝ)+1) ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos hz hp)
  have hc := qutrit_core_edge_charge_cleared
    (coreParityWeight s N (i+1) ρ) (coreParityWeight s N i (ρ+1))
    (coreParityWeight s N (i+2) ρ) e (a-1) N ρ
    (by simpa [e,a] using hlR) (by convert hrR using 1 <;> dsimp [e,a] <;> ring)
  have hac : a-1+1=a := by ring
  rw [hac] at hc
  change (coreParityWeight s N (i+1) ρ:ℝ) = _
  rw [div_mul_eq_mul_div,eq_div_iff hden]
  simpa only [mul_comm (32*e*(e+1)*((N:ℝ)-ρ)+49*a^2*((ρ:ℝ)+1))] using hc

/-- The odd left endpoint has exactly one neighboring node. -/
theorem qutrit_core_edge_zero_charge (m N ρ : ℕ) :
    let s := 2*m+1
    (coreParityWeight s N 0 ρ:ℝ) =
      (2/(7*((s:ℝ)+1)))*(coreParityWeight s N 1 ρ:ℝ) := by
  dsimp only
  let s := 2*m+1
  have h : (7*((s:ℤ)+1))*coreParityWeight s N 0 ρ =
      2*coreParityWeight s N 1 ρ := by
    unfold coreParityWeight typeWeight
    simp only [Nat.choose_zero_right,Nat.choose_one_right,Nat.sub_zero,pow_zero,pow_one,
      Int.ofNat_one,one_mul, mul_one]
    rw [show s/2=m by dsimp [s]; omega,show s-1=2*m by dsimp [s] <;> omega,
      show 2*m/2=m by omega]
    have hc := central_odd_cast m
    dsimp [s]
    push_cast
    linear_combination 14*(binomialWeight 8 N ρ:ℤ)*hc
  have hR : (7*((s:ℝ)+1))*(coreParityWeight s N 0 ρ:ℝ) =
      2*(coreParityWeight s N 1 ρ:ℝ) := by exact_mod_cast h
  change (coreParityWeight s N 0 ρ:ℝ) = _
  have hden : (7:ℝ)*((s:ℝ)+1)≠0 := by positivity
  rw [div_mul_eq_mul_div,eq_div_iff hden]
  simpa only [mul_comm ((7:ℝ)*((s:ℝ)+1))] using hR

#print axioms qutrit_core_edge_charge
#print axioms qutrit_core_edge_zero_charge

/-- Uniform edge weight at the original shell and parity coordinates;
the one-sided case uses the sole neighboring node. -/
theorem qutrit_core_physical_edge_charge (n s t e : ℕ)
    (hn : 2*t+2≤n) (hr : 1≤2*t-s)
    (he : e ∈ coreCommonEdgeIndices s (2*t-s)) :
    let r := 2*t-s
    let N := n-s-1
    let ρ := (r-e-1)/2
    (coreParityWeight s N e ρ:ℝ) =
      if e=0 then (2/(7*((s:ℝ)+1)))*(coreParityWeight s N 1 ρ:ℝ)
      else
        let a := (s:ℝ)-e+1
        (14*((e:ℝ)+1)*a*((ρ:ℝ)+1) /
          (32*(e:ℝ)*((e:ℝ)+1)*((N:ℝ)-ρ)+49*a^2*((ρ:ℝ)+1))) *
          ((coreParityWeight s N (e-1) (ρ+1):ℝ)+(coreParityWeight s N (e+1) ρ:ℝ)) := by
  dsimp only
  let r := 2*t-s
  let N := n-s-1
  let ρ := (r-e-1)/2
  change e ∈ coreCommonEdgeIndices s r at he
  have he' : e≤s ∧ e≤r-1 ∧ (s-e)%2=1 := by
    simp only [coreCommonEdgeIndices,Finset.mem_filter,Finset.mem_range] at he
    omega
  obtain ⟨hes,her,hp⟩ := he'
  by_cases he0 : e=0
  · subst e
    simp only [if_pos rfl]
    let m := s/2
    have hm : 2*m+1=s := by dsimp [m]; omega
    have hh := qutrit_core_edge_zero_charge m N ρ
    dsimp only at hh
    rw [hm] at hh
    exact hh
  · rw [if_neg he0]
    let i := e-1
    let m := (s-e)/2
    have hie : i+1=e := by dsimp [i]; omega
    have hi2 : i+2=e+1 := by omega
    have his : i+2*m+2=s := by dsimp [m]; omega
    have hρ : ρ≤N := by dsimp [ρ,r,N]; omega
    have h := qutrit_core_edge_charge i m N ρ hρ
    dsimp only at h
    rw [his,hi2,hie] at h
    have hieR : (i:ℝ)+1=(e:ℝ) := by exact_mod_cast hie
    have ha : 2*(m:ℝ)+2=(s:ℝ)-e+1 := by
      have hss : (i:ℝ)+2*(m:ℝ)+2=(s:ℝ) := by exact_mod_cast his
      linarith only [hieR,hss]
    rw [hieR,ha] at h
    exact h

#print axioms qutrit_core_physical_edge_charge
end QuantumFormalizations.HammingBound

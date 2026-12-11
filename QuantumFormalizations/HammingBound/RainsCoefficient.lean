module

public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace QuantumFormalizations.HammingBound
open PowerSeries
open scoped PowerSeries

noncomputable def rainsGeom : ℝ⟦X⟧ := PowerSeries.mk 1

private theorem rainsGeom_unit : ((1 : ℝ⟦X⟧)-X) * rainsGeom = 1 := by
  simpa [rainsGeom,mul_comm] using
    (PowerSeries.mk_one_mul_one_sub_eq_one (S := ℝ))

private theorem rainsGeom_derivative :
    PowerSeries.derivative (R := ℝ) rainsGeom = rainsGeom^2 := by
  have h := (PowerSeries.derivative (R := ℝ)).leibniz_of_mul_eq_one
    (mul_comm ((1 : ℝ⟦X⟧)-X) rainsGeom ▸ rainsGeom_unit)
  simpa [Derivation.map_one_eq_zero, map_sub, PowerSeries.derivative_X] using h

private theorem rainsEuler_coeff (P : ℝ⟦X⟧) (r : ℕ) :
    PowerSeries.coeff (R := ℝ) r
      (PowerSeries.C (R := ℝ) (r:ℝ) * P - X * PowerSeries.derivative (R := ℝ) P) = 0 := by
  cases r with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  | succ n =>
    rw [map_sub, PowerSeries.coeff_C_mul]
    have h := PowerSeries.coeff_X_pow_mul (PowerSeries.derivative (R := ℝ) P) 1 n
    rw [pow_one, PowerSeries.coeff_derivative] at h
    rw [h]
    push_cast
    ring

/-- The off-diagonal coefficient in the Rains extraction formula
vanishes by an Euler derivative identity, without Laurent series. -/
theorem rains_extractor_off_diagonal (m : ℕ) :
    PowerSeries.coeff (R := ℝ) (m+1)
      ((1-3*X) * ((1+X : ℝ⟦X⟧)^(2*m+1)) * rainsGeom^(m+2)) = 0 := by
  let Y : ℝ⟦X⟧ := 1+X
  let G := rainsGeom
  let T := Y^(2*m+2) * G^(m+1)
  let U := Y^(2*m+1) * G^(m+1)
  let k := PowerSeries.C (R := ℝ) ((m:ℝ)+1)
  have hY : PowerSeries.derivative (R := ℝ) Y = 1 := by
    dsimp [Y]; simp
  have hG : PowerSeries.derivative (R := ℝ) G = G^2 := rainsGeom_derivative
  have hconst : PowerSeries.C (R := ℝ) ((m:ℝ)+1) = (m+1 : ℕ) • (1 : ℝ⟦X⟧) := by
    simp [nsmul_eq_mul, map_add]
  have hT : T = Y * U := by
    dsimp [T,U]
    rw [show 2*m+2=(2*m+1)+1 by omega, pow_succ]
    ring
  have hDT : PowerSeries.derivative (R := ℝ) T = k * U * (2+Y*G) := by
    dsimp [T,k,U]
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow, hY,hG]
    simp only [smul_eq_mul, nsmul_eq_mul]
    rw [show 2*m+2-1=2*m+1 by omega, show m+1-1=m by omega]
    have hsc : (↑(m+1):ℝ⟦X⟧) = PowerSeries.C (R := ℝ) ((m:ℝ)+1) := by
      simpa [nsmul_eq_mul] using hconst.symm
    have hsc2 : (↑(2*m+2):ℝ⟦X⟧) = 2*PowerSeries.C (R := ℝ) ((m:ℝ)+1) := by
      rw [show 2*m+2=2*(m+1) by omega, Nat.cast_mul, hsc]
      norm_num
    rw [hsc,hsc2]
    rw [show 2*m+2=(2*m+1)+1 by omega, pow_succ Y (2*m+1), pow_succ G m]
    ring
  have hh : (1-X : ℝ⟦X⟧)^2*G = 1-X := by
    rw [pow_two,mul_assoc]
    have : (1-X : ℝ⟦X⟧)*G=1 := rainsGeom_unit
    rw [this,mul_one]
  have hB : Y-X*(2+Y*G) = (1-3*X)*G := by
    dsimp [Y]
    calc
      _ = (1-X) - X*(1+X)*G := by ring
      _ = _ := by rw [← hh]; ring
  have he : k*T-X*PowerSeries.derivative (R := ℝ) T =
      k*((1-3*X)*Y^(2*m+1)*G^(m+2)) := by
    rw [hDT, hT]
    calc
      _ = k*U*(Y-X*(2+Y*G)) := by ring
      _ = _ := by rw [hB]; dsimp [U]; rw [pow_succ G (m+1)]; ring
  have hh0 := rainsEuler_coeff T (m+1)
  have hk : PowerSeries.C (R := ℝ) (↑(m+1):ℝ) = k := by simp [k]
  rw [hk,he] at hh0
  dsimp [k] at hh0
  rw [PowerSeries.coeff_C_mul] at hh0
  have hm : (m:ℝ)+1 ≠ 0 := by exact ne_of_gt (by positivity)
  exact (mul_eq_zero.mp hh0).resolve_left hm

#print axioms rains_extractor_off_diagonal
noncomputable def rainsEvenGeom : ℝ⟦X⟧ :=
  PowerSeries.mk (fun n => if n % 2 = 0 then 1 else 0)

theorem rainsEvenGeom_unit : ((1 : ℝ⟦X⟧)-X^2) * rainsEvenGeom = 1 := by
  ext n
  rw [sub_mul,one_mul,map_sub, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_one]
  simp only [rainsEvenGeom, PowerSeries.coeff_mk]
  by_cases h : 2 ≤ n
  · have hm : (n-2)%2=n%2 := by omega
    have hz : n≠0 := by omega
    simp [h,hm,hz]
  · have hn : n=0 ∨ n=1 := by omega
    rcases hn with h0|h1 <;> subst n <;> norm_num

private theorem rainsCoeff_mul_nonneg (P Q : ℝ⟦X⟧)
    (hP : ∀ i, 0≤PowerSeries.coeff (R := ℝ) i P) (hQ : ∀ i, 0≤PowerSeries.coeff (R := ℝ) i Q)
    (i : ℕ) : 0≤PowerSeries.coeff (R := ℝ) i (P*Q) := by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hP j.1) (hQ j.2))

private theorem rainsCoeff_power_nonneg (P : ℝ⟦X⟧)
    (hP : ∀ i, 0≤PowerSeries.coeff (R := ℝ) i P) (a i : ℕ) :
    0≤PowerSeries.coeff (R := ℝ) i (P^a) := by
  induction a generalizing i with
  | zero => simp only [pow_zero,PowerSeries.coeff_one]; split <;> norm_num
  | succ a ih =>
    rw [pow_succ]
    exact rainsCoeff_mul_nonneg _ _ ih hP i

private theorem rainsEvenGeom_pow_coeff_nonneg (a i : ℕ) :
    0≤PowerSeries.coeff (R := ℝ) i (rainsEvenGeom^a) := by
  refine rainsCoeff_power_nonneg _ (fun k => ?_) _ _
  simp only [rainsEvenGeom, PowerSeries.coeff_mk]
  split <;> norm_num

theorem rainsEvenGeom_pow_coeff_odd (a i : ℕ) (hi : i%2=1) :
    PowerSeries.coeff (R := ℝ) i (rainsEvenGeom^a) = 0 := by
  induction a generalizing i with
  | zero =>
    have hiz : i≠0 := by omega
    simp [hiz]
  | succ a ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro j hj
    have hh := Finset.mem_antidiagonal.mp hj
    by_cases h : j.1 % 2 = 1
    · rw [ih j.1 h,zero_mul]
    · have hz : j.2%2≠0 := by omega
      simp [rainsEvenGeom, PowerSeries.coeff_mk, hz]

private theorem rainsCoeff_mul_pos_of (P Q : ℝ⟦X⟧) (i : ℕ)
    (hP : ∀ j, 0≤PowerSeries.coeff (R := ℝ) j P) (hQ : ∀ j, 0≤PowerSeries.coeff (R := ℝ) j Q)
    (h0 : 0<PowerSeries.coeff (R := ℝ) 0 P) (hi : 0<PowerSeries.coeff (R := ℝ) i Q) :
    0<PowerSeries.coeff (R := ℝ) i (P*Q) := by
  rw [PowerSeries.coeff_mul]
  refine lt_of_lt_of_le (mul_pos h0 hi) ?_
  exact Finset.single_le_sum
    (f := fun j : ℕ×ℕ => PowerSeries.coeff (R := ℝ) j.1 P * PowerSeries.coeff (R := ℝ) j.2 Q)
    (fun j _ => mul_nonneg (hP j.1) (hQ j.2))
    (show (0,i) ∈ Finset.antidiagonal i by simp)

private theorem rainsGeom_cube_coeff_pos (i : ℕ) : 0<PowerSeries.coeff (R := ℝ) i (rainsGeom^3) := by
  have he : rainsGeom^3 = PowerSeries.mk (fun n => ((2+n).choose 2:ℝ)) :=
    PowerSeries.mk_one_pow_eq_mk_choose_add (S:=ℝ) (d:=2)
  rw [he, PowerSeries.coeff_mk]
  exact_mod_cast (Nat.choose_pos (by omega : 2 ≤ 2+i))

theorem rainsEvenGeom_times_geomCube_coeff_pos (a i : ℕ) :
    0<PowerSeries.coeff (R := ℝ) i (rainsEvenGeom^a * rainsGeom^3) := by
  have hE0 : 0<PowerSeries.coeff (R := ℝ) 0 (rainsEvenGeom^a) := by
    have h1 : PowerSeries.constantCoeff (R := ℝ) rainsEvenGeom = 1 := by
      rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [rainsEvenGeom, PowerSeries.coeff_mk]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply,map_pow,h1,one_pow]
    norm_num
  exact rainsCoeff_mul_pos_of _ _ i
    (rainsEvenGeom_pow_coeff_nonneg a) (fun j => (rainsGeom_cube_coeff_pos j).le)
    hE0 (rainsGeom_cube_coeff_pos i)

private theorem rainsGeom_from_even :
    (1+X : ℝ⟦X⟧)*rainsEvenGeom = rainsGeom := by
  calc
    _ = (1+X : ℝ⟦X⟧)*rainsEvenGeom*((1-X)*rainsGeom) := by
      rw [rainsGeom_unit,mul_one]
    _ = ((1-X : ℝ⟦X⟧)*(1+X)*rainsEvenGeom)*rainsGeom := by ring
    _ = _ := by
      rw [show (1-X : ℝ⟦X⟧)*(1+X)=1-X^2 by ring,rainsEvenGeom_unit,one_mul]

noncomputable def rainsBasis (n j : ℕ) : ℝ⟦X⟧ :=
  X^j * ((1-3*X) * (1+X)^(n-1-2*j) * (1-X)^j)

set_option maxHeartbeats 350000 in
theorem rainsBasis_extract (i j m g : ℕ) (hg : m+g=i+1) :
    PowerSeries.coeff (R := ℝ) i (rainsBasis (m+2*i) j * (rainsEvenGeom^m * rainsGeom^g)) =
      if i=j then 1 else 0 := by
  rw [rainsBasis, mul_assoc, PowerSeries.coeff_X_pow_mul']
  rcases lt_trichotomy j i with hj | he | hj
  · have hji : j ≤ i := hj.le
    rw [if_pos hji, if_neg hj.ne.symm]
    let r := i-j
    have hr : 0<r := by omega
    have hm : m+2*i-1-2*j = m+(2*r-1) := by omega
    have hgg : m+g = j+(r+1) := by omega
    have hcancel : ((1-X : ℝ⟦X⟧)^j)*rainsGeom^j = 1 := by
      rw [←mul_pow,rainsGeom_unit,one_pow]
    have hfactor :
        ((1-3*X)*(1+X)^(m+2*i-1-2*j)*(1-X)^j) *
              (rainsEvenGeom^m*rainsGeom^g) =
        (1-3*X)*(1+X)^(2*r-1)*rainsGeom^(r+1) := by
      rw [hm,pow_add]
      calc
        _ = ((1-3*X)*(1+X)^(2*r-1)) *
            (((1+X : ℝ⟦X⟧)^m * rainsEvenGeom^m) *
              rainsGeom^g * (1-X)^j) := by ring
        _ = ((1-3*X)*(1+X)^(2*r-1)) *
            (rainsGeom^(j+(r+1)) * (1-X)^j) := by
          rw [←mul_pow,rainsGeom_from_even,←pow_add,hgg]
        _ = ((1-3*X)*(1+X)^(2*r-1)) *
            (((1-X)^j*rainsGeom^j) * rainsGeom^(r+1)) := by
          rw [pow_add]; ring
        _ = _ := by rw [hcancel,one_mul]
    rw [hfactor]
    obtain ⟨s,hs⟩ : ∃ s, r=s+1 := ⟨r-1,by omega⟩
    change PowerSeries.coeff (R := ℝ) r _ = 0
    rw [hs,show 2*(s+1)-1=2*s+1 by omega,show s+1+1=s+2 by omega]
    exact rains_extractor_off_diagonal s
  · subst j
    rw [if_pos le_rfl,if_pos rfl,Nat.sub_self,PowerSeries.coeff_zero_eq_constantCoeff_apply]
    have hE : PowerSeries.constantCoeff (R := ℝ) rainsEvenGeom = 1 := by
      rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [rainsEvenGeom,PowerSeries.coeff_mk]
    have hG : PowerSeries.constantCoeff (R := ℝ) rainsGeom = 1 := by
      rw [←PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [rainsGeom,PowerSeries.coeff_mk]
    simp [hE,hG]
  · rw [if_neg (not_le.mpr hj),if_neg hj.ne]

open scoped BigOperators

noncomputable def rainsExpansion (n k : ℕ) (e : ℕ → ℝ) : ℝ⟦X⟧ :=
  ∑ j ∈ Finset.range (k+1), PowerSeries.C (R := ℝ) (e j) * rainsBasis n j

theorem rainsExpansion_extract (k i m g : ℕ) (e : ℕ → ℝ) (hi : i ≤ k)
    (hg : m+g=i+1) :
    PowerSeries.coeff (R := ℝ) i
      (rainsExpansion (m+2*i) k e * (rainsEvenGeom^m * rainsGeom^g)) = e i := by
  unfold rainsExpansion
  rw [Finset.sum_mul,map_sum]
  simp_rw [mul_assoc, PowerSeries.coeff_C_mul, rainsBasis_extract i _ m g hg]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b hb hbi
    simp [Ne.symm hbi]
  · intro hx
    exact False.elim (hx (Finset.mem_range.mpr (by omega)))

private theorem rainsCoeff_mul_nonneg_through (P Q : ℝ⟦X⟧) (i : ℕ)
    (hP : ∀ j ≤ i, 0≤PowerSeries.coeff (R := ℝ) j P)
    (hQ : ∀ j ≤ i, 0≤PowerSeries.coeff (R := ℝ) j Q) :
    0≤PowerSeries.coeff (R := ℝ) i (P*Q) := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_nonneg
  intro j hj
  have hsum := Finset.mem_antidiagonal.mp hj
  exact mul_nonneg (hP _ (by omega)) (hQ _ (by omega))

private theorem rainsCoeff_mul_pos_through (P Q : ℝ⟦X⟧) (i : ℕ)
    (hP : ∀ j ≤ i, 0≤PowerSeries.coeff (R := ℝ) j P)
    (hQ : ∀ j ≤ i, 0≤PowerSeries.coeff (R := ℝ) j Q)
    (h0 : 0<PowerSeries.coeff (R := ℝ) 0 P) (hi : 0<PowerSeries.coeff (R := ℝ) i Q) :
    0<PowerSeries.coeff (R := ℝ) i (P*Q) := by
  rw [PowerSeries.coeff_mul]
  refine lt_of_lt_of_le (mul_pos h0 hi) ?_
  exact Finset.single_le_sum
    (f := fun j : ℕ×ℕ => PowerSeries.coeff (R := ℝ) j.1 P * PowerSeries.coeff (R := ℝ) j.2 Q)
    (fun j hj => by
      have hsum := Finset.mem_antidiagonal.mp hj
      exact mul_nonneg (hP _ (by omega)) (hQ _ (by omega)))
    (show (0,i) ∈ Finset.antidiagonal i by simp)

theorem rainsExpansion_boundary_A (t k : ℕ) (e : ℕ → ℝ) (ht : 1 ≤ t) (hk : 2*t ≤ k)
    (h0 : 0 < PowerSeries.coeff (R := ℝ) 0 (rainsExpansion (6*t-2) k e))
    (hA : ∀ j ≤ 2*t, 0 ≤ PowerSeries.coeff (R := ℝ) j (rainsExpansion (6*t-2) k e)) :
    0 ≤ e (2*t-1) ∧ 0 < e (2*t) := by
  have he1 := rainsExpansion_extract k (2*t-1) (2*t) 0 e (by omega) (by omega)
  have he2 := rainsExpansion_extract k (2*t) (2*t-2) 3 e hk (by omega)
  rw [show 2*t+2*(2*t-1)=6*t-2 by omega, pow_zero,mul_one] at he1
  rw [show 2*t-2+2*(2*t)=6*t-2 by omega] at he2
  constructor
  · rw [←he1]
    exact rainsCoeff_mul_nonneg_through _ _ _
      (fun j hj => hA j (by omega))
      (fun j _ => rainsEvenGeom_pow_coeff_nonneg (2*t) j)
  · rw [←he2]
    exact rainsCoeff_mul_pos_through _ _ _ hA
      (fun j _ => (rainsEvenGeom_times_geomCube_coeff_pos (2*t-2) j).le)
      h0 (rainsEvenGeom_times_geomCube_coeff_pos (2*t-2) (2*t))

noncomputable def rainsShadowSum (k i : ℕ) (s : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k-i+1), (Nat.choose (k-j) i : ℝ) * s j

theorem rainsShadowBoundary_contradiction (t k : ℕ) (e s : ℕ → ℝ)
    (ht : 1 ≤ t) (hk : 2*t ≤ k) (hS : ∀ j, 0 ≤ s j)
    (heodd : 0 ≤ e (2*t-1)) (heeven : 0 < e (2*t))
    (a b : ℝ) (ha : 0<a) (hb : 0<b)
    (hodd : a*e (2*t-1) = -rainsShadowSum k (2*t-1) s)
    (heven : b*e (2*t) = rainsShadowSum k (2*t) s) : False := by
  have hw : 0≤rainsShadowSum k (2*t-1) s := by
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (by positivity) (hS j)
  have hA := mul_nonneg ha.le heodd
  rw [hodd] at hA
  have hz : rainsShadowSum k (2*t-1) s = 0 := by
    exact le_antisymm (neg_nonneg.mp hA) hw
  have hs (j : ℕ) (hj : j ∈ Finset.range (k-(2*t-1)+1)) : s j = 0 := by
    have hmem := Finset.mem_range.mp hj
    have hcast : 0 < (Nat.choose (k-j) (2*t-1) : ℝ) := by
      exact_mod_cast (Nat.choose_pos (by omega : 2*t-1 ≤ k-j))
    have hle : (Nat.choose (k-j) (2*t-1):ℝ)*s j ≤ rainsShadowSum k (2*t-1) s := by
      apply Finset.single_le_sum _ hj
      intro l _
      exact mul_nonneg (by positivity) (hS l)
    rw [hz] at hle
    refine le_antisymm (le_of_not_gt ?_) (hS j)
    intro hp
    exact (not_lt_of_ge hle) (mul_pos hcast hp)
  have hwe : rainsShadowSum k (2*t) s = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    rw [hs j (Finset.mem_range.mpr (by
      have hj' := Finset.mem_range.mp hj
      omega)),mul_zero]
  have hfinal := mul_pos hb heeven
  rw [heven,hwe] at hfinal
  exact (lt_irrefl _ hfinal)

#print axioms rainsShadowBoundary_contradiction
#print axioms rainsExpansion_boundary_A
#print axioms rainsExpansion_extract
#print axioms rainsBasis_extract
#print axioms rainsEvenGeom_pow_coeff_odd
#print axioms rainsEvenGeom_times_geomCube_coeff_pos
#print axioms rainsEvenGeom_unit
end QuantumFormalizations.HammingBound

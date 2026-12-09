import QuantumFormalizations.CRSS.DistanceThree

open scoped BigOperators
namespace QuantumFormalizations.CRSS

set_option maxRecDepth 4096
set_option maxHeartbeats 0

private def altMass : Nat → Int
  | 0 => 3
  | 6 => 17
  | 7 => 9
  | 8 => 96
  | 9 => 3
  | _ => 0

private def altT (i : Nat) (s : Bool) : Int :=
  intSum 11 fun j => altMass j * (if s then paritySign j else 1) * kraw 10 i j

private theorem alt_check :
    (List.range 11).all (fun i => decide (
      0 ≤ altMass i ∧ 0 ≤ altT i true ∧ 128*altMass i ≤ 3*altT i false ∧
      (i < 3 → 128*altMass i = 3*altT i false))) = true := by decide +kernel

private noncomputable def altA : Coefficients 10 := fun i => (altMass i : ℝ)/3

private theorem castAlt (i : Fin 11) (s : Bool) :
    (altT i s : ℝ) = 3*(if s then shadow 10 altA i else transform 10 altA i) := by
  have sum_fin (f : Nat → Int) : intSum 11 f = ∑ j : Fin 11, f j := by
    rw [Fin.sum_univ_eq_sum_range]
    have h (n : Nat) : intSum n f = ∑ j ∈ Finset.range n, f j := by
      induction n with
      | zero => simp [intSum]
      | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp [intSum,List.range_succ,List.sum_append]
    exact h 11
  unfold altT
  rw [sum_fin]
  push_cast
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, transform, altA, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  · simp only [↓reduceIte, shadow, transform, alternate, altA, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

theorem q3_at_ten : q3 10 = 128/3 := by norm_num [q3,d3num,d3den,d3dual]

private theorem alt_feasible : FeasibleQ 10 3 (q3 10) altA := by
  rw [q3_at_ten]
  have ck (i : Fin 11) := of_decide_eq_true
    (List.all_eq_true.mp alt_check i (List.mem_range.mpr i.isLt))
  refine ⟨by norm_num, by norm_num [altA,altMass], ?_, ?_, ?_, ?_⟩
  · intro i
    exact div_nonneg (by exact_mod_cast (ck i).1) (by norm_num)
  · intro i
    have h : (128:ℝ)*(altMass i:ℝ) ≤ 3*(altT i false:ℝ) :=
      by exact_mod_cast (ck i).2.2.1
    rw [castAlt i false] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    change (128/3:ℝ) * ((altMass i:ℝ)/3) ≤ transform 10 altA i
    linarith
  · intro i hi
    have h : (128:ℝ)*(altMass i:ℝ) = 3*(altT i false:ℝ) :=
      by exact_mod_cast ((ck i).2.2.2 hi)
    rw [castAlt i false] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    change transform 10 altA i = (128/3:ℝ) * ((altMass i:ℝ)/3)
    linarith
  · intro i
    have h : (0:ℝ) ≤ (altT i true : ℝ) := by exact_mod_cast (ck i).2.1
    rw [castAlt i true] at h
    simp only [↓reduceIte] at h
    linarith

/-- At n=10 the distance-three optimum is not unique. This contradicts the
uniqueness sentence in the first draft, not the value or strong purity. -/
theorem distance_three_nonunique :
    ∃ a b : Coefficients 10, a ≠ b ∧
      FeasibleQ 10 3 (128/3) a ∧ FeasibleQ 10 3 (128/3) b ∧
      (∀ q c, FeasibleQ 10 3 q c → 128/3 ≤ q) ∧ Pure 10 3 a ∧ Pure 10 3 b := by
  have hA : FeasibleQ 10 3 (q3 10) (a3 10) :=
    distance_three_small_feasible (by decide : 5 ≤ 10) (by decide)
  have hB : FeasibleQ 10 3 (q3 10) altA := alt_feasible
  refine ⟨a3 10, altA, ?_, q3_at_ten ▸ hA, q3_at_ten ▸ hB, ?_,
    distance_three_pure_at_q3 (by decide) hA, distance_three_pure_at_q3 (by decide) hB⟩
  · intro h
    have hh := congrFun h (⟨7, by decide⟩ : Fin 11)
    have hzero : d3A 10 7 = 0 := by decide +kernel
    norm_num [a3,altA,altMass,hzero] at hh
  · intro q c hc
    have hd := distance_three_q_lower (by decide : 5 ≤ 10) hc
    rwa [q3_at_ten] at hd

#print axioms distance_three_nonunique
end QuantumFormalizations.CRSS

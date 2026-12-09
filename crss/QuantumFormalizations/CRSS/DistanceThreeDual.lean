import QuantumFormalizations.CRSS.DistanceThreeData
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0

private theorem exterior_nonnegative {x a b : Int}
    (hab : a ≤ b) (hx : x ≤ a ∨ b ≤ x) : 0 ≤ (x-a)*(x-b) := by
  rcases hx with h|h
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (h.trans hab))
  · exact mul_nonneg (sub_nonneg.mpr (hab.trans h)) (sub_nonneg.mpr h)

private theorem d3F_nonnegative (n i : Nat) : 0 ≤ d3F n i := by
  let x : Int := 3*n-4*(i:Int)
  have hx : x = 3*(n:Int)-4*(i:Int) := rfl
  have hm := Nat.mod_lt n (by decide : 0 < 8)
  interval_cases he : n%8
  · by_cases hp : i%2 = 0
    · have hpos : 0 ≤ (x-(-4:Int))*(x-(0:Int)) := exterior_nonnegative (by decide) (by omega)
      have hF : d3F n i = (x-(-4:Int))*(x-(0:Int)) := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
    · have hpos : 0 ≤ (x-(-4:Int))*(x-(0:Int)) := exterior_nonnegative (by decide) (by omega)
      have hF : d3F n i = (x-(-4:Int))*(x-(0:Int)) := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
  · by_cases hp : i%2 = 0
    · have hpos : 0 ≤ (x-(-5:Int))*(x-(3:Int)) := exterior_nonnegative (by decide) (by omega)
      have hF : d3F n i = (x-(-5:Int))*(x-(3:Int)) := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
    · have hpos : 0 ≤ (x-(-1:Int))^2 := sq_nonneg (x-(-1:Int))
      have hF : d3F n i = (x-(-1:Int))^2 := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
  · by_cases hp : i%2 = 0
    · have hpos : 0 ≤ (x-(-2:Int))*(x-(6:Int)) := exterior_nonnegative (by decide) (by omega)
      have hF : d3F n i = (x-(-2:Int))*(x-(6:Int)) := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
    · have hpos : 0 ≤ (x-(-6:Int))*(x-(2:Int)) := exterior_nonnegative (by decide) (by omega)
      have hF : d3F n i = (x-(-6:Int))*(x-(2:Int)) := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
  · by_cases hp : i%2 = 0
    · have hpos : 0 ≤ (x-(-3:Int))*(x-(1:Int)) := exterior_nonnegative (by decide) (by omega)
      have hF : d3F n i = (x-(-3:Int))*(x-(1:Int)) := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
    · have hpos : 0 ≤ (x-(-3:Int))*(x-(1:Int)) := exterior_nonnegative (by decide) (by omega)
      have hF : d3F n i = (x-(-3:Int))*(x-(1:Int)) := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
  · by_cases hp : i%2 = 0
    · have hpos : 0 ≤ (x-(-4:Int))*(x-(4:Int)) := exterior_nonnegative (by decide) (by omega)
      have hF : d3F n i = (x-(-4:Int))*(x-(4:Int)) := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
    · have hpos : 0 ≤ (x-(0:Int))^2 := sq_nonneg (x-(0:Int))
      have hF : d3F n i = (x-(0:Int))^2 := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
  · by_cases hp : i%2 = 0
    · have hpos : 0 ≤ (x-(-5:Int))*(x-(-1:Int)) := exterior_nonnegative (by decide) (by omega)
      have hF : d3F n i = (x-(-5:Int))*(x-(-1:Int)) := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
    · have hpos : 0 ≤ (x-(-5:Int))*(x-(-1:Int)) := exterior_nonnegative (by decide) (by omega)
      have hF : d3F n i = (x-(-5:Int))*(x-(-1:Int)) := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
  · by_cases hp : i%2 = 0
    · have hpos : 0 ≤ (x-(-6:Int))*(x-(2:Int)) := exterior_nonnegative (by decide) (by omega)
      have hF : d3F n i = (x-(-6:Int))*(x-(2:Int)) := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
    · have hpos : 0 ≤ (x-(-2:Int))^2 := sq_nonneg (x-(-2:Int))
      have hF : d3F n i = (x-(-2:Int))^2 := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
  · by_cases hp : i%2 = 0
    · have hpos : 0 ≤ (x-(-3:Int))*(x-(5:Int)) := exterior_nonnegative (by decide) (by omega)
      have hF : d3F n i = (x-(-3:Int))*(x-(5:Int)) := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos
    · have hpos : 0 ≤ (x-(-7:Int))*(x-(1:Int)) := exterior_nonnegative (by decide) (by omega)
      have hF : d3F n i = (x-(-7:Int))*(x-(1:Int)) := by
        simp [d3F, he, d3dual, paritySign, hp, hx] <;> ring
      rw [hF]
      exact hpos

/-- Exact all-length dual slack signs on the analytic range. -/
theorem d3_large_dual_slack {n i : Nat} (hn : 256 ≤ n) :
    0 ≤ d3Slack n i ∧ ((0 < i ∧ i < 3) → 0 < d3Slack n i) := by
  have hnI : (256 : Int) ≤ n := by exact_mod_cast hn
  let y : Int := (n:Int)-256
  have hy : 0 ≤ y := sub_nonneg.mpr hnI
  have hyx : (n:Int) = y+256 := by dsimp [y] <;> ring
  have hm := Nat.mod_lt n (by decide : 0 < 8)
  have hpos (hi : i = 1 ∨ i = 2) : 0 < d3Slack n i := by
    interval_cases he : n%8
    · rcases hi with rfl|rfl
      · have hs : d3Slack n 1 = 447068160+5262264*y+20646*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
      · have hs : d3Slack n 2 = 444745728+5243976*y+20610*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
    · rcases hi with rfl|rfl
      · have hs : d3Slack n 1 = 442990845+5230209*y+20583*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
      · have hs : d3Slack n 2 = 439516215+5202813*y+20529*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
    · rcases hi with rfl|rfl
      · have hs : d3Slack n 1 = 442401960+5225604*y+20574*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
      · have hs : d3Slack n 2 = 433184808+5152740*y+20430*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
    · rcases hi with rfl|rfl
      · have hs : d3Slack n 1 = 445328637+5248557*y+20619*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
      · have hs : d3Slack n 2 = 441841791+5221113*y+20565*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
    · rcases hi with rfl|rfl
      · have hs : d3Slack n 1 = 442429344+5225712*y+20574*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
      · have hs : d3Slack n 2 = 437784224+5189136*y+20502*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
    · rcases hi with rfl|rfl
      · have hs : d3Slack n 1 = 449988809+5285193*y+20691*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
      · have hs : d3Slack n 2 = 448824671+5276037*y+20673*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
    · rcases hi with rfl|rfl
      · have hs : d3Slack n 1 = 444724280+5243892*y+20610*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
      · have hs : d3Slack n 2 = 442414024+5225652*y+20574*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
    · rcases hi with rfl|rfl
      · have hs : d3Slack n 1 = 442969569+5230125*y+20583*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity
      · have hs : d3Slack n 2 = 434904659+5166369*y+20457*y^2+27*y^3 := by
          simp [d3Slack, d3den, d3num, d3W, d3F, he, d3dual, paritySign, hyx] <;> ring
        rw [hs]
        positivity

  by_cases hi : i = 0
  · subst i
    have hzero : d3Slack n 0 = 0 := by
      obtain ⟨beta,gamma,h0,h1⟩ := d3dual (n%8)
      simp [d3Slack, d3den, d3num, d3F, d3W, paritySign] <;> ring
    exact ⟨hzero.ge, by omega⟩
  · by_cases hj : i = 1 ∨ i = 2
    · exact ⟨(hpos hj).le, fun _ => hpos hj⟩
    · have hw : d3W n i = 0 := by
        cases i with
        | zero => contradiction
        | succ j => cases j with
          | zero => omega
          | succ j => cases j with
            | zero => omega
            | succ j => rfl
      have hd : 0 ≤ d3den n := by
        interval_cases he : n%8 <;> simp [d3den, he, d3dual] <;> omega
      rw [d3Slack, hw, mul_zero, sub_zero]
      exact ⟨mul_nonneg hd (d3F_nonnegative n i), by omega⟩
end QuantumFormalizations.CRSS

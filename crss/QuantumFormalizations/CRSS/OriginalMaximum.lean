import QuantumFormalizations.CRSS.Original
import QuantumFormalizations.CRSS.Downward
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.InfiniteSum.Basic

open scoped BigOperators
open Set

namespace QuantumFormalizations.CRSS

set_option maxHeartbeats 0
set_option maxRecDepth 4096

theorem original_lt_two {K : ℝ} {a : Coefficients 121}
    (ha : Feasible 121 41 K a) : K < 2 := by
  by_contra! hK
  rcases dimension_down_121 (by decide : 0 < 41) (by norm_num : (1 : ℝ) < 2) hK ha with ⟨b,hb⟩
  exact original_infeasible_at_two b hb

private noncomputable def Q : ℝ := (2 : ℝ)^121
private theorem Qpos : 0 < Q := by unfold Q; positivity

private theorem feasible_mass121 {K : ℝ} {a : Coefficients 121}
    (ha : Feasible 121 41 K a) : (∑ j, a j) = Q / K := by
  have hx := ha.2.low 0 (by decide)
  rw [transform_zero, ha.2.normalized, mul_one] at hx
  exact hx

private theorem feasible_coeffBound {K : ℝ} {a : Coefficients 121}
    (hK : (4/3 : ℝ) ≤ K) (ha : Feasible 121 41 K a) (i : Fin 122) : a i ≤ Q := by
  have hai := Finset.single_le_sum (fun j _ => ha.2.nonnegative j) (Finset.mem_univ i)
  rw [feasible_mass121 ha] at hai
  exact hai.trans ((div_le_iff₀ ha.1).mpr (by nlinarith [Qpos]))

private abbrev Pair := ℝ × Coefficients 121
private def box : Set Pair :=
  (Icc (4/3 : ℝ) 2) ×ˢ (Set.pi univ fun _ : Fin 122 => Icc 0 Q)

private theorem isCompact_box : IsCompact box := by
  apply isCompact_Icc.prod
  convert (isCompact_pi_infinite (fun _ : Fin 122 => (isCompact_Icc (a := (0 : ℝ)) (b := Q)))) using 1
  ext a
  simp [Set.mem_pi]
  exact forall_and.symm

private theorem cont_coord (i : Fin 122) : Continuous (fun z : Pair => z.2 i) :=
  (continuous_apply i).comp continuous_snd

private theorem cont_T (i : Fin 122) : Continuous (fun z : Pair => transform 121 z.2 i) := by
  unfold transform
  exact continuous_finset_sum _ fun j _ => continuous_const.mul (cont_coord j)

private theorem cont_S (i : Fin 122) : Continuous (fun z : Pair => shadow 121 z.2 i) := by
  unfold shadow transform alternate
  exact continuous_finset_sum _ fun j _ => continuous_const.mul
    (continuous_const.mul (cont_coord j))

private def constraints : Set Pair :=
  {z | z.2 0 = 1}
  ∩ (⋂ i : Fin 122, {z | Q * z.2 i ≤ z.1 * transform 121 z.2 i})
  ∩ (⋂ i : {i : Fin 122 // i.val < 41}, {z | z.1 * transform 121 z.2 i = Q * z.2 i})
  ∩ (⋂ i : Fin 122, {z | 0 ≤ shadow 121 z.2 i})

private theorem isClosed_constraints : IsClosed constraints := by
  unfold constraints
  apply IsClosed.inter
  · apply IsClosed.inter
    · apply IsClosed.inter
      · exact isClosed_eq (cont_coord 0) continuous_const
      · exact isClosed_iInter fun i =>
          isClosed_le (continuous_const.mul (cont_coord i)) (continuous_fst.mul (cont_T i))
    · exact isClosed_iInter fun i =>
        isClosed_eq (continuous_fst.mul (cont_T i)) (continuous_const.mul (cont_coord i))
  · exact isClosed_iInter fun i => isClosed_le continuous_const (cont_S i)

private theorem feasible_mem_box {K : ℝ} {a : Coefficients 121}
    (hK : (4/3 : ℝ) ≤ K) (ha : Feasible 121 41 K a) : (K,a) ∈ box := by
  refine ⟨⟨hK, (original_lt_two ha).le⟩, ?_⟩
  intro i _
  exact ⟨ha.2.nonnegative i, feasible_coeffBound hK ha i⟩

private theorem constraint_mem {K : ℝ} {a : Coefficients 121}
    (ha : Feasible 121 41 K a) : (K,a) ∈ constraints := by
  have hlhs (i : Fin 122) : K * (Q / K * a i) = Q * a i := by
    field_simp [ne_of_gt ha.1]
    <;> ring
  refine ⟨⟨⟨ha.2.normalized, mem_iInter.mpr fun i => ?_⟩,
    mem_iInter.mpr fun i => ?_⟩, mem_iInter.mpr fun i => ha.2.shadowNonnegative i⟩
  · have h := mul_le_mul_of_nonneg_left (ha.2.gap i) ha.1.le
    change K * (Q / K * a i) ≤ K * transform 121 a i at h
    rwa [hlhs] at h
  · have h := congrArg (K * ·) (ha.2.low i i.2)
    change K * transform 121 a i = K * (Q / K * a i) at h
    rwa [hlhs] at h

private theorem feasible_of_mem {z : Pair} (hb : z ∈ box) (hc : z ∈ constraints) :
    Feasible 121 41 z.1 z.2 := by
  have hk : 0 < z.1 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4/3) hb.1.1
  have hlhs (i : Fin 122) : z.1 * (Q / z.1 * z.2 i) = Q * z.2 i := by
    field_simp [ne_of_gt hk]
    <;> ring
  refine ⟨hk, ⟨div_pos Qpos hk, hc.1.1.1, fun i => (hb.2 i (mem_univ i)).1,
    ?_, ?_, fun i => mem_iInter.mp hc.2 i⟩⟩
  · intro i
    have hc' := mem_iInter.mp hc.1.1.2 i
    change Q * z.2 i ≤ z.1 * transform 121 z.2 i at hc'
    apply (mul_le_mul_left hk).mp
    change z.1 * (Q / z.1 * z.2 i) ≤ _
    rwa [hlhs]
  · intro i hi
    have hc' := mem_iInter.mp hc.1.2 ⟨i, hi⟩
    change z.1 * transform 121 z.2 i = Q * z.2 i at hc'
    apply mul_left_cancel₀ (ne_of_gt hk)
    change _ = z.1 * (Q / z.1 * z.2 i)
    rwa [hlhs]

/-- The largest feasible real dimension is attained strictly between 1 and 2,
and no extremizer is pure. This is the counterexample to the original conjecture. -/
theorem original_counterexample :
    ∃ (Kmax : ℝ) (a : Coefficients 121),
      4/3 ≤ Kmax ∧ Kmax < 2 ∧ Feasible 121 41 Kmax a ∧
      (∀ (K : ℝ) (b : Coefficients 121), Feasible 121 41 K b → K ≤ Kmax) ∧
      (∀ b : Coefficients 121, Feasible 121 41 Kmax b → ¬ Pure 121 41 b) := by
  have hcomp : IsCompact (box ∩ constraints) :=
    isCompact_box.inter_right isClosed_constraints
  have hne : (box ∩ constraints).Nonempty := by
    rcases original_witness_exists with ⟨a,ha⟩
    exact ⟨(4/3,a), feasible_mem_box le_rfl ha, constraint_mem ha⟩
  rcases hcomp.exists_isMaxOn hne (f := Prod.fst) continuous_fst.continuousOn with
    ⟨z, hz, hmax⟩
  have hf := feasible_of_mem hz.1 hz.2
  refine ⟨z.1, z.2, hz.1.1.1, original_lt_two hf, hf, ?_, ?_⟩
  · intro K b hb
    by_cases hK : (4/3 : ℝ) ≤ K
    · exact hmax (show (K,b) ∈ box ∩ constraints from
        ⟨feasible_mem_box hK hb, constraint_mem hb⟩)
    · exact (lt_of_not_ge hK).le.trans hz.1.1.1
  · intro b hb
    exact original_no_pure hb

#print axioms original_counterexample
end QuantumFormalizations.CRSS

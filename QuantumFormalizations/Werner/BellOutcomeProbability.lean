module

public import QuantumFormalizations.Werner.TwoCopyWitness
public import QuantumFormalizations.Werner.Visibility

@[expose] public section


noncomputable section
open Matrix
open scoped BigOperators Matrix
namespace WernerThreshold

theorem trace_conditional_critical {d : ℕ} (hd : 2≤d) (A : Local d) :
    (conditional A (state d (critical d))).trace = A.trace/(d:ℂ) := by
  change (∑ i, conditional A (state d (critical d)) i i)=_
  simp_rw [← criticalEffectEntry_physical hd]
  exact criticalEffectEntry_trace (by omega) A

/-- The joint Bell outcome used in the two-copy obstruction has probability
exactly 1/d², in the physical two-copy experiment. -/
theorem bellSigma_probability (n : ℕ) :
    (bellSigma n).trace = 1/(((n+2:ℕ):ℂ)^2) := by
  have hne : (0 : Fin (n+2))≠1 := Fin.zero_ne_one'
  have hd : 2≤n+2 := by omega
  simp only [bellSigma,bellEffect,twinConditional_smul,twinConditional_add,twinConditional_tensor,
    Matrix.trace_smul,Matrix.trace_add,localTensor_trace,trace_conditional_critical hd,
    trace_matrixUnit,if_pos rfl,if_neg hne,if_neg hne.symm,zero_div,zero_mul,add_zero,zero_add,
    smul_eq_mul]
  norm_num
  rw [← inv_pow]
  ring

#print axioms WernerThreshold.bellSigma_probability
end WernerThreshold

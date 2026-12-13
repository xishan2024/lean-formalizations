module
import QuantumFormalizations.HammingBound.Coarse00
import QuantumFormalizations.HammingBound.Coarse05
import QuantumFormalizations.HammingBound.Coarse19
import QuantumFormalizations.HammingBound.Coarse35
import QuantumFormalizations.HammingBound.Coarse01
import QuantumFormalizations.HammingBound.Coarse06
import QuantumFormalizations.HammingBound.Coarse07
import QuantumFormalizations.HammingBound.Coarse08
import QuantumFormalizations.HammingBound.Coarse13
import QuantumFormalizations.HammingBound.Coarse31
public import QuantumFormalizations.HammingBound.QutritEarlyCoarseGeometry
public import QuantumFormalizations.HammingBound.QutritEarlyMultiplierBoxesData
public import QuantumFormalizations.HammingBound.AffineKernelLiteMemoEquivalenceCore
@[expose] public section
namespace QuantumFormalizations.HammingBound
set_option maxHeartbeats 0
set_option maxRecDepth 16000
private theorem degree : multEarlyInteriorDegree = HammingKernelLite.affineEarlyDegree := by
  funext j
  fin_cases j <;> decide +kernel

private theorem coeff : multEarlyInteriorCoeff = HammingKernelLite.multEarlyInteriorCoeff :=
  funext (fun k => (affineKernelLite_early_coeff k).symm)


private def Coarse00Spec : EarlyCertificateBox := ⟨HammingKernelLite.Coarse00D,HammingKernelLite.Coarse00L,HammingKernelLite.Coarse00W⟩

private theorem Coarse00_check :
    fastCheckAffine4 Coarse00Spec.D Coarse00Spec.L Coarse00Spec.W multEarlyInteriorDegree multEarlyInteriorCoeff = true := by
  apply fastCheckAffine4_of_slabs
  intro i hi j hj
  rw [← checkAffineSlab4Skip_eq _ _ _ _ _ _ _ hj,
    ← affineKernelLite_check4_eq, degree, coeff]
  change HammingKernelLite.checkAffineSlab4Skip HammingKernelLite.Coarse00D HammingKernelLite.Coarse00L HammingKernelLite.Coarse00W
    HammingKernelLite.affineEarlyDegree HammingKernelLite.multEarlyInteriorCoeff i j = true
  change i ≤ 7 at hi
  change j ≤ 11 at hj
  interval_cases i
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse00Memo0_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse00Check0_0
    · exact HammingKernelLite.Coarse00Check0_1
    · exact HammingKernelLite.Coarse00Check0_2
    · exact HammingKernelLite.Coarse00Check0_3
    · exact HammingKernelLite.Coarse00Check0_4
    · exact HammingKernelLite.Coarse00Check0_5
    · exact HammingKernelLite.Coarse00Check0_6
    · exact HammingKernelLite.Coarse00Check0_7
    · exact HammingKernelLite.Coarse00Check0_8
    · exact HammingKernelLite.Coarse00Check0_9
    · exact HammingKernelLite.Coarse00Check0_10
    · exact HammingKernelLite.Coarse00Check0_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse00Memo1_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse00Check1_0
    · exact HammingKernelLite.Coarse00Check1_1
    · exact HammingKernelLite.Coarse00Check1_2
    · exact HammingKernelLite.Coarse00Check1_3
    · exact HammingKernelLite.Coarse00Check1_4
    · exact HammingKernelLite.Coarse00Check1_5
    · exact HammingKernelLite.Coarse00Check1_6
    · exact HammingKernelLite.Coarse00Check1_7
    · exact HammingKernelLite.Coarse00Check1_8
    · exact HammingKernelLite.Coarse00Check1_9
    · exact HammingKernelLite.Coarse00Check1_10
    · exact HammingKernelLite.Coarse00Check1_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse00Memo2_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse00Check2_0
    · exact HammingKernelLite.Coarse00Check2_1
    · exact HammingKernelLite.Coarse00Check2_2
    · exact HammingKernelLite.Coarse00Check2_3
    · exact HammingKernelLite.Coarse00Check2_4
    · exact HammingKernelLite.Coarse00Check2_5
    · exact HammingKernelLite.Coarse00Check2_6
    · exact HammingKernelLite.Coarse00Check2_7
    · exact HammingKernelLite.Coarse00Check2_8
    · exact HammingKernelLite.Coarse00Check2_9
    · exact HammingKernelLite.Coarse00Check2_10
    · exact HammingKernelLite.Coarse00Check2_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse00Memo3_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse00Check3_0
    · exact HammingKernelLite.Coarse00Check3_1
    · exact HammingKernelLite.Coarse00Check3_2
    · exact HammingKernelLite.Coarse00Check3_3
    · exact HammingKernelLite.Coarse00Check3_4
    · exact HammingKernelLite.Coarse00Check3_5
    · exact HammingKernelLite.Coarse00Check3_6
    · exact HammingKernelLite.Coarse00Check3_7
    · exact HammingKernelLite.Coarse00Check3_8
    · exact HammingKernelLite.Coarse00Check3_9
    · exact HammingKernelLite.Coarse00Check3_10
    · exact HammingKernelLite.Coarse00Check3_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse00Memo4_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse00Check4_0
    · exact HammingKernelLite.Coarse00Check4_1
    · exact HammingKernelLite.Coarse00Check4_2
    · exact HammingKernelLite.Coarse00Check4_3
    · exact HammingKernelLite.Coarse00Check4_4
    · exact HammingKernelLite.Coarse00Check4_5
    · exact HammingKernelLite.Coarse00Check4_6
    · exact HammingKernelLite.Coarse00Check4_7
    · exact HammingKernelLite.Coarse00Check4_8
    · exact HammingKernelLite.Coarse00Check4_9
    · exact HammingKernelLite.Coarse00Check4_10
    · exact HammingKernelLite.Coarse00Check4_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse00Memo5_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse00Check5_0
    · exact HammingKernelLite.Coarse00Check5_1
    · exact HammingKernelLite.Coarse00Check5_2
    · exact HammingKernelLite.Coarse00Check5_3
    · exact HammingKernelLite.Coarse00Check5_4
    · exact HammingKernelLite.Coarse00Check5_5
    · exact HammingKernelLite.Coarse00Check5_6
    · exact HammingKernelLite.Coarse00Check5_7
    · exact HammingKernelLite.Coarse00Check5_8
    · exact HammingKernelLite.Coarse00Check5_9
    · exact HammingKernelLite.Coarse00Check5_10
    · exact HammingKernelLite.Coarse00Check5_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse00Memo6_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse00Check6_0
    · exact HammingKernelLite.Coarse00Check6_1
    · exact HammingKernelLite.Coarse00Check6_2
    · exact HammingKernelLite.Coarse00Check6_3
    · exact HammingKernelLite.Coarse00Check6_4
    · exact HammingKernelLite.Coarse00Check6_5
    · exact HammingKernelLite.Coarse00Check6_6
    · exact HammingKernelLite.Coarse00Check6_7
    · exact HammingKernelLite.Coarse00Check6_8
    · exact HammingKernelLite.Coarse00Check6_9
    · exact HammingKernelLite.Coarse00Check6_10
    · exact HammingKernelLite.Coarse00Check6_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse00Memo7_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse00Check7_0
    · exact HammingKernelLite.Coarse00Check7_1
    · exact HammingKernelLite.Coarse00Check7_2
    · exact HammingKernelLite.Coarse00Check7_3
    · exact HammingKernelLite.Coarse00Check7_4
    · exact HammingKernelLite.Coarse00Check7_5
    · exact HammingKernelLite.Coarse00Check7_6
    · exact HammingKernelLite.Coarse00Check7_7
    · exact HammingKernelLite.Coarse00Check7_8
    · exact HammingKernelLite.Coarse00Check7_9
    · exact HammingKernelLite.Coarse00Check7_10
    · exact HammingKernelLite.Coarse00Check7_11

private def Coarse05Spec : EarlyCertificateBox := ⟨HammingKernelLite.Coarse05D,HammingKernelLite.Coarse05L,HammingKernelLite.Coarse05W⟩

private theorem Coarse05_check :
    fastCheckAffine4 Coarse05Spec.D Coarse05Spec.L Coarse05Spec.W multEarlyInteriorDegree multEarlyInteriorCoeff = true := by
  apply fastCheckAffine4_of_slabs
  intro i hi j hj
  rw [← checkAffineSlab4Skip_eq _ _ _ _ _ _ _ hj,
    ← affineKernelLite_check4_eq, degree, coeff]
  change HammingKernelLite.checkAffineSlab4Skip HammingKernelLite.Coarse05D HammingKernelLite.Coarse05L HammingKernelLite.Coarse05W
    HammingKernelLite.affineEarlyDegree HammingKernelLite.multEarlyInteriorCoeff i j = true
  change i ≤ 7 at hi
  change j ≤ 11 at hj
  interval_cases i
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse05Memo0_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse05Check0_0
    · exact HammingKernelLite.Coarse05Check0_1
    · exact HammingKernelLite.Coarse05Check0_2
    · exact HammingKernelLite.Coarse05Check0_3
    · exact HammingKernelLite.Coarse05Check0_4
    · exact HammingKernelLite.Coarse05Check0_5
    · exact HammingKernelLite.Coarse05Check0_6
    · exact HammingKernelLite.Coarse05Check0_7
    · exact HammingKernelLite.Coarse05Check0_8
    · exact HammingKernelLite.Coarse05Check0_9
    · exact HammingKernelLite.Coarse05Check0_10
    · exact HammingKernelLite.Coarse05Check0_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse05Memo1_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse05Check1_0
    · exact HammingKernelLite.Coarse05Check1_1
    · exact HammingKernelLite.Coarse05Check1_2
    · exact HammingKernelLite.Coarse05Check1_3
    · exact HammingKernelLite.Coarse05Check1_4
    · exact HammingKernelLite.Coarse05Check1_5
    · exact HammingKernelLite.Coarse05Check1_6
    · exact HammingKernelLite.Coarse05Check1_7
    · exact HammingKernelLite.Coarse05Check1_8
    · exact HammingKernelLite.Coarse05Check1_9
    · exact HammingKernelLite.Coarse05Check1_10
    · exact HammingKernelLite.Coarse05Check1_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse05Memo2_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse05Check2_0
    · exact HammingKernelLite.Coarse05Check2_1
    · exact HammingKernelLite.Coarse05Check2_2
    · exact HammingKernelLite.Coarse05Check2_3
    · exact HammingKernelLite.Coarse05Check2_4
    · exact HammingKernelLite.Coarse05Check2_5
    · exact HammingKernelLite.Coarse05Check2_6
    · exact HammingKernelLite.Coarse05Check2_7
    · exact HammingKernelLite.Coarse05Check2_8
    · exact HammingKernelLite.Coarse05Check2_9
    · exact HammingKernelLite.Coarse05Check2_10
    · exact HammingKernelLite.Coarse05Check2_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse05Memo3_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse05Check3_0
    · exact HammingKernelLite.Coarse05Check3_1
    · exact HammingKernelLite.Coarse05Check3_2
    · exact HammingKernelLite.Coarse05Check3_3
    · exact HammingKernelLite.Coarse05Check3_4
    · exact HammingKernelLite.Coarse05Check3_5
    · exact HammingKernelLite.Coarse05Check3_6
    · exact HammingKernelLite.Coarse05Check3_7
    · exact HammingKernelLite.Coarse05Check3_8
    · exact HammingKernelLite.Coarse05Check3_9
    · exact HammingKernelLite.Coarse05Check3_10
    · exact HammingKernelLite.Coarse05Check3_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse05Memo4_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse05Check4_0
    · exact HammingKernelLite.Coarse05Check4_1
    · exact HammingKernelLite.Coarse05Check4_2
    · exact HammingKernelLite.Coarse05Check4_3
    · exact HammingKernelLite.Coarse05Check4_4
    · exact HammingKernelLite.Coarse05Check4_5
    · exact HammingKernelLite.Coarse05Check4_6
    · exact HammingKernelLite.Coarse05Check4_7
    · exact HammingKernelLite.Coarse05Check4_8
    · exact HammingKernelLite.Coarse05Check4_9
    · exact HammingKernelLite.Coarse05Check4_10
    · exact HammingKernelLite.Coarse05Check4_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse05Memo5_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse05Check5_0
    · exact HammingKernelLite.Coarse05Check5_1
    · exact HammingKernelLite.Coarse05Check5_2
    · exact HammingKernelLite.Coarse05Check5_3
    · exact HammingKernelLite.Coarse05Check5_4
    · exact HammingKernelLite.Coarse05Check5_5
    · exact HammingKernelLite.Coarse05Check5_6
    · exact HammingKernelLite.Coarse05Check5_7
    · exact HammingKernelLite.Coarse05Check5_8
    · exact HammingKernelLite.Coarse05Check5_9
    · exact HammingKernelLite.Coarse05Check5_10
    · exact HammingKernelLite.Coarse05Check5_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse05Memo6_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse05Check6_0
    · exact HammingKernelLite.Coarse05Check6_1
    · exact HammingKernelLite.Coarse05Check6_2
    · exact HammingKernelLite.Coarse05Check6_3
    · exact HammingKernelLite.Coarse05Check6_4
    · exact HammingKernelLite.Coarse05Check6_5
    · exact HammingKernelLite.Coarse05Check6_6
    · exact HammingKernelLite.Coarse05Check6_7
    · exact HammingKernelLite.Coarse05Check6_8
    · exact HammingKernelLite.Coarse05Check6_9
    · exact HammingKernelLite.Coarse05Check6_10
    · exact HammingKernelLite.Coarse05Check6_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse05Memo7_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse05Check7_0
    · exact HammingKernelLite.Coarse05Check7_1
    · exact HammingKernelLite.Coarse05Check7_2
    · exact HammingKernelLite.Coarse05Check7_3
    · exact HammingKernelLite.Coarse05Check7_4
    · exact HammingKernelLite.Coarse05Check7_5
    · exact HammingKernelLite.Coarse05Check7_6
    · exact HammingKernelLite.Coarse05Check7_7
    · exact HammingKernelLite.Coarse05Check7_8
    · exact HammingKernelLite.Coarse05Check7_9
    · exact HammingKernelLite.Coarse05Check7_10
    · exact HammingKernelLite.Coarse05Check7_11

private def Coarse19Spec : EarlyCertificateBox := ⟨HammingKernelLite.Coarse19D,HammingKernelLite.Coarse19L,HammingKernelLite.Coarse19W⟩

private theorem Coarse19_check :
    fastCheckAffine4 Coarse19Spec.D Coarse19Spec.L Coarse19Spec.W multEarlyInteriorDegree multEarlyInteriorCoeff = true := by
  apply fastCheckAffine4_of_slabs
  intro i hi j hj
  rw [← checkAffineSlab4Skip_eq _ _ _ _ _ _ _ hj,
    ← affineKernelLite_check4_eq, degree, coeff]
  change HammingKernelLite.checkAffineSlab4Skip HammingKernelLite.Coarse19D HammingKernelLite.Coarse19L HammingKernelLite.Coarse19W
    HammingKernelLite.affineEarlyDegree HammingKernelLite.multEarlyInteriorCoeff i j = true
  change i ≤ 7 at hi
  change j ≤ 11 at hj
  interval_cases i
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse19Memo0_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse19Check0_0
    · exact HammingKernelLite.Coarse19Check0_1
    · exact HammingKernelLite.Coarse19Check0_2
    · exact HammingKernelLite.Coarse19Check0_3
    · exact HammingKernelLite.Coarse19Check0_4
    · exact HammingKernelLite.Coarse19Check0_5
    · exact HammingKernelLite.Coarse19Check0_6
    · exact HammingKernelLite.Coarse19Check0_7
    · exact HammingKernelLite.Coarse19Check0_8
    · exact HammingKernelLite.Coarse19Check0_9
    · exact HammingKernelLite.Coarse19Check0_10
    · exact HammingKernelLite.Coarse19Check0_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse19Memo1_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse19Check1_0
    · exact HammingKernelLite.Coarse19Check1_1
    · exact HammingKernelLite.Coarse19Check1_2
    · exact HammingKernelLite.Coarse19Check1_3
    · exact HammingKernelLite.Coarse19Check1_4
    · exact HammingKernelLite.Coarse19Check1_5
    · exact HammingKernelLite.Coarse19Check1_6
    · exact HammingKernelLite.Coarse19Check1_7
    · exact HammingKernelLite.Coarse19Check1_8
    · exact HammingKernelLite.Coarse19Check1_9
    · exact HammingKernelLite.Coarse19Check1_10
    · exact HammingKernelLite.Coarse19Check1_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse19Memo2_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse19Check2_0
    · exact HammingKernelLite.Coarse19Check2_1
    · exact HammingKernelLite.Coarse19Check2_2
    · exact HammingKernelLite.Coarse19Check2_3
    · exact HammingKernelLite.Coarse19Check2_4
    · exact HammingKernelLite.Coarse19Check2_5
    · exact HammingKernelLite.Coarse19Check2_6
    · exact HammingKernelLite.Coarse19Check2_7
    · exact HammingKernelLite.Coarse19Check2_8
    · exact HammingKernelLite.Coarse19Check2_9
    · exact HammingKernelLite.Coarse19Check2_10
    · exact HammingKernelLite.Coarse19Check2_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse19Memo3_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse19Check3_0
    · exact HammingKernelLite.Coarse19Check3_1
    · exact HammingKernelLite.Coarse19Check3_2
    · exact HammingKernelLite.Coarse19Check3_3
    · exact HammingKernelLite.Coarse19Check3_4
    · exact HammingKernelLite.Coarse19Check3_5
    · exact HammingKernelLite.Coarse19Check3_6
    · exact HammingKernelLite.Coarse19Check3_7
    · exact HammingKernelLite.Coarse19Check3_8
    · exact HammingKernelLite.Coarse19Check3_9
    · exact HammingKernelLite.Coarse19Check3_10
    · exact HammingKernelLite.Coarse19Check3_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse19Memo4_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse19Check4_0
    · exact HammingKernelLite.Coarse19Check4_1
    · exact HammingKernelLite.Coarse19Check4_2
    · exact HammingKernelLite.Coarse19Check4_3
    · exact HammingKernelLite.Coarse19Check4_4
    · exact HammingKernelLite.Coarse19Check4_5
    · exact HammingKernelLite.Coarse19Check4_6
    · exact HammingKernelLite.Coarse19Check4_7
    · exact HammingKernelLite.Coarse19Check4_8
    · exact HammingKernelLite.Coarse19Check4_9
    · exact HammingKernelLite.Coarse19Check4_10
    · exact HammingKernelLite.Coarse19Check4_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse19Memo5_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse19Check5_0
    · exact HammingKernelLite.Coarse19Check5_1
    · exact HammingKernelLite.Coarse19Check5_2
    · exact HammingKernelLite.Coarse19Check5_3
    · exact HammingKernelLite.Coarse19Check5_4
    · exact HammingKernelLite.Coarse19Check5_5
    · exact HammingKernelLite.Coarse19Check5_6
    · exact HammingKernelLite.Coarse19Check5_7
    · exact HammingKernelLite.Coarse19Check5_8
    · exact HammingKernelLite.Coarse19Check5_9
    · exact HammingKernelLite.Coarse19Check5_10
    · exact HammingKernelLite.Coarse19Check5_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse19Memo6_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse19Check6_0
    · exact HammingKernelLite.Coarse19Check6_1
    · exact HammingKernelLite.Coarse19Check6_2
    · exact HammingKernelLite.Coarse19Check6_3
    · exact HammingKernelLite.Coarse19Check6_4
    · exact HammingKernelLite.Coarse19Check6_5
    · exact HammingKernelLite.Coarse19Check6_6
    · exact HammingKernelLite.Coarse19Check6_7
    · exact HammingKernelLite.Coarse19Check6_8
    · exact HammingKernelLite.Coarse19Check6_9
    · exact HammingKernelLite.Coarse19Check6_10
    · exact HammingKernelLite.Coarse19Check6_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse19Memo7_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse19Check7_0
    · exact HammingKernelLite.Coarse19Check7_1
    · exact HammingKernelLite.Coarse19Check7_2
    · exact HammingKernelLite.Coarse19Check7_3
    · exact HammingKernelLite.Coarse19Check7_4
    · exact HammingKernelLite.Coarse19Check7_5
    · exact HammingKernelLite.Coarse19Check7_6
    · exact HammingKernelLite.Coarse19Check7_7
    · exact HammingKernelLite.Coarse19Check7_8
    · exact HammingKernelLite.Coarse19Check7_9
    · exact HammingKernelLite.Coarse19Check7_10
    · exact HammingKernelLite.Coarse19Check7_11

private def Coarse35Spec : EarlyCertificateBox := ⟨HammingKernelLite.Coarse35D,HammingKernelLite.Coarse35L,HammingKernelLite.Coarse35W⟩

private theorem Coarse35_check :
    fastCheckAffine4 Coarse35Spec.D Coarse35Spec.L Coarse35Spec.W multEarlyInteriorDegree multEarlyInteriorCoeff = true := by
  apply fastCheckAffine4_of_slabs
  intro i hi j hj
  rw [← checkAffineSlab4Skip_eq _ _ _ _ _ _ _ hj,
    ← affineKernelLite_check4_eq, degree, coeff]
  change HammingKernelLite.checkAffineSlab4Skip HammingKernelLite.Coarse35D HammingKernelLite.Coarse35L HammingKernelLite.Coarse35W
    HammingKernelLite.affineEarlyDegree HammingKernelLite.multEarlyInteriorCoeff i j = true
  change i ≤ 7 at hi
  change j ≤ 11 at hj
  interval_cases i
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse35Memo0_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse35Check0_0
    · exact HammingKernelLite.Coarse35Check0_1
    · exact HammingKernelLite.Coarse35Check0_2
    · exact HammingKernelLite.Coarse35Check0_3
    · exact HammingKernelLite.Coarse35Check0_4
    · exact HammingKernelLite.Coarse35Check0_5
    · exact HammingKernelLite.Coarse35Check0_6
    · exact HammingKernelLite.Coarse35Check0_7
    · exact HammingKernelLite.Coarse35Check0_8
    · exact HammingKernelLite.Coarse35Check0_9
    · exact HammingKernelLite.Coarse35Check0_10
    · exact HammingKernelLite.Coarse35Check0_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse35Memo1_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse35Check1_0
    · exact HammingKernelLite.Coarse35Check1_1
    · exact HammingKernelLite.Coarse35Check1_2
    · exact HammingKernelLite.Coarse35Check1_3
    · exact HammingKernelLite.Coarse35Check1_4
    · exact HammingKernelLite.Coarse35Check1_5
    · exact HammingKernelLite.Coarse35Check1_6
    · exact HammingKernelLite.Coarse35Check1_7
    · exact HammingKernelLite.Coarse35Check1_8
    · exact HammingKernelLite.Coarse35Check1_9
    · exact HammingKernelLite.Coarse35Check1_10
    · exact HammingKernelLite.Coarse35Check1_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse35Memo2_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse35Check2_0
    · exact HammingKernelLite.Coarse35Check2_1
    · exact HammingKernelLite.Coarse35Check2_2
    · exact HammingKernelLite.Coarse35Check2_3
    · exact HammingKernelLite.Coarse35Check2_4
    · exact HammingKernelLite.Coarse35Check2_5
    · exact HammingKernelLite.Coarse35Check2_6
    · exact HammingKernelLite.Coarse35Check2_7
    · exact HammingKernelLite.Coarse35Check2_8
    · exact HammingKernelLite.Coarse35Check2_9
    · exact HammingKernelLite.Coarse35Check2_10
    · exact HammingKernelLite.Coarse35Check2_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse35Memo3_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse35Check3_0
    · exact HammingKernelLite.Coarse35Check3_1
    · exact HammingKernelLite.Coarse35Check3_2
    · exact HammingKernelLite.Coarse35Check3_3
    · exact HammingKernelLite.Coarse35Check3_4
    · exact HammingKernelLite.Coarse35Check3_5
    · exact HammingKernelLite.Coarse35Check3_6
    · exact HammingKernelLite.Coarse35Check3_7
    · exact HammingKernelLite.Coarse35Check3_8
    · exact HammingKernelLite.Coarse35Check3_9
    · exact HammingKernelLite.Coarse35Check3_10
    · exact HammingKernelLite.Coarse35Check3_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse35Memo4_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse35Check4_0
    · exact HammingKernelLite.Coarse35Check4_1
    · exact HammingKernelLite.Coarse35Check4_2
    · exact HammingKernelLite.Coarse35Check4_3
    · exact HammingKernelLite.Coarse35Check4_4
    · exact HammingKernelLite.Coarse35Check4_5
    · exact HammingKernelLite.Coarse35Check4_6
    · exact HammingKernelLite.Coarse35Check4_7
    · exact HammingKernelLite.Coarse35Check4_8
    · exact HammingKernelLite.Coarse35Check4_9
    · exact HammingKernelLite.Coarse35Check4_10
    · exact HammingKernelLite.Coarse35Check4_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse35Memo5_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse35Check5_0
    · exact HammingKernelLite.Coarse35Check5_1
    · exact HammingKernelLite.Coarse35Check5_2
    · exact HammingKernelLite.Coarse35Check5_3
    · exact HammingKernelLite.Coarse35Check5_4
    · exact HammingKernelLite.Coarse35Check5_5
    · exact HammingKernelLite.Coarse35Check5_6
    · exact HammingKernelLite.Coarse35Check5_7
    · exact HammingKernelLite.Coarse35Check5_8
    · exact HammingKernelLite.Coarse35Check5_9
    · exact HammingKernelLite.Coarse35Check5_10
    · exact HammingKernelLite.Coarse35Check5_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse35Memo6_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse35Check6_0
    · exact HammingKernelLite.Coarse35Check6_1
    · exact HammingKernelLite.Coarse35Check6_2
    · exact HammingKernelLite.Coarse35Check6_3
    · exact HammingKernelLite.Coarse35Check6_4
    · exact HammingKernelLite.Coarse35Check6_5
    · exact HammingKernelLite.Coarse35Check6_6
    · exact HammingKernelLite.Coarse35Check6_7
    · exact HammingKernelLite.Coarse35Check6_8
    · exact HammingKernelLite.Coarse35Check6_9
    · exact HammingKernelLite.Coarse35Check6_10
    · exact HammingKernelLite.Coarse35Check6_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse35Memo7_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse35Check7_0
    · exact HammingKernelLite.Coarse35Check7_1
    · exact HammingKernelLite.Coarse35Check7_2
    · exact HammingKernelLite.Coarse35Check7_3
    · exact HammingKernelLite.Coarse35Check7_4
    · exact HammingKernelLite.Coarse35Check7_5
    · exact HammingKernelLite.Coarse35Check7_6
    · exact HammingKernelLite.Coarse35Check7_7
    · exact HammingKernelLite.Coarse35Check7_8
    · exact HammingKernelLite.Coarse35Check7_9
    · exact HammingKernelLite.Coarse35Check7_10
    · exact HammingKernelLite.Coarse35Check7_11

private def Coarse01Spec : EarlyCertificateBox := ⟨HammingKernelLite.Coarse01D,HammingKernelLite.Coarse01L,HammingKernelLite.Coarse01W⟩

private theorem Coarse01_check :
    fastCheckAffine4 Coarse01Spec.D Coarse01Spec.L Coarse01Spec.W multEarlyInteriorDegree multEarlyInteriorCoeff = true := by
  apply fastCheckAffine4_of_slabs
  intro i hi j hj
  rw [← checkAffineSlab4Skip_eq _ _ _ _ _ _ _ hj,
    ← affineKernelLite_check4_eq, degree, coeff]
  change HammingKernelLite.checkAffineSlab4Skip HammingKernelLite.Coarse01D HammingKernelLite.Coarse01L HammingKernelLite.Coarse01W
    HammingKernelLite.affineEarlyDegree HammingKernelLite.multEarlyInteriorCoeff i j = true
  change i ≤ 7 at hi
  change j ≤ 11 at hj
  interval_cases i
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse01Memo0_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse01Check0_0
    · exact HammingKernelLite.Coarse01Check0_1
    · exact HammingKernelLite.Coarse01Check0_2
    · exact HammingKernelLite.Coarse01Check0_3
    · exact HammingKernelLite.Coarse01Check0_4
    · exact HammingKernelLite.Coarse01Check0_5
    · exact HammingKernelLite.Coarse01Check0_6
    · exact HammingKernelLite.Coarse01Check0_7
    · exact HammingKernelLite.Coarse01Check0_8
    · exact HammingKernelLite.Coarse01Check0_9
    · exact HammingKernelLite.Coarse01Check0_10
    · exact HammingKernelLite.Coarse01Check0_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse01Memo1_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse01Check1_0
    · exact HammingKernelLite.Coarse01Check1_1
    · exact HammingKernelLite.Coarse01Check1_2
    · exact HammingKernelLite.Coarse01Check1_3
    · exact HammingKernelLite.Coarse01Check1_4
    · exact HammingKernelLite.Coarse01Check1_5
    · exact HammingKernelLite.Coarse01Check1_6
    · exact HammingKernelLite.Coarse01Check1_7
    · exact HammingKernelLite.Coarse01Check1_8
    · exact HammingKernelLite.Coarse01Check1_9
    · exact HammingKernelLite.Coarse01Check1_10
    · exact HammingKernelLite.Coarse01Check1_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse01Memo2_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse01Check2_0
    · exact HammingKernelLite.Coarse01Check2_1
    · exact HammingKernelLite.Coarse01Check2_2
    · exact HammingKernelLite.Coarse01Check2_3
    · exact HammingKernelLite.Coarse01Check2_4
    · exact HammingKernelLite.Coarse01Check2_5
    · exact HammingKernelLite.Coarse01Check2_6
    · exact HammingKernelLite.Coarse01Check2_7
    · exact HammingKernelLite.Coarse01Check2_8
    · exact HammingKernelLite.Coarse01Check2_9
    · exact HammingKernelLite.Coarse01Check2_10
    · exact HammingKernelLite.Coarse01Check2_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse01Memo3_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse01Check3_0
    · exact HammingKernelLite.Coarse01Check3_1
    · exact HammingKernelLite.Coarse01Check3_2
    · exact HammingKernelLite.Coarse01Check3_3
    · exact HammingKernelLite.Coarse01Check3_4
    · exact HammingKernelLite.Coarse01Check3_5
    · exact HammingKernelLite.Coarse01Check3_6
    · exact HammingKernelLite.Coarse01Check3_7
    · exact HammingKernelLite.Coarse01Check3_8
    · exact HammingKernelLite.Coarse01Check3_9
    · exact HammingKernelLite.Coarse01Check3_10
    · exact HammingKernelLite.Coarse01Check3_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse01Memo4_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse01Check4_0
    · exact HammingKernelLite.Coarse01Check4_1
    · exact HammingKernelLite.Coarse01Check4_2
    · exact HammingKernelLite.Coarse01Check4_3
    · exact HammingKernelLite.Coarse01Check4_4
    · exact HammingKernelLite.Coarse01Check4_5
    · exact HammingKernelLite.Coarse01Check4_6
    · exact HammingKernelLite.Coarse01Check4_7
    · exact HammingKernelLite.Coarse01Check4_8
    · exact HammingKernelLite.Coarse01Check4_9
    · exact HammingKernelLite.Coarse01Check4_10
    · exact HammingKernelLite.Coarse01Check4_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse01Memo5_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse01Check5_0
    · exact HammingKernelLite.Coarse01Check5_1
    · exact HammingKernelLite.Coarse01Check5_2
    · exact HammingKernelLite.Coarse01Check5_3
    · exact HammingKernelLite.Coarse01Check5_4
    · exact HammingKernelLite.Coarse01Check5_5
    · exact HammingKernelLite.Coarse01Check5_6
    · exact HammingKernelLite.Coarse01Check5_7
    · exact HammingKernelLite.Coarse01Check5_8
    · exact HammingKernelLite.Coarse01Check5_9
    · exact HammingKernelLite.Coarse01Check5_10
    · exact HammingKernelLite.Coarse01Check5_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse01Memo6_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse01Check6_0
    · exact HammingKernelLite.Coarse01Check6_1
    · exact HammingKernelLite.Coarse01Check6_2
    · exact HammingKernelLite.Coarse01Check6_3
    · exact HammingKernelLite.Coarse01Check6_4
    · exact HammingKernelLite.Coarse01Check6_5
    · exact HammingKernelLite.Coarse01Check6_6
    · exact HammingKernelLite.Coarse01Check6_7
    · exact HammingKernelLite.Coarse01Check6_8
    · exact HammingKernelLite.Coarse01Check6_9
    · exact HammingKernelLite.Coarse01Check6_10
    · exact HammingKernelLite.Coarse01Check6_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse01Memo7_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse01Check7_0
    · exact HammingKernelLite.Coarse01Check7_1
    · exact HammingKernelLite.Coarse01Check7_2
    · exact HammingKernelLite.Coarse01Check7_3
    · exact HammingKernelLite.Coarse01Check7_4
    · exact HammingKernelLite.Coarse01Check7_5
    · exact HammingKernelLite.Coarse01Check7_6
    · exact HammingKernelLite.Coarse01Check7_7
    · exact HammingKernelLite.Coarse01Check7_8
    · exact HammingKernelLite.Coarse01Check7_9
    · exact HammingKernelLite.Coarse01Check7_10
    · exact HammingKernelLite.Coarse01Check7_11

private def Coarse06Spec : EarlyCertificateBox := ⟨HammingKernelLite.Coarse06D,HammingKernelLite.Coarse06L,HammingKernelLite.Coarse06W⟩

private theorem Coarse06_check :
    fastCheckAffine4 Coarse06Spec.D Coarse06Spec.L Coarse06Spec.W multEarlyInteriorDegree multEarlyInteriorCoeff = true := by
  apply fastCheckAffine4_of_slabs
  intro i hi j hj
  rw [← checkAffineSlab4Skip_eq _ _ _ _ _ _ _ hj,
    ← affineKernelLite_check4_eq, degree, coeff]
  change HammingKernelLite.checkAffineSlab4Skip HammingKernelLite.Coarse06D HammingKernelLite.Coarse06L HammingKernelLite.Coarse06W
    HammingKernelLite.affineEarlyDegree HammingKernelLite.multEarlyInteriorCoeff i j = true
  change i ≤ 7 at hi
  change j ≤ 11 at hj
  interval_cases i
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse06Memo0_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse06Check0_0
    · exact HammingKernelLite.Coarse06Check0_1
    · exact HammingKernelLite.Coarse06Check0_2
    · exact HammingKernelLite.Coarse06Check0_3
    · exact HammingKernelLite.Coarse06Check0_4
    · exact HammingKernelLite.Coarse06Check0_5
    · exact HammingKernelLite.Coarse06Check0_6
    · exact HammingKernelLite.Coarse06Check0_7
    · exact HammingKernelLite.Coarse06Check0_8
    · exact HammingKernelLite.Coarse06Check0_9
    · exact HammingKernelLite.Coarse06Check0_10
    · exact HammingKernelLite.Coarse06Check0_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse06Memo1_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse06Check1_0
    · exact HammingKernelLite.Coarse06Check1_1
    · exact HammingKernelLite.Coarse06Check1_2
    · exact HammingKernelLite.Coarse06Check1_3
    · exact HammingKernelLite.Coarse06Check1_4
    · exact HammingKernelLite.Coarse06Check1_5
    · exact HammingKernelLite.Coarse06Check1_6
    · exact HammingKernelLite.Coarse06Check1_7
    · exact HammingKernelLite.Coarse06Check1_8
    · exact HammingKernelLite.Coarse06Check1_9
    · exact HammingKernelLite.Coarse06Check1_10
    · exact HammingKernelLite.Coarse06Check1_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse06Memo2_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse06Check2_0
    · exact HammingKernelLite.Coarse06Check2_1
    · exact HammingKernelLite.Coarse06Check2_2
    · exact HammingKernelLite.Coarse06Check2_3
    · exact HammingKernelLite.Coarse06Check2_4
    · exact HammingKernelLite.Coarse06Check2_5
    · exact HammingKernelLite.Coarse06Check2_6
    · exact HammingKernelLite.Coarse06Check2_7
    · exact HammingKernelLite.Coarse06Check2_8
    · exact HammingKernelLite.Coarse06Check2_9
    · exact HammingKernelLite.Coarse06Check2_10
    · exact HammingKernelLite.Coarse06Check2_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse06Memo3_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse06Check3_0
    · exact HammingKernelLite.Coarse06Check3_1
    · exact HammingKernelLite.Coarse06Check3_2
    · exact HammingKernelLite.Coarse06Check3_3
    · exact HammingKernelLite.Coarse06Check3_4
    · exact HammingKernelLite.Coarse06Check3_5
    · exact HammingKernelLite.Coarse06Check3_6
    · exact HammingKernelLite.Coarse06Check3_7
    · exact HammingKernelLite.Coarse06Check3_8
    · exact HammingKernelLite.Coarse06Check3_9
    · exact HammingKernelLite.Coarse06Check3_10
    · exact HammingKernelLite.Coarse06Check3_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse06Memo4_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse06Check4_0
    · exact HammingKernelLite.Coarse06Check4_1
    · exact HammingKernelLite.Coarse06Check4_2
    · exact HammingKernelLite.Coarse06Check4_3
    · exact HammingKernelLite.Coarse06Check4_4
    · exact HammingKernelLite.Coarse06Check4_5
    · exact HammingKernelLite.Coarse06Check4_6
    · exact HammingKernelLite.Coarse06Check4_7
    · exact HammingKernelLite.Coarse06Check4_8
    · exact HammingKernelLite.Coarse06Check4_9
    · exact HammingKernelLite.Coarse06Check4_10
    · exact HammingKernelLite.Coarse06Check4_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse06Memo5_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse06Check5_0
    · exact HammingKernelLite.Coarse06Check5_1
    · exact HammingKernelLite.Coarse06Check5_2
    · exact HammingKernelLite.Coarse06Check5_3
    · exact HammingKernelLite.Coarse06Check5_4
    · exact HammingKernelLite.Coarse06Check5_5
    · exact HammingKernelLite.Coarse06Check5_6
    · exact HammingKernelLite.Coarse06Check5_7
    · exact HammingKernelLite.Coarse06Check5_8
    · exact HammingKernelLite.Coarse06Check5_9
    · exact HammingKernelLite.Coarse06Check5_10
    · exact HammingKernelLite.Coarse06Check5_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse06Memo6_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse06Check6_0
    · exact HammingKernelLite.Coarse06Check6_1
    · exact HammingKernelLite.Coarse06Check6_2
    · exact HammingKernelLite.Coarse06Check6_3
    · exact HammingKernelLite.Coarse06Check6_4
    · exact HammingKernelLite.Coarse06Check6_5
    · exact HammingKernelLite.Coarse06Check6_6
    · exact HammingKernelLite.Coarse06Check6_7
    · exact HammingKernelLite.Coarse06Check6_8
    · exact HammingKernelLite.Coarse06Check6_9
    · exact HammingKernelLite.Coarse06Check6_10
    · exact HammingKernelLite.Coarse06Check6_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse06Memo7_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse06Check7_0
    · exact HammingKernelLite.Coarse06Check7_1
    · exact HammingKernelLite.Coarse06Check7_2
    · exact HammingKernelLite.Coarse06Check7_3
    · exact HammingKernelLite.Coarse06Check7_4
    · exact HammingKernelLite.Coarse06Check7_5
    · exact HammingKernelLite.Coarse06Check7_6
    · exact HammingKernelLite.Coarse06Check7_7
    · exact HammingKernelLite.Coarse06Check7_8
    · exact HammingKernelLite.Coarse06Check7_9
    · exact HammingKernelLite.Coarse06Check7_10
    · exact HammingKernelLite.Coarse06Check7_11

private def Coarse07Spec : EarlyCertificateBox := ⟨HammingKernelLite.Coarse07D,HammingKernelLite.Coarse07L,HammingKernelLite.Coarse07W⟩

private theorem Coarse07_check :
    fastCheckAffine4 Coarse07Spec.D Coarse07Spec.L Coarse07Spec.W multEarlyInteriorDegree multEarlyInteriorCoeff = true := by
  apply fastCheckAffine4_of_slabs
  intro i hi j hj
  rw [← checkAffineSlab4Skip_eq _ _ _ _ _ _ _ hj,
    ← affineKernelLite_check4_eq, degree, coeff]
  change HammingKernelLite.checkAffineSlab4Skip HammingKernelLite.Coarse07D HammingKernelLite.Coarse07L HammingKernelLite.Coarse07W
    HammingKernelLite.affineEarlyDegree HammingKernelLite.multEarlyInteriorCoeff i j = true
  change i ≤ 7 at hi
  change j ≤ 11 at hj
  interval_cases i
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse07Memo0_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse07Check0_0
    · exact HammingKernelLite.Coarse07Check0_1
    · exact HammingKernelLite.Coarse07Check0_2
    · exact HammingKernelLite.Coarse07Check0_3
    · exact HammingKernelLite.Coarse07Check0_4
    · exact HammingKernelLite.Coarse07Check0_5
    · exact HammingKernelLite.Coarse07Check0_6
    · exact HammingKernelLite.Coarse07Check0_7
    · exact HammingKernelLite.Coarse07Check0_8
    · exact HammingKernelLite.Coarse07Check0_9
    · exact HammingKernelLite.Coarse07Check0_10
    · exact HammingKernelLite.Coarse07Check0_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse07Memo1_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse07Check1_0
    · exact HammingKernelLite.Coarse07Check1_1
    · exact HammingKernelLite.Coarse07Check1_2
    · exact HammingKernelLite.Coarse07Check1_3
    · exact HammingKernelLite.Coarse07Check1_4
    · exact HammingKernelLite.Coarse07Check1_5
    · exact HammingKernelLite.Coarse07Check1_6
    · exact HammingKernelLite.Coarse07Check1_7
    · exact HammingKernelLite.Coarse07Check1_8
    · exact HammingKernelLite.Coarse07Check1_9
    · exact HammingKernelLite.Coarse07Check1_10
    · exact HammingKernelLite.Coarse07Check1_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse07Memo2_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse07Check2_0
    · exact HammingKernelLite.Coarse07Check2_1
    · exact HammingKernelLite.Coarse07Check2_2
    · exact HammingKernelLite.Coarse07Check2_3
    · exact HammingKernelLite.Coarse07Check2_4
    · exact HammingKernelLite.Coarse07Check2_5
    · exact HammingKernelLite.Coarse07Check2_6
    · exact HammingKernelLite.Coarse07Check2_7
    · exact HammingKernelLite.Coarse07Check2_8
    · exact HammingKernelLite.Coarse07Check2_9
    · exact HammingKernelLite.Coarse07Check2_10
    · exact HammingKernelLite.Coarse07Check2_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse07Memo3_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse07Check3_0
    · exact HammingKernelLite.Coarse07Check3_1
    · exact HammingKernelLite.Coarse07Check3_2
    · exact HammingKernelLite.Coarse07Check3_3
    · exact HammingKernelLite.Coarse07Check3_4
    · exact HammingKernelLite.Coarse07Check3_5
    · exact HammingKernelLite.Coarse07Check3_6
    · exact HammingKernelLite.Coarse07Check3_7
    · exact HammingKernelLite.Coarse07Check3_8
    · exact HammingKernelLite.Coarse07Check3_9
    · exact HammingKernelLite.Coarse07Check3_10
    · exact HammingKernelLite.Coarse07Check3_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse07Memo4_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse07Check4_0
    · exact HammingKernelLite.Coarse07Check4_1
    · exact HammingKernelLite.Coarse07Check4_2
    · exact HammingKernelLite.Coarse07Check4_3
    · exact HammingKernelLite.Coarse07Check4_4
    · exact HammingKernelLite.Coarse07Check4_5
    · exact HammingKernelLite.Coarse07Check4_6
    · exact HammingKernelLite.Coarse07Check4_7
    · exact HammingKernelLite.Coarse07Check4_8
    · exact HammingKernelLite.Coarse07Check4_9
    · exact HammingKernelLite.Coarse07Check4_10
    · exact HammingKernelLite.Coarse07Check4_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse07Memo5_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse07Check5_0
    · exact HammingKernelLite.Coarse07Check5_1
    · exact HammingKernelLite.Coarse07Check5_2
    · exact HammingKernelLite.Coarse07Check5_3
    · exact HammingKernelLite.Coarse07Check5_4
    · exact HammingKernelLite.Coarse07Check5_5
    · exact HammingKernelLite.Coarse07Check5_6
    · exact HammingKernelLite.Coarse07Check5_7
    · exact HammingKernelLite.Coarse07Check5_8
    · exact HammingKernelLite.Coarse07Check5_9
    · exact HammingKernelLite.Coarse07Check5_10
    · exact HammingKernelLite.Coarse07Check5_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse07Memo6_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse07Check6_0
    · exact HammingKernelLite.Coarse07Check6_1
    · exact HammingKernelLite.Coarse07Check6_2
    · exact HammingKernelLite.Coarse07Check6_3
    · exact HammingKernelLite.Coarse07Check6_4
    · exact HammingKernelLite.Coarse07Check6_5
    · exact HammingKernelLite.Coarse07Check6_6
    · exact HammingKernelLite.Coarse07Check6_7
    · exact HammingKernelLite.Coarse07Check6_8
    · exact HammingKernelLite.Coarse07Check6_9
    · exact HammingKernelLite.Coarse07Check6_10
    · exact HammingKernelLite.Coarse07Check6_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse07Memo7_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse07Check7_0
    · exact HammingKernelLite.Coarse07Check7_1
    · exact HammingKernelLite.Coarse07Check7_2
    · exact HammingKernelLite.Coarse07Check7_3
    · exact HammingKernelLite.Coarse07Check7_4
    · exact HammingKernelLite.Coarse07Check7_5
    · exact HammingKernelLite.Coarse07Check7_6
    · exact HammingKernelLite.Coarse07Check7_7
    · exact HammingKernelLite.Coarse07Check7_8
    · exact HammingKernelLite.Coarse07Check7_9
    · exact HammingKernelLite.Coarse07Check7_10
    · exact HammingKernelLite.Coarse07Check7_11

private def Coarse08Spec : EarlyCertificateBox := ⟨HammingKernelLite.Coarse08D,HammingKernelLite.Coarse08L,HammingKernelLite.Coarse08W⟩

private theorem Coarse08_check :
    fastCheckAffine4 Coarse08Spec.D Coarse08Spec.L Coarse08Spec.W multEarlyInteriorDegree multEarlyInteriorCoeff = true := by
  apply fastCheckAffine4_of_slabs
  intro i hi j hj
  rw [← checkAffineSlab4Skip_eq _ _ _ _ _ _ _ hj,
    ← affineKernelLite_check4_eq, degree, coeff]
  change HammingKernelLite.checkAffineSlab4Skip HammingKernelLite.Coarse08D HammingKernelLite.Coarse08L HammingKernelLite.Coarse08W
    HammingKernelLite.affineEarlyDegree HammingKernelLite.multEarlyInteriorCoeff i j = true
  change i ≤ 7 at hi
  change j ≤ 11 at hj
  interval_cases i
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse08Memo0_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse08Check0_0
    · exact HammingKernelLite.Coarse08Check0_1
    · exact HammingKernelLite.Coarse08Check0_2
    · exact HammingKernelLite.Coarse08Check0_3
    · exact HammingKernelLite.Coarse08Check0_4
    · exact HammingKernelLite.Coarse08Check0_5
    · exact HammingKernelLite.Coarse08Check0_6
    · exact HammingKernelLite.Coarse08Check0_7
    · exact HammingKernelLite.Coarse08Check0_8
    · exact HammingKernelLite.Coarse08Check0_9
    · exact HammingKernelLite.Coarse08Check0_10
    · exact HammingKernelLite.Coarse08Check0_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse08Memo1_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse08Check1_0
    · exact HammingKernelLite.Coarse08Check1_1
    · exact HammingKernelLite.Coarse08Check1_2
    · exact HammingKernelLite.Coarse08Check1_3
    · exact HammingKernelLite.Coarse08Check1_4
    · exact HammingKernelLite.Coarse08Check1_5
    · exact HammingKernelLite.Coarse08Check1_6
    · exact HammingKernelLite.Coarse08Check1_7
    · exact HammingKernelLite.Coarse08Check1_8
    · exact HammingKernelLite.Coarse08Check1_9
    · exact HammingKernelLite.Coarse08Check1_10
    · exact HammingKernelLite.Coarse08Check1_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse08Memo2_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse08Check2_0
    · exact HammingKernelLite.Coarse08Check2_1
    · exact HammingKernelLite.Coarse08Check2_2
    · exact HammingKernelLite.Coarse08Check2_3
    · exact HammingKernelLite.Coarse08Check2_4
    · exact HammingKernelLite.Coarse08Check2_5
    · exact HammingKernelLite.Coarse08Check2_6
    · exact HammingKernelLite.Coarse08Check2_7
    · exact HammingKernelLite.Coarse08Check2_8
    · exact HammingKernelLite.Coarse08Check2_9
    · exact HammingKernelLite.Coarse08Check2_10
    · exact HammingKernelLite.Coarse08Check2_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse08Memo3_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse08Check3_0
    · exact HammingKernelLite.Coarse08Check3_1
    · exact HammingKernelLite.Coarse08Check3_2
    · exact HammingKernelLite.Coarse08Check3_3
    · exact HammingKernelLite.Coarse08Check3_4
    · exact HammingKernelLite.Coarse08Check3_5
    · exact HammingKernelLite.Coarse08Check3_6
    · exact HammingKernelLite.Coarse08Check3_7
    · exact HammingKernelLite.Coarse08Check3_8
    · exact HammingKernelLite.Coarse08Check3_9
    · exact HammingKernelLite.Coarse08Check3_10
    · exact HammingKernelLite.Coarse08Check3_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse08Memo4_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse08Check4_0
    · exact HammingKernelLite.Coarse08Check4_1
    · exact HammingKernelLite.Coarse08Check4_2
    · exact HammingKernelLite.Coarse08Check4_3
    · exact HammingKernelLite.Coarse08Check4_4
    · exact HammingKernelLite.Coarse08Check4_5
    · exact HammingKernelLite.Coarse08Check4_6
    · exact HammingKernelLite.Coarse08Check4_7
    · exact HammingKernelLite.Coarse08Check4_8
    · exact HammingKernelLite.Coarse08Check4_9
    · exact HammingKernelLite.Coarse08Check4_10
    · exact HammingKernelLite.Coarse08Check4_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse08Memo5_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse08Check5_0
    · exact HammingKernelLite.Coarse08Check5_1
    · exact HammingKernelLite.Coarse08Check5_2
    · exact HammingKernelLite.Coarse08Check5_3
    · exact HammingKernelLite.Coarse08Check5_4
    · exact HammingKernelLite.Coarse08Check5_5
    · exact HammingKernelLite.Coarse08Check5_6
    · exact HammingKernelLite.Coarse08Check5_7
    · exact HammingKernelLite.Coarse08Check5_8
    · exact HammingKernelLite.Coarse08Check5_9
    · exact HammingKernelLite.Coarse08Check5_10
    · exact HammingKernelLite.Coarse08Check5_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse08Memo6_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse08Check6_0
    · exact HammingKernelLite.Coarse08Check6_1
    · exact HammingKernelLite.Coarse08Check6_2
    · exact HammingKernelLite.Coarse08Check6_3
    · exact HammingKernelLite.Coarse08Check6_4
    · exact HammingKernelLite.Coarse08Check6_5
    · exact HammingKernelLite.Coarse08Check6_6
    · exact HammingKernelLite.Coarse08Check6_7
    · exact HammingKernelLite.Coarse08Check6_8
    · exact HammingKernelLite.Coarse08Check6_9
    · exact HammingKernelLite.Coarse08Check6_10
    · exact HammingKernelLite.Coarse08Check6_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse08Memo7_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse08Check7_0
    · exact HammingKernelLite.Coarse08Check7_1
    · exact HammingKernelLite.Coarse08Check7_2
    · exact HammingKernelLite.Coarse08Check7_3
    · exact HammingKernelLite.Coarse08Check7_4
    · exact HammingKernelLite.Coarse08Check7_5
    · exact HammingKernelLite.Coarse08Check7_6
    · exact HammingKernelLite.Coarse08Check7_7
    · exact HammingKernelLite.Coarse08Check7_8
    · exact HammingKernelLite.Coarse08Check7_9
    · exact HammingKernelLite.Coarse08Check7_10
    · exact HammingKernelLite.Coarse08Check7_11

private def Coarse13Spec : EarlyCertificateBox := ⟨HammingKernelLite.Coarse13D,HammingKernelLite.Coarse13L,HammingKernelLite.Coarse13W⟩

private theorem Coarse13_check :
    fastCheckAffine4 Coarse13Spec.D Coarse13Spec.L Coarse13Spec.W multEarlyInteriorDegree multEarlyInteriorCoeff = true := by
  apply fastCheckAffine4_of_slabs
  intro i hi j hj
  rw [← checkAffineSlab4Skip_eq _ _ _ _ _ _ _ hj,
    ← affineKernelLite_check4_eq, degree, coeff]
  change HammingKernelLite.checkAffineSlab4Skip HammingKernelLite.Coarse13D HammingKernelLite.Coarse13L HammingKernelLite.Coarse13W
    HammingKernelLite.affineEarlyDegree HammingKernelLite.multEarlyInteriorCoeff i j = true
  change i ≤ 7 at hi
  change j ≤ 11 at hj
  interval_cases i
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse13Memo0_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse13Check0_0
    · exact HammingKernelLite.Coarse13Check0_1
    · exact HammingKernelLite.Coarse13Check0_2
    · exact HammingKernelLite.Coarse13Check0_3
    · exact HammingKernelLite.Coarse13Check0_4
    · exact HammingKernelLite.Coarse13Check0_5
    · exact HammingKernelLite.Coarse13Check0_6
    · exact HammingKernelLite.Coarse13Check0_7
    · exact HammingKernelLite.Coarse13Check0_8
    · exact HammingKernelLite.Coarse13Check0_9
    · exact HammingKernelLite.Coarse13Check0_10
    · exact HammingKernelLite.Coarse13Check0_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse13Memo1_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse13Check1_0
    · exact HammingKernelLite.Coarse13Check1_1
    · exact HammingKernelLite.Coarse13Check1_2
    · exact HammingKernelLite.Coarse13Check1_3
    · exact HammingKernelLite.Coarse13Check1_4
    · exact HammingKernelLite.Coarse13Check1_5
    · exact HammingKernelLite.Coarse13Check1_6
    · exact HammingKernelLite.Coarse13Check1_7
    · exact HammingKernelLite.Coarse13Check1_8
    · exact HammingKernelLite.Coarse13Check1_9
    · exact HammingKernelLite.Coarse13Check1_10
    · exact HammingKernelLite.Coarse13Check1_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse13Memo2_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse13Check2_0
    · exact HammingKernelLite.Coarse13Check2_1
    · exact HammingKernelLite.Coarse13Check2_2
    · exact HammingKernelLite.Coarse13Check2_3
    · exact HammingKernelLite.Coarse13Check2_4
    · exact HammingKernelLite.Coarse13Check2_5
    · exact HammingKernelLite.Coarse13Check2_6
    · exact HammingKernelLite.Coarse13Check2_7
    · exact HammingKernelLite.Coarse13Check2_8
    · exact HammingKernelLite.Coarse13Check2_9
    · exact HammingKernelLite.Coarse13Check2_10
    · exact HammingKernelLite.Coarse13Check2_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse13Memo3_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse13Check3_0
    · exact HammingKernelLite.Coarse13Check3_1
    · exact HammingKernelLite.Coarse13Check3_2
    · exact HammingKernelLite.Coarse13Check3_3
    · exact HammingKernelLite.Coarse13Check3_4
    · exact HammingKernelLite.Coarse13Check3_5
    · exact HammingKernelLite.Coarse13Check3_6
    · exact HammingKernelLite.Coarse13Check3_7
    · exact HammingKernelLite.Coarse13Check3_8
    · exact HammingKernelLite.Coarse13Check3_9
    · exact HammingKernelLite.Coarse13Check3_10
    · exact HammingKernelLite.Coarse13Check3_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse13Memo4_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse13Check4_0
    · exact HammingKernelLite.Coarse13Check4_1
    · exact HammingKernelLite.Coarse13Check4_2
    · exact HammingKernelLite.Coarse13Check4_3
    · exact HammingKernelLite.Coarse13Check4_4
    · exact HammingKernelLite.Coarse13Check4_5
    · exact HammingKernelLite.Coarse13Check4_6
    · exact HammingKernelLite.Coarse13Check4_7
    · exact HammingKernelLite.Coarse13Check4_8
    · exact HammingKernelLite.Coarse13Check4_9
    · exact HammingKernelLite.Coarse13Check4_10
    · exact HammingKernelLite.Coarse13Check4_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse13Memo5_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse13Check5_0
    · exact HammingKernelLite.Coarse13Check5_1
    · exact HammingKernelLite.Coarse13Check5_2
    · exact HammingKernelLite.Coarse13Check5_3
    · exact HammingKernelLite.Coarse13Check5_4
    · exact HammingKernelLite.Coarse13Check5_5
    · exact HammingKernelLite.Coarse13Check5_6
    · exact HammingKernelLite.Coarse13Check5_7
    · exact HammingKernelLite.Coarse13Check5_8
    · exact HammingKernelLite.Coarse13Check5_9
    · exact HammingKernelLite.Coarse13Check5_10
    · exact HammingKernelLite.Coarse13Check5_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse13Memo6_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse13Check6_0
    · exact HammingKernelLite.Coarse13Check6_1
    · exact HammingKernelLite.Coarse13Check6_2
    · exact HammingKernelLite.Coarse13Check6_3
    · exact HammingKernelLite.Coarse13Check6_4
    · exact HammingKernelLite.Coarse13Check6_5
    · exact HammingKernelLite.Coarse13Check6_6
    · exact HammingKernelLite.Coarse13Check6_7
    · exact HammingKernelLite.Coarse13Check6_8
    · exact HammingKernelLite.Coarse13Check6_9
    · exact HammingKernelLite.Coarse13Check6_10
    · exact HammingKernelLite.Coarse13Check6_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse13Memo7_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse13Check7_0
    · exact HammingKernelLite.Coarse13Check7_1
    · exact HammingKernelLite.Coarse13Check7_2
    · exact HammingKernelLite.Coarse13Check7_3
    · exact HammingKernelLite.Coarse13Check7_4
    · exact HammingKernelLite.Coarse13Check7_5
    · exact HammingKernelLite.Coarse13Check7_6
    · exact HammingKernelLite.Coarse13Check7_7
    · exact HammingKernelLite.Coarse13Check7_8
    · exact HammingKernelLite.Coarse13Check7_9
    · exact HammingKernelLite.Coarse13Check7_10
    · exact HammingKernelLite.Coarse13Check7_11

private def Coarse31Spec : EarlyCertificateBox := ⟨HammingKernelLite.Coarse31D,HammingKernelLite.Coarse31L,HammingKernelLite.Coarse31W⟩

private theorem Coarse31_check :
    fastCheckAffine4 Coarse31Spec.D Coarse31Spec.L Coarse31Spec.W multEarlyInteriorDegree multEarlyInteriorCoeff = true := by
  apply fastCheckAffine4_of_slabs
  intro i hi j hj
  rw [← checkAffineSlab4Skip_eq _ _ _ _ _ _ _ hj,
    ← affineKernelLite_check4_eq, degree, coeff]
  change HammingKernelLite.checkAffineSlab4Skip HammingKernelLite.Coarse31D HammingKernelLite.Coarse31L HammingKernelLite.Coarse31W
    HammingKernelLite.affineEarlyDegree HammingKernelLite.multEarlyInteriorCoeff i j = true
  change i ≤ 7 at hi
  change j ≤ 11 at hj
  interval_cases i
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse31Memo0_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse31Check0_0
    · exact HammingKernelLite.Coarse31Check0_1
    · exact HammingKernelLite.Coarse31Check0_2
    · exact HammingKernelLite.Coarse31Check0_3
    · exact HammingKernelLite.Coarse31Check0_4
    · exact HammingKernelLite.Coarse31Check0_5
    · exact HammingKernelLite.Coarse31Check0_6
    · exact HammingKernelLite.Coarse31Check0_7
    · exact HammingKernelLite.Coarse31Check0_8
    · exact HammingKernelLite.Coarse31Check0_9
    · exact HammingKernelLite.Coarse31Check0_10
    · exact HammingKernelLite.Coarse31Check0_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse31Memo1_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse31Check1_0
    · exact HammingKernelLite.Coarse31Check1_1
    · exact HammingKernelLite.Coarse31Check1_2
    · exact HammingKernelLite.Coarse31Check1_3
    · exact HammingKernelLite.Coarse31Check1_4
    · exact HammingKernelLite.Coarse31Check1_5
    · exact HammingKernelLite.Coarse31Check1_6
    · exact HammingKernelLite.Coarse31Check1_7
    · exact HammingKernelLite.Coarse31Check1_8
    · exact HammingKernelLite.Coarse31Check1_9
    · exact HammingKernelLite.Coarse31Check1_10
    · exact HammingKernelLite.Coarse31Check1_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse31Memo2_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse31Check2_0
    · exact HammingKernelLite.Coarse31Check2_1
    · exact HammingKernelLite.Coarse31Check2_2
    · exact HammingKernelLite.Coarse31Check2_3
    · exact HammingKernelLite.Coarse31Check2_4
    · exact HammingKernelLite.Coarse31Check2_5
    · exact HammingKernelLite.Coarse31Check2_6
    · exact HammingKernelLite.Coarse31Check2_7
    · exact HammingKernelLite.Coarse31Check2_8
    · exact HammingKernelLite.Coarse31Check2_9
    · exact HammingKernelLite.Coarse31Check2_10
    · exact HammingKernelLite.Coarse31Check2_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse31Memo3_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse31Check3_0
    · exact HammingKernelLite.Coarse31Check3_1
    · exact HammingKernelLite.Coarse31Check3_2
    · exact HammingKernelLite.Coarse31Check3_3
    · exact HammingKernelLite.Coarse31Check3_4
    · exact HammingKernelLite.Coarse31Check3_5
    · exact HammingKernelLite.Coarse31Check3_6
    · exact HammingKernelLite.Coarse31Check3_7
    · exact HammingKernelLite.Coarse31Check3_8
    · exact HammingKernelLite.Coarse31Check3_9
    · exact HammingKernelLite.Coarse31Check3_10
    · exact HammingKernelLite.Coarse31Check3_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse31Memo4_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse31Check4_0
    · exact HammingKernelLite.Coarse31Check4_1
    · exact HammingKernelLite.Coarse31Check4_2
    · exact HammingKernelLite.Coarse31Check4_3
    · exact HammingKernelLite.Coarse31Check4_4
    · exact HammingKernelLite.Coarse31Check4_5
    · exact HammingKernelLite.Coarse31Check4_6
    · exact HammingKernelLite.Coarse31Check4_7
    · exact HammingKernelLite.Coarse31Check4_8
    · exact HammingKernelLite.Coarse31Check4_9
    · exact HammingKernelLite.Coarse31Check4_10
    · exact HammingKernelLite.Coarse31Check4_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse31Memo5_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse31Check5_0
    · exact HammingKernelLite.Coarse31Check5_1
    · exact HammingKernelLite.Coarse31Check5_2
    · exact HammingKernelLite.Coarse31Check5_3
    · exact HammingKernelLite.Coarse31Check5_4
    · exact HammingKernelLite.Coarse31Check5_5
    · exact HammingKernelLite.Coarse31Check5_6
    · exact HammingKernelLite.Coarse31Check5_7
    · exact HammingKernelLite.Coarse31Check5_8
    · exact HammingKernelLite.Coarse31Check5_9
    · exact HammingKernelLite.Coarse31Check5_10
    · exact HammingKernelLite.Coarse31Check5_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse31Memo6_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse31Check6_0
    · exact HammingKernelLite.Coarse31Check6_1
    · exact HammingKernelLite.Coarse31Check6_2
    · exact HammingKernelLite.Coarse31Check6_3
    · exact HammingKernelLite.Coarse31Check6_4
    · exact HammingKernelLite.Coarse31Check6_5
    · exact HammingKernelLite.Coarse31Check6_6
    · exact HammingKernelLite.Coarse31Check6_7
    · exact HammingKernelLite.Coarse31Check6_8
    · exact HammingKernelLite.Coarse31Check6_9
    · exact HammingKernelLite.Coarse31Check6_10
    · exact HammingKernelLite.Coarse31Check6_11
  · rw [← affineKernelLite_memo_check4_eq _ _ _ _ _ _ _ hj _ HammingKernelLite.Coarse31Memo7_exact]
    interval_cases j
    · exact HammingKernelLite.Coarse31Check7_0
    · exact HammingKernelLite.Coarse31Check7_1
    · exact HammingKernelLite.Coarse31Check7_2
    · exact HammingKernelLite.Coarse31Check7_3
    · exact HammingKernelLite.Coarse31Check7_4
    · exact HammingKernelLite.Coarse31Check7_5
    · exact HammingKernelLite.Coarse31Check7_6
    · exact HammingKernelLite.Coarse31Check7_7
    · exact HammingKernelLite.Coarse31Check7_8
    · exact HammingKernelLite.Coarse31Check7_9
    · exact HammingKernelLite.Coarse31Check7_10
    · exact HammingKernelLite.Coarse31Check7_11

theorem multEarlyInterior_controls_nonneg : multEarlyInteriorControlOK := by
  intro b hb
  change b ∈ multEarlyInteriorBoxes at hb
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hb
  have hiB : i < multEarlyInteriorBoxes.length := by
    by_contra hn
    rw [List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hn)] at hi
    contradiction
  change i < 36 at hiB
  have hg : (multEarlyInteriorBoxes[i]?.getD (fun _ => 1, fun _ => 0)) = b := by
    simp only [hi,Option.getD_some]
  rw [← hg]
  interval_cases i
  · exact ⟨Coarse00Spec, by intro j; fin_cases j <;> decide +kernel, Coarse00_check⟩
  · exact ⟨Coarse01Spec, by intro j; fin_cases j <;> decide +kernel, Coarse01_check⟩
  · exact ⟨Coarse01Spec, by intro j; fin_cases j <;> decide +kernel, Coarse01_check⟩
  · exact ⟨Coarse01Spec, by intro j; fin_cases j <;> decide +kernel, Coarse01_check⟩
  · exact ⟨Coarse01Spec, by intro j; fin_cases j <;> decide +kernel, Coarse01_check⟩
  · exact ⟨Coarse05Spec, by intro j; fin_cases j <;> decide +kernel, Coarse05_check⟩
  · exact ⟨Coarse06Spec, by intro j; fin_cases j <;> decide +kernel, Coarse06_check⟩
  · exact ⟨Coarse07Spec, by intro j; fin_cases j <;> decide +kernel, Coarse07_check⟩
  · exact ⟨Coarse08Spec, by intro j; fin_cases j <;> decide +kernel, Coarse08_check⟩
  · exact ⟨Coarse07Spec, by intro j; fin_cases j <;> decide +kernel, Coarse07_check⟩
  · exact ⟨Coarse07Spec, by intro j; fin_cases j <;> decide +kernel, Coarse07_check⟩
  · exact ⟨Coarse07Spec, by intro j; fin_cases j <;> decide +kernel, Coarse07_check⟩
  · exact ⟨Coarse07Spec, by intro j; fin_cases j <;> decide +kernel, Coarse07_check⟩
  · exact ⟨Coarse13Spec, by intro j; fin_cases j <;> decide +kernel, Coarse13_check⟩
  · exact ⟨Coarse13Spec, by intro j; fin_cases j <;> decide +kernel, Coarse13_check⟩
  · exact ⟨Coarse13Spec, by intro j; fin_cases j <;> decide +kernel, Coarse13_check⟩
  · exact ⟨Coarse13Spec, by intro j; fin_cases j <;> decide +kernel, Coarse13_check⟩
  · exact ⟨Coarse06Spec, by intro j; fin_cases j <;> decide +kernel, Coarse06_check⟩
  · exact ⟨Coarse07Spec, by intro j; fin_cases j <;> decide +kernel, Coarse07_check⟩
  · exact ⟨Coarse19Spec, by intro j; fin_cases j <;> decide +kernel, Coarse19_check⟩
  · exact ⟨Coarse08Spec, by intro j; fin_cases j <;> decide +kernel, Coarse08_check⟩
  · exact ⟨Coarse07Spec, by intro j; fin_cases j <;> decide +kernel, Coarse07_check⟩
  · exact ⟨Coarse07Spec, by intro j; fin_cases j <;> decide +kernel, Coarse07_check⟩
  · exact ⟨Coarse07Spec, by intro j; fin_cases j <;> decide +kernel, Coarse07_check⟩
  · exact ⟨Coarse07Spec, by intro j; fin_cases j <;> decide +kernel, Coarse07_check⟩
  · exact ⟨Coarse08Spec, by intro j; fin_cases j <;> decide +kernel, Coarse08_check⟩
  · exact ⟨Coarse08Spec, by intro j; fin_cases j <;> decide +kernel, Coarse08_check⟩
  · exact ⟨Coarse08Spec, by intro j; fin_cases j <;> decide +kernel, Coarse08_check⟩
  · exact ⟨Coarse08Spec, by intro j; fin_cases j <;> decide +kernel, Coarse08_check⟩
  · exact ⟨Coarse07Spec, by intro j; fin_cases j <;> decide +kernel, Coarse07_check⟩
  · exact ⟨Coarse07Spec, by intro j; fin_cases j <;> decide +kernel, Coarse07_check⟩
  · exact ⟨Coarse31Spec, by intro j; fin_cases j <;> decide +kernel, Coarse31_check⟩
  · exact ⟨Coarse31Spec, by intro j; fin_cases j <;> decide +kernel, Coarse31_check⟩
  · exact ⟨Coarse08Spec, by intro j; fin_cases j <;> decide +kernel, Coarse08_check⟩
  · exact ⟨Coarse08Spec, by intro j; fin_cases j <;> decide +kernel, Coarse08_check⟩
  · exact ⟨Coarse35Spec, by intro j; fin_cases j <;> decide +kernel, Coarse35_check⟩

#print axioms multEarlyInterior_controls_nonneg
end QuantumFormalizations.HammingBound

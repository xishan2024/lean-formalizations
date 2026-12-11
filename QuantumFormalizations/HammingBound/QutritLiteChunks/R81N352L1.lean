module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R81N351L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR81N352L1 : HammingKernelLiteWindow.rowBlock 81 352 1 = true := by
  decide +kernel

#print axioms checkedLiteR81N352L1

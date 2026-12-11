module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R188N835L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR189N801L2 : HammingKernelLiteWindow.rowBlock 189 801 2 = true := by
  decide +kernel

#print axioms checkedLiteR189N801L2

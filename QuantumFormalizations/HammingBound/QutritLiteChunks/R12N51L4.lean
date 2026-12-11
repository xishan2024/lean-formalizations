module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R11N47L3
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR12N51L4 : HammingKernelLiteWindow.rowBlock 12 51 4 = true := by
  decide +kernel

#print axioms checkedLiteR12N51L4

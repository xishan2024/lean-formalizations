module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R17N73L4
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR18N77L4 : HammingKernelLiteWindow.rowBlock 18 77 4 = true := by
  decide +kernel

#print axioms checkedLiteR18N77L4

module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R174N741L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR174N743L2 : HammingKernelLiteWindow.rowBlock 174 743 2 = true := by
  decide +kernel

#print axioms checkedLiteR174N743L2

module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R206N893L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR206N895L2 : HammingKernelLiteWindow.rowBlock 206 895 2 = true := by
  decide +kernel

#print axioms checkedLiteR206N895L2

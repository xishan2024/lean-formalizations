module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R199N867L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR199N869L2 : HammingKernelLiteWindow.rowBlock 199 869 2 = true := by
  decide +kernel

#print axioms checkedLiteR199N869L2

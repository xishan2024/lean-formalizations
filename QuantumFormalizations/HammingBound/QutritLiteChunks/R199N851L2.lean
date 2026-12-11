module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R199N849L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR199N851L2 : HammingKernelLiteWindow.rowBlock 199 851 2 = true := by
  decide +kernel

#print axioms checkedLiteR199N851L2

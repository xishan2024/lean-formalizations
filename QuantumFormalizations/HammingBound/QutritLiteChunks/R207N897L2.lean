module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R207N895L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR207N897L2 : HammingKernelLiteWindow.rowBlock 207 897 2 = true := by
  decide +kernel

#print axioms checkedLiteR207N897L2

module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R205N895L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR205N897L2 : HammingKernelLiteWindow.rowBlock 205 897 2 = true := by
  decide +kernel

#print axioms checkedLiteR205N897L2

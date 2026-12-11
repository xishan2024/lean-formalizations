module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R170N727L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR170N729L2 : HammingKernelLiteWindow.rowBlock 170 729 2 = true := by
  decide +kernel

#print axioms checkedLiteR170N729L2

module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R56N240L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR56N242L2 : HammingKernelLiteWindow.rowBlock 56 242 2 = true := by
  decide +kernel

#print axioms checkedLiteR56N242L2

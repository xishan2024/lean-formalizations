module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R166N736L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR166N738L1 : HammingKernelLiteWindow.rowBlock 166 738 1 = true := by
  decide +kernel

#print axioms checkedLiteR166N738L1

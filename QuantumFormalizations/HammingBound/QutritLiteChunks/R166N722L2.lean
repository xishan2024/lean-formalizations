module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R166N720L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR166N722L2 : HammingKernelLiteWindow.rowBlock 166 722 2 = true := by
  decide +kernel

#print axioms checkedLiteR166N722L2

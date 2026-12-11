module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R169N718L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR169N720L2 : HammingKernelLiteWindow.rowBlock 169 720 2 = true := by
  decide +kernel

#print axioms checkedLiteR169N720L2

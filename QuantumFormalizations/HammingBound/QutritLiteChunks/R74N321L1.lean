module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R74N320L1
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR74N321L1 : HammingKernelLiteWindow.rowBlock 74 321 1 = true := by
  decide +kernel

#print axioms checkedLiteR74N321L1

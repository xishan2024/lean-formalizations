module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R204N893L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR204N895L2 : HammingKernelLiteWindow.rowBlock 204 895 2 = true := by
  decide +kernel

#print axioms checkedLiteR204N895L2

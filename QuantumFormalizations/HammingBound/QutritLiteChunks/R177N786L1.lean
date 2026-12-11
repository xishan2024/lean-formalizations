module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R177N784L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR177N786L1 : HammingKernelLiteWindow.rowBlock 177 786 1 = true := by
  decide +kernel

#print axioms checkedLiteR177N786L1

module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R220N972L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR220N974L2 : HammingKernelLiteWindow.rowBlock 220 974 2 = true := by
  decide +kernel

#print axioms checkedLiteR220N974L2

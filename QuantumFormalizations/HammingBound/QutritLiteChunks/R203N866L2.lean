module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R203N864L2
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR203N866L2 : HammingKernelLiteWindow.rowBlock 203 866 2 = true := by
  decide +kernel

#print axioms checkedLiteR203N866L2

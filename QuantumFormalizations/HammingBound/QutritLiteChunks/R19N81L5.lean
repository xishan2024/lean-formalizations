module

import QuantumFormalizations.HammingBound.QutritLiteChunks.R18N77L4
public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR19N81L5 : HammingKernelLiteWindow.rowBlock 19 81 5 = true := by
  decide +kernel

#print axioms checkedLiteR19N81L5

module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR74N315L1 : HammingKernelLiteWindow.rowBlock 74 315 1 = true := by
  decide +kernel

#print axioms checkedLiteR74N315L1

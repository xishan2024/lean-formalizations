module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR49N218L1 : HammingKernelLiteWindow.rowBlock 49 218 1 = true := by
  decide +kernel

#print axioms checkedLiteR49N218L1

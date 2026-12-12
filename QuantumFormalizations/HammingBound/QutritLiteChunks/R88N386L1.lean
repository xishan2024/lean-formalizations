module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR88N386L1 : HammingKernelLiteWindow.rowBlock 88 386 1 = true := by
  decide +kernel

#print axioms checkedLiteR88N386L1

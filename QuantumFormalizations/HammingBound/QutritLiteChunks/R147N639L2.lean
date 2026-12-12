module

public import QuantumFormalizations.HammingBound.KernelLiteWindow

@[expose] public section

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem checkedLiteR147N639L2 : HammingKernelLiteWindow.rowBlock 147 639 2 = true := by
  decide +kernel

#print axioms checkedLiteR147N639L2

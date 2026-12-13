module

public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeom0

@[expose] public section

namespace HammingKernelLite

def Coarse00D : Fin 4 → Nat := Fin.cases 1 (vec3 2 2 1)

def Coarse00L : Fin 4 → Nat := Fin.cases 0 (vec3 0 0 0)

def Coarse00W : Fin 4 → Nat := Fin.cases 1 (vec3 1 1 1)

def Coarse01D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 8)

def Coarse01L : Fin 4 → Nat := Fin.cases 0 (vec3 0 4 0)

def Coarse01W : Fin 4 → Nat := Fin.cases 1 (vec3 1 1 7)

def Coarse05D : Fin 4 → Nat := Fin.cases 8 (vec3 16 8 8)

def Coarse05L : Fin 4 → Nat := Fin.cases 0 (vec3 0 4 7)

def Coarse05W : Fin 4 → Nat := Fin.cases 1 (vec3 1 1 1)

def Coarse06D : Fin 4 → Nat := Fin.cases 8 (vec3 16 16 8)

def Coarse06L : Fin 4 → Nat := Fin.cases 0 (vec3 1 8 7)

def Coarse06W : Fin 4 → Nat := Fin.cases 1 (vec3 2 1 1)

def Coarse07D : Fin 4 → Nat := Fin.cases 2 (vec3 4 16 1)

def Coarse07L : Fin 4 → Nat := Fin.cases 0 (vec3 0 9 0)

def Coarse07W : Fin 4 → Nat := Fin.cases 1 (vec3 1 7 1)

def Coarse08D : Fin 4 → Nat := Fin.cases 8 (vec3 2 2 1)

def Coarse08L : Fin 4 → Nat := Fin.cases 1 (vec3 0 1 0)

def Coarse08W : Fin 4 → Nat := Fin.cases 7 (vec3 1 1 1)

def Coarse13D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 8)

def Coarse13L : Fin 4 → Nat := Fin.cases 0 (vec3 1 4 0)

def Coarse13W : Fin 4 → Nat := Fin.cases 1 (vec3 1 1 7)

def Coarse19D : Fin 4 → Nat := Fin.cases 8 (vec3 16 8 8)

def Coarse19L : Fin 4 → Nat := Fin.cases 0 (vec3 3 4 7)

def Coarse19W : Fin 4 → Nat := Fin.cases 1 (vec3 1 1 1)

def Coarse31D : Fin 4 → Nat := Fin.cases 2 (vec3 4 2 1)

def Coarse31L : Fin 4 → Nat := Fin.cases 0 (vec3 1 1 0)

def Coarse31W : Fin 4 → Nat := Fin.cases 1 (vec3 1 1 1)

def Coarse35D : Fin 4 → Nat := Fin.cases 1 (vec3 2 1 1)

def Coarse35L : Fin 4 → Nat := Fin.cases 0 (vec3 1 0 0)

def Coarse35W : Fin 4 → Nat := Fin.cases 1 (vec3 1 1 1)

end HammingKernelLite

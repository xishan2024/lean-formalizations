module

public import QuantumFormalizations.HammingBound.AffineKernelLiteEarlyGeom0

@[expose] public section
namespace HammingKernelLite

def earlyBox00D : Fin 4 → Nat := Fin.cases 1 (vec3 2 2 1)
def earlyBox00L : Fin 4 → Nat := Fin.cases 0 (vec3 0 0 0)

def earlyBox01D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 4)
def earlyBox01L : Fin 4 → Nat := Fin.cases 0 (vec3 0 4 0)

def earlyBox02D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 4)
def earlyBox02L : Fin 4 → Nat := Fin.cases 0 (vec3 0 4 1)

def earlyBox03D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 4)
def earlyBox03L : Fin 4 → Nat := Fin.cases 0 (vec3 0 4 2)

def earlyBox04D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 8)
def earlyBox04L : Fin 4 → Nat := Fin.cases 0 (vec3 0 4 6)

def earlyBox05D : Fin 4 → Nat := Fin.cases 8 (vec3 16 8 8)
def earlyBox05L : Fin 4 → Nat := Fin.cases 0 (vec3 0 4 7)

def earlyBox06D : Fin 4 → Nat := Fin.cases 8 (vec3 16 16 8)
def earlyBox06L : Fin 4 → Nat := Fin.cases 0 (vec3 1 8 7)

def earlyBox07D : Fin 4 → Nat := Fin.cases 8 (vec3 16 16 8)
def earlyBox07L : Fin 4 → Nat := Fin.cases 0 (vec3 1 9 7)

def earlyBox08D : Fin 4 → Nat := Fin.cases 8 (vec3 8 8 8)
def earlyBox08L : Fin 4 → Nat := Fin.cases 1 (vec3 0 4 7)

def earlyBox09D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 4)
def earlyBox09L : Fin 4 → Nat := Fin.cases 0 (vec3 0 5 0)

def earlyBox10D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 4)
def earlyBox10L : Fin 4 → Nat := Fin.cases 0 (vec3 0 5 1)

def earlyBox11D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 4)
def earlyBox11L : Fin 4 → Nat := Fin.cases 0 (vec3 0 5 2)

def earlyBox12D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 4)
def earlyBox12L : Fin 4 → Nat := Fin.cases 0 (vec3 0 5 3)

def earlyBox13D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 4)
def earlyBox13L : Fin 4 → Nat := Fin.cases 0 (vec3 1 4 0)

def earlyBox14D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 4)
def earlyBox14L : Fin 4 → Nat := Fin.cases 0 (vec3 1 4 1)

def earlyBox15D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 4)
def earlyBox15L : Fin 4 → Nat := Fin.cases 0 (vec3 1 4 2)

def earlyBox16D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 8)
def earlyBox16L : Fin 4 → Nat := Fin.cases 0 (vec3 1 4 6)

def earlyBox17D : Fin 4 → Nat := Fin.cases 8 (vec3 16 16 8)
def earlyBox17L : Fin 4 → Nat := Fin.cases 0 (vec3 2 8 7)

def earlyBox18D : Fin 4 → Nat := Fin.cases 8 (vec3 16 16 8)
def earlyBox18L : Fin 4 → Nat := Fin.cases 0 (vec3 2 9 7)

def earlyBox19D : Fin 4 → Nat := Fin.cases 8 (vec3 16 8 8)
def earlyBox19L : Fin 4 → Nat := Fin.cases 0 (vec3 3 4 7)

def earlyBox20D : Fin 4 → Nat := Fin.cases 8 (vec3 8 8 8)
def earlyBox20L : Fin 4 → Nat := Fin.cases 1 (vec3 1 4 7)

def earlyBox21D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 4)
def earlyBox21L : Fin 4 → Nat := Fin.cases 0 (vec3 1 5 0)

def earlyBox22D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 4)
def earlyBox22L : Fin 4 → Nat := Fin.cases 0 (vec3 1 5 1)

def earlyBox23D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 4)
def earlyBox23L : Fin 4 → Nat := Fin.cases 0 (vec3 1 5 2)

def earlyBox24D : Fin 4 → Nat := Fin.cases 4 (vec3 8 8 4)
def earlyBox24L : Fin 4 → Nat := Fin.cases 0 (vec3 1 5 3)

def earlyBox25D : Fin 4 → Nat := Fin.cases 4 (vec3 4 4 4)
def earlyBox25L : Fin 4 → Nat := Fin.cases 1 (vec3 0 2 0)

def earlyBox26D : Fin 4 → Nat := Fin.cases 4 (vec3 4 4 4)
def earlyBox26L : Fin 4 → Nat := Fin.cases 1 (vec3 0 2 1)

def earlyBox27D : Fin 4 → Nat := Fin.cases 4 (vec3 4 4 4)
def earlyBox27L : Fin 4 → Nat := Fin.cases 1 (vec3 0 2 2)

def earlyBox28D : Fin 4 → Nat := Fin.cases 4 (vec3 4 4 4)
def earlyBox28L : Fin 4 → Nat := Fin.cases 1 (vec3 0 2 3)

def earlyBox29D : Fin 4 → Nat := Fin.cases 2 (vec3 4 4 2)
def earlyBox29L : Fin 4 → Nat := Fin.cases 0 (vec3 0 3 0)

def earlyBox30D : Fin 4 → Nat := Fin.cases 2 (vec3 4 4 2)
def earlyBox30L : Fin 4 → Nat := Fin.cases 0 (vec3 0 3 1)

def earlyBox31D : Fin 4 → Nat := Fin.cases 2 (vec3 4 2 2)
def earlyBox31L : Fin 4 → Nat := Fin.cases 0 (vec3 1 1 0)

def earlyBox32D : Fin 4 → Nat := Fin.cases 2 (vec3 4 2 2)
def earlyBox32L : Fin 4 → Nat := Fin.cases 0 (vec3 1 1 1)

def earlyBox33D : Fin 4 → Nat := Fin.cases 2 (vec3 2 2 2)
def earlyBox33L : Fin 4 → Nat := Fin.cases 1 (vec3 0 1 0)

def earlyBox34D : Fin 4 → Nat := Fin.cases 2 (vec3 2 2 2)
def earlyBox34L : Fin 4 → Nat := Fin.cases 1 (vec3 0 1 1)

def earlyBox35D : Fin 4 → Nat := Fin.cases 1 (vec3 2 1 1)
def earlyBox35L : Fin 4 → Nat := Fin.cases 0 (vec3 1 0 0)

end HammingKernelLite

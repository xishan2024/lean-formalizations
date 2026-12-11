module

public import QuantumFormalizations.HammingBound.QutritSparseLateC0Identity
public import QuantumFormalizations.HammingBound.QutritSparseLateInteriorIdentity
public import QuantumFormalizations.HammingBound.QutritSparseEarlyC0Identity
public import QuantumFormalizations.HammingBound.QutritSparseEarlyInteriorIdentity
public import QuantumFormalizations.HammingBound.QutritCoreCharts

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped Matrix

private theorem unitCube3 (x y z : ℝ) (hx : 0≤x ∧ x≤1)
    (hy : 0≤y ∧ y≤1) (hz : 0≤z ∧ z≤1) : InUnitCube ![x,y,z] := by
  intro i
  fin_cases i <;> assumption

private theorem unitCube4 (x y z w : ℝ) (hx : 0≤x ∧ x≤1)
    (hy : 0≤y ∧ y≤1) (hz : 0≤z ∧ z≤1) (hw : 0≤w ∧ w≤1) :
    InUnitCube ![x,y,z,w] := by
  intro i
  fin_cases i <;> assumption

theorem coreMultiplier_numerator_every_chart_of_controls (x u w lam : ℝ)
    (hx : 0<x) (hx' : x≤1/100) (hu : 29/200≤u) (hu' : u≤2-2*x)
    (hl : 72/17≤lam) (hl' : lam≤373/84+x)
    (hw : w=0 ∨ (x≤w ∧ w≤u ∧ w≤2-u))
    (multLateC0_physical_nonneg : ∀ r, InUnitCube r → 0≤multLateC0Expr r)
    (multLateInterior_physical_nonneg : ∀ r, InUnitCube r → 0≤multLateInteriorExpr r)
    (multEarlyC0_physical_nonneg : ∀ r, InUnitCube r → 0≤multEarlyC0Expr r)
    (multEarlyInterior_physical_nonneg : ∀ r, InUnitCube r → 0≤multEarlyInteriorExpr r) :
    0≤coreMultiplierNumerator x u w lam := by
  by_cases hlate : u≤1
  · rcases hw with rfl|⟨hw,hwU,hwS⟩
    · obtain ⟨X,Y,P,L,hX,hX',hY,hY',hP,hP',hL,hL',eX,eU,_,eL⟩ :=
        qutrit_core_late_chart 100 x u x lam (by norm_num) hx.le (by linarith)
          hu hlate le_rfl (by linarith) hl hl'
      have h := multLateC0_physical_nonneg ![X,Y,L] (unitCube3 X Y L ⟨hX,hX'⟩ ⟨hY,hY'⟩ ⟨hL,hL'⟩)
      change 0≤coreMultiplierNumerator (X/100) (29/200+(171/200)*Y) 0
        (72/17+L*(373/84+X/100-72/17)) at h
      rw [←eX,←eU,←eL] at h
      exact h
    · obtain ⟨X,Y,P,L,hX,hX',hY,hY',hP,hP',hL,hL',eX,eU,eW,eL⟩ :=
        qutrit_core_late_chart 100 x u w lam (by norm_num) hx.le (by linarith)
          hu hlate hw hwU hl hl'
      have h := multLateInterior_physical_nonneg ![X,Y,P,L]
        (unitCube4 X Y P L ⟨hX,hX'⟩ ⟨hY,hY'⟩ ⟨hP,hP'⟩ ⟨hL,hL'⟩)
      change 0≤coreMultiplierNumerator (X/100) (29/200+(171/200)*Y)
        (X/100+P*(29/200+(171/200)*Y-X/100)) (72/17+L*(373/84+X/100-72/17)) at h
      rw [←eX,←eU,←eW,←eL] at h
      exact h
  · let sig := 2-u
    have hsig : 0<sig := by dsimp [sig]; linarith
    have hsig' : sig≤1 := by dsimp [sig]; linarith
    let q := x/sig
    have hq : 0≤q := div_nonneg hx.le hsig.le
    have hq' : q≤1/2 := (div_le_iff₀ hsig).2 (by dsimp [sig]; linarith)
    have eX : q*sig=x := div_mul_cancel₀ _ hsig.ne'
    have eU : 2-sig=u := by dsimp [sig]; ring
    rcases hw with rfl|⟨hw,hwU,hwS⟩
    · obtain ⟨Q,P,L,hQ,hQ',hP,hP',hL,hL',eQ,_,eL⟩ :=
        qutrit_core_early_multiplier_chart q sig x lam hq hq' hsig.le hsig'
          (by rw [eX]) (by dsimp [sig]; linarith) hl (by rwa [eX])
      have h := multEarlyC0_physical_nonneg ![sig,Q,L]
        (unitCube3 sig Q L ⟨hsig.le,hsig'⟩ ⟨hQ,hQ'⟩ ⟨hL,hL'⟩)
      change 0≤coreMultiplierNumerator ((Q/2)*sig) (2-sig) 0
        (72/17+L*(373/84+(Q/2)*sig-72/17)) at h
      rw [←eQ,eU,←eL,eX] at h
      exact h
    · obtain ⟨Q,P,L,hQ,hQ',hP,hP',hL,hL',eQ,eW,eL⟩ :=
        qutrit_core_early_multiplier_chart q sig w lam hq hq' hsig.le hsig'
          (by rwa [eX]) hwS hl (by rwa [eX])
      have h := multEarlyInterior_physical_nonneg ![sig,Q,P,L]
        (unitCube4 sig Q P L ⟨hsig.le,hsig'⟩ ⟨hQ,hQ'⟩ ⟨hP,hP'⟩ ⟨hL,hL'⟩)
      change 0≤coreMultiplierNumerator ((Q/2)*sig) (2-sig)
        (sig*(Q/2+P*(1-Q/2))) (72/17+L*(373/84+(Q/2)*sig-72/17)) at h
      rw [←eQ,eU,←eW,←eL,eX] at h
      exact h

#print axioms coreMultiplier_numerator_every_chart_of_controls
end QuantumFormalizations.HammingBound

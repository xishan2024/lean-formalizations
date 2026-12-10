import QuantumFormalizations.HammingBound.QutritSparseFast
import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

namespace QuantumFormalizations.HammingBound
open QutritSparse

local infixl:65 " +ₚ " => QutritSparse.fastAdd
local infixl:65 " -ₚ " => QutritSparse.fastSub
local infixl:70 " *ₚ " => QutritSparse.fastMul
local infixr:80 " ^ₚ " => QutritSparse.fastPow
local notation "K(" q ")" => QutritSparse.rconst q

structure FastSparseMultEdge where
  den : Poly
  minusNum : Poly
  plusNum : Poly

def fastSparseMultEdge (x u lam v : Poly) : FastSparseMultEdge :=
  let sig := K(2) -ₚ u
  let out := lam -ₚ K(2) +ₚ u
  let nu := lam -ₚ K(2) +ₚ (u +ₚ v -ₚ x) *ₚ K(1/2)
  ⟨K(32) *ₚ v *ₚ (v +ₚ x) *ₚ nu +ₚ K(49/2) *ₚ (sig -ₚ v +ₚ x)^ₚ 2 *ₚ (u -ₚ v +ₚ x),
    K(56) *ₚ (v +ₚ x) *ₚ (sig -ₚ v +ₚ x)^ₚ 2 *ₚ out,
    K(14) *ₚ (v +ₚ x) *ₚ (u -ₚ v +ₚ x) *ₚ (sig +ₚ x) *ₚ nu⟩

def fastSparseMultiplierNum (x u w lam : Poly) : Poly :=
  let sig := K(2) -ₚ u
  let out := lam -ₚ K(2) +ₚ u
  let n0 := out -ₚ x
  let e := ((u -ₚ w) *ₚ K(1/2) +ₚ x) *ₚ (lam -ₚ K(2) +ₚ (u +ₚ w) *ₚ K(1/2))
  let d := lam *ₚ (lam +ₚ K(7) -ₚ x) -ₚ K(2) *ₚ (lam -ₚ sig) *ₚ (K(9) *ₚ sig +ₚ lam +ₚ K(7) -ₚ x)
  let a0 := K(8/9) *ₚ (lam -ₚ sig) *ₚ (K(6) *ₚ sig -ₚ K(7))
  let am1 := K(1/9) *ₚ sig *ₚ (K(8) *ₚ lam -ₚ K(15) *ₚ sig +ₚ K(7) +ₚ K(7) *ₚ x)
  let ap1 := K(64/9) *ₚ (lam -ₚ sig) *ₚ (lam -ₚ sig -ₚ x)
  let am2 := K(-2/9) *ₚ (sig -ₚ w)^ₚ 2 *ₚ out *ₚ (out +ₚ x)
  let m := fastSparseMultEdge x u lam (w -ₚ x)
  let p := fastSparseMultEdge x u lam (w +ₚ x)
  let common := e *ₚ sig *ₚ n0 *ₚ m.den *ₚ p.den
  let q0 := (d +ₚ a0) *ₚ common +ₚ am2 *ₚ sig *ₚ n0 *ₚ m.den *ₚ p.den
  let q1 := am1 *ₚ (m.minusNum *ₚ e *ₚ n0 *ₚ p.den +ₚ p.minusNum *ₚ e *ₚ n0 *ₚ m.den)
  let q2 := ap1 *ₚ (m.plusNum *ₚ e *ₚ sig *ₚ p.den +ₚ p.plusNum *ₚ e *ₚ sig *ₚ m.den)
  K(0) -ₚ (q0 +ₚ q1 +ₚ q2)

private theorem fastSparseMultEdge_eval (r : Fin 4 → ℝ) (x u lam v : Poly) :
    let m := fastSparseMultEdge x u lam v
    let R := coreMultEdge (QutritSparse.eval r x) (QutritSparse.eval r u)
      (QutritSparse.eval r lam) (QutritSparse.eval r v)
    QutritSparse.eval r m.den=R.den ∧ QutritSparse.eval r m.minusNum=R.minusNum ∧
      QutritSparse.eval r m.plusNum=R.plusNum := by
  simp only [fastSparseMultEdge,coreMultEdge,eval_fastAdd,eval_fastSub,eval_fastMul,eval_fastPow,eval_rconst]
  refine ⟨?_,?_,?_⟩ <;> norm_num <;> ring <;> simp

theorem fastSparseMultiplierNum_eval (r : Fin 4 → ℝ) (x u w lam : Poly) :
    QutritSparse.eval r (fastSparseMultiplierNum x u w lam)=
      coreMultiplierNumerator (QutritSparse.eval r x) (QutritSparse.eval r u)
        (QutritSparse.eval r w) (QutritSparse.eval r lam) := by
  have hm := fastSparseMultEdge_eval r x u lam (w -ₚ x)
  have hp := fastSparseMultEdge_eval r x u lam (w +ₚ x)
  simp only [eval_fastSub] at hm
  simp only [eval_fastAdd] at hp
  unfold fastSparseMultiplierNum coreMultiplierNumerator
  dsimp only
  simp only [eval_fastAdd,eval_fastSub,eval_fastMul,eval_fastPow,eval_rconst]
  rw [hm.1,hm.2.1,hm.2.2,hp.1,hp.2.1,hp.2.2]
  unfold coreMultBase
  norm_num
  ring

#print axioms fastSparseMultiplierNum_eval
end QuantumFormalizations.HammingBound

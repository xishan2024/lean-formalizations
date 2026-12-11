module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

namespace QuantumFormalizations.HammingBound

structure MultEdge where
  den : ℝ
  minusNum : ℝ
  plusNum : ℝ

noncomputable def coreMultEdge (x u lam v : ℝ) : MultEdge :=
  let sig := 2-u
  let out := lam-2+u
  let nu := lam-2+(u+v-x)/2
  ⟨32*v*(v+x)*nu+(49/2)*(sig-v+x)^2*(u-v+x),
    56*(v+x)*(sig-v+x)^2*out,
    14*(v+x)*(u-v+x)*(sig+x)*nu⟩

structure MultCore where
  sig : ℝ
  out : ℝ
  n0 : ℝ
  e : ℝ
  delta : ℝ
  a0 : ℝ
  am1 : ℝ
  ap1 : ℝ
  am2 : ℝ

noncomputable def coreMultBase (x u w lam : ℝ) : MultCore :=
  let sig := 2-u
  let out := lam-2+u
  ⟨sig, out, out-x,
   ((u-w)/2+x)*(lam-2+(u+w)/2),
   lam*(lam+7-x)-2*(lam-sig)*(9*sig+lam+7-x),
   (8/9)*(lam-sig)*(6*sig-7),
   (1/9)*sig*(8*lam-15*sig+7+7*x),
   (64/9)*(lam-sig)*(lam-sig-x),
   (-2/9)*(sig-w)^2*out*(out+x)⟩

noncomputable def coreMultiplierResidual (x u w lam : ℝ) : ℝ :=
  let b := coreMultBase x u w lam
  let m := coreMultEdge x u lam (w-x)
  let p := coreMultEdge x u lam (w+x)
  b.delta+b.a0+b.am2/b.e+
    b.am1*(m.minusNum/(b.sig*m.den)+p.minusNum/(b.sig*p.den))+
    b.ap1*(m.plusNum/(b.n0*m.den)+p.plusNum/(b.n0*p.den))

noncomputable def coreMultiplierNumerator (x u w lam : ℝ) : ℝ :=
  let b := coreMultBase x u w lam
  let m := coreMultEdge x u lam (w-x)
  let p := coreMultEdge x u lam (w+x)
  let common := b.e*b.sig*b.n0*m.den*p.den
  let q0 := (b.delta+b.a0)*common+b.am2*b.sig*b.n0*m.den*p.den
  let q1 := b.am1*(m.minusNum*b.e*b.n0*p.den+p.minusNum*b.e*b.n0*m.den)
  let q2 := b.ap1*(m.plusNum*b.e*b.sig*p.den+p.plusNum*b.e*b.sig*m.den)
  0-(q0+q1+q2)

theorem coreMultiplierDenoms_pos (x u w lam : ℝ)
    (hx : 0<x) (hx' : x≤1/100) (hu : 29/200≤u)
    (hs : 0<2-u) (hl : 72/17≤lam)
    (hw : w=0 ∨ (x≤w ∧ w≤u ∧ w≤2-u)) :
    let b := coreMultBase x u w lam
    let m := coreMultEdge x u lam (w-x)
    let p := coreMultEdge x u lam (w+x)
    0<b.e ∧ 0<b.sig ∧ 0<b.n0 ∧ 0<m.den ∧ 0<p.den := by
  have hu0 : 0<u := by linarith
  have hw0 : 0≤w := by rcases hw with rfl | ⟨h,_,_⟩ <;> linarith
  have hwu : w≤u := by rcases hw with rfl | ⟨_,h,_⟩ <;> linarith
  have hws : w≤2-u := by rcases hw with rfl | ⟨_,_,h⟩ <;> linarith
  have hL : 0<lam-2+(u+w)/2 := by linarith
  have hm : 0<(u-w)/2+x := by linarith
  refine ⟨mul_pos hm hL,hs,?_,?_,?_⟩
  · dsimp [coreMultBase]
    linarith
  · dsimp [coreMultEdge]
    rcases hw with rfl | ⟨hw,_,_⟩
    · simp only [zero_sub,neg_add_cancel,mul_zero,zero_mul,zero_add]
      have : 0<2-u-(-x)+x := by linarith
      have : 0<u-(-x)+x := by linarith
      positivity
    · have : 0≤w-x := by linarith
      have : 0≤w-x+x := by linarith
      have : 0≤lam-2+(u+(w-x)-x)/2 := by linarith
      have : 0<2-u-(w-x)+x := by linarith
      have : 0<u-(w-x)+x := by linarith
      positivity
  · dsimp [coreMultEdge]
    have : 0<w+x := by linarith
    have : 0<w+x+x := by linarith
    have : 0<lam-2+(u+(w+x)-x)/2 := by linarith
    have : 0≤u-(w+x)+x := by linarith
    positivity

theorem coreMultiplier_of_cert (x u w lam : ℝ)
    (hx : 0<x) (hx' : x≤1/100) (hu : 29/200≤u)
    (hs : 0<2-u) (hl : 72/17≤lam)
    (hw : w=0 ∨ (x≤w ∧ w≤u ∧ w≤2-u))
    (hcert : 0≤coreMultiplierNumerator x u w lam) :
    coreMultiplierResidual x u w lam≤0 := by
  obtain ⟨he,hsig,hn0,hm,hp⟩ := coreMultiplierDenoms_pos x u w lam hx hx' hu hs hl hw
  let b := coreMultBase x u w lam
  let m := coreMultEdge x u lam (w-x)
  let p := coreMultEdge x u lam (w+x)
  have he' : b.e≠0 := he.ne'
  have hs' : b.sig≠0 := hsig.ne'
  have hn' : b.n0≠0 := hn0.ne'
  have hm' : m.den≠0 := hm.ne'
  have hp' : p.den≠0 := hp.ne'
  have hcommon : 0<b.e*b.sig*b.n0*m.den*p.den := by
    exact mul_pos (mul_pos (mul_pos (mul_pos he hsig) hn0) hm) hp
  have heq : (b.e*b.sig*b.n0*m.den*p.den)*coreMultiplierResidual x u w lam =
      -(coreMultiplierNumerator x u w lam) := by
    change _*(b.delta+b.a0+b.am2/b.e+
      b.am1*(m.minusNum/(b.sig*m.den)+p.minusNum/(b.sig*p.den))+
      b.ap1*(m.plusNum/(b.n0*m.den)+p.plusNum/(b.n0*p.den))) = _
    field_simp [he',hs',hn',hm',hp']
    unfold coreMultiplierNumerator
    ring
  apply nonpos_of_mul_nonpos_right _ hcommon
  rw [heq]
  exact neg_nonpos.mpr hcert

#print axioms QuantumFormalizations.HammingBound.coreMultiplier_of_cert
end QuantumFormalizations.HammingBound

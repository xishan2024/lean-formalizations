import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace QuantumFormalizations.HammingBound.QutritSparse

abbrev Exp := ℕ × ℕ × ℕ × ℕ
abbrev Term := Exp × ℚ
abbrev Poly := List Term

def expBefore (a b : Exp) : Bool :=
  if a.1 ≠ b.1 then decide (a.1 < b.1)
  else if a.2.1 ≠ b.2.1 then decide (a.2.1 < b.2.1)
  else if a.2.2.1 ≠ b.2.2.1 then decide (a.2.2.1 < b.2.2.1)
  else decide (a.2.2.2 < b.2.2.2)

def expAdd (a b : Exp) : Exp :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2.1+b.2.2.1,a.2.2.2+b.2.2.2)

def insert (e : Exp) (c : ℚ) : Poly → Poly
  | [] => if c=0 then [] else [(e,c)]
  | (f,d)::p =>
    if c=0 then (f,d)::p
    else if e=f then
      if c+d=0 then p else (e,c+d)::p
    else if expBefore e f then (e,c)::(f,d)::p
    else (f,d)::insert e c p

def add : Poly → Poly → Poly
  | [], q => q
  | (e,c)::p, q => insert e c (add p q)

def scaleBy (e : Exp) (c : ℚ) : Poly → Poly
  | [] => []
  | (f,d)::p => insert (expAdd e f) (c*d) (scaleBy e c p)

def mul : Poly → Poly → Poly
  | [], _ => []
  | (e,c)::p, q => add (scaleBy e c q) (mul p q)

def rconst (q : ℚ) : Poly := insert (0,0,0,0) q []
def var0 : Poly := [((1,0,0,0),1)]
def var1 : Poly := [((0,1,0,0),1)]
def var2 : Poly := [((0,0,1,0),1)]
def var3 : Poly := [((0,0,0,1),1)]
def neg (p : Poly) : Poly := scaleBy (0,0,0,0) (-1) p
def sub (p q : Poly) : Poly := add p (neg q)
def pow (p : Poly) : ℕ → Poly
  | 0 => rconst 1
  | n+1 => mul (pow p n) p

noncomputable def mono (r : Fin 4 → ℝ) (e : Exp) : ℝ :=
  r 0 ^ e.1 * r 1 ^ e.2.1 * r 2 ^ e.2.2.1 * r 3 ^ e.2.2.2

noncomputable def eval (r : Fin 4 → ℝ) : Poly → ℝ
  | [] => 0
  | (e,c)::p => (c:ℝ)*mono r e+eval r p

@[simp] theorem mono_zero (r : Fin 4 → ℝ) : mono r (0,0,0,0)=1 := by simp [mono]
@[simp] theorem mono_zero_prod (r : Fin 4 → ℝ) : mono r (0:Exp)=1 := mono_zero r
@[simp] theorem mono_expAdd (r : Fin 4 → ℝ) (e f : Exp) :
    mono r (expAdd e f)=mono r e*mono r f := by
  simp only [mono,expAdd,pow_add]
  ring

@[simp] theorem eval_insert (r : Fin 4 → ℝ) (e : Exp) (c : ℚ) (p : Poly) :
    eval r (insert e c p)=(c:ℝ)*mono r e+eval r p := by
  induction p with
  | nil => by_cases h : c=0 <;> simp [insert,eval,h]
  | cons t p ih =>
    obtain ⟨f,d⟩ := t
    by_cases hc : c=0
    · simp [insert,eval,hc]
    by_cases hf : e=f
    · subst f
      by_cases hcd : c+d=0
      · have hd : (c:ℝ)+(d:ℝ)=0 := by exact_mod_cast hcd
        simp only [insert,hc,if_false,if_true,hcd,eval]
        linear_combination -mono r e*hd
      · simp only [insert,hc,if_false,if_true,hcd,eval,Rat.cast_add]
        ring
    · cases h : expBefore e f <;> simp [insert,eval,hc,hf,h,ih] <;> ring

@[simp] theorem eval_add (r : Fin 4 → ℝ) (p q : Poly) :
    eval r (add p q)=eval r p+eval r q := by
  induction p with
  | nil => simp [add,eval]
  | cons t p ih =>
    obtain ⟨e,c⟩ := t
    simp [add,eval,ih,add_assoc]

@[simp] theorem eval_scaleBy (r : Fin 4 → ℝ) (e : Exp) (c : ℚ) (p : Poly) :
    eval r (scaleBy e c p)=(c:ℝ)*mono r e*eval r p := by
  induction p with
  | nil => simp [scaleBy,eval]
  | cons t p ih =>
    obtain ⟨f,d⟩ := t
    simp only [scaleBy,eval_insert,Rat.cast_mul,mono_expAdd,ih,eval]
    ring

@[simp] theorem eval_mul (r : Fin 4 → ℝ) (p q : Poly) :
    eval r (mul p q)=eval r p*eval r q := by
  induction p with
  | nil => simp [mul,eval]
  | cons t p ih =>
    obtain ⟨e,c⟩ := t
    simp [mul,eval,ih,add_mul]

@[simp] theorem eval_rconst (r : Fin 4 → ℝ) (q : ℚ) :
    eval r (rconst q)=(q:ℝ) := by simp [rconst,eval]

@[simp] theorem eval_neg (r : Fin 4 → ℝ) (p : Poly) :
    eval r (neg p)= -eval r p := by simp [neg]

@[simp] theorem eval_sub (r : Fin 4 → ℝ) (p q : Poly) :
    eval r (sub p q)= eval r p-eval r q := by simp [sub,sub_eq_add_neg]

@[simp] theorem eval_pow (r : Fin 4 → ℝ) (p : Poly) (n : ℕ) :
    eval r (pow p n)=(eval r p)^n := by
  induction n with
  | zero => simp [pow]
  | succ n ih => simp [pow,ih,pow_succ]

@[simp] theorem eval_var0 (r : Fin 4 → ℝ) : eval r var0=r 0 := by simp [var0,eval,mono]
@[simp] theorem eval_var1 (r : Fin 4 → ℝ) : eval r var1=r 1 := by simp [var1,eval,mono]
@[simp] theorem eval_var2 (r : Fin 4 → ℝ) : eval r var2=r 2 := by simp [var2,eval,mono]
@[simp] theorem eval_var3 (r : Fin 4 → ℝ) : eval r var3=r 3 := by simp [var3,eval,mono]


def term (e : Exp) (c : ℚ) : Poly := insert e c []
@[simp] theorem eval_term (r : Fin 4 → ℝ) (e : Exp) (c : ℚ) :
    eval r (term e c)=(c:ℝ)*mono r e := by simp [term,eval]

def psum (f : ℕ → Poly) : ℕ → Poly
  | 0 => []
  | n+1 => add (psum f n) (f n)

@[simp] theorem eval_psum (r : Fin 4 → ℝ) (f : ℕ → Poly) (n : ℕ) :
    eval r (psum f n)=∑ i ∈ Finset.range n, eval r (f i) := by
  induction n with
  | zero => simp [psum,eval]
  | succ n ih => simp [psum,ih,Finset.sum_range_succ]

end QuantumFormalizations.HammingBound.QutritSparse

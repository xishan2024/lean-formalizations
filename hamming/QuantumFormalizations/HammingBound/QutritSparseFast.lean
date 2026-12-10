import QuantumFormalizations.HammingBound.QutritSparsePolynomial

namespace QuantumFormalizations.HammingBound.QutritSparse

def mergeWithFuel : ℕ → Poly → Poly → Poly
  | 0,p,q => p++q
  | _+1,[],q => q
  | _+1,p,[] => p
  | n+1,(e,c)::p,(f,d)::q =>
    if e=f then
      if c+d=0 then mergeWithFuel n p q
      else (e,c+d)::mergeWithFuel n p q
    else if expBefore e f then (e,c)::mergeWithFuel n p ((f,d)::q)
    else (f,d)::mergeWithFuel n ((e,c)::p) q

def fastAdd (p q : Poly) : Poly := mergeWithFuel (p.length+q.length) p q

def fastScale (e : Exp) (c : ℚ) : Poly → Poly
  | [] => []
  | (f,d)::p =>
    if c*d=0 then fastScale e c p else (expAdd e f,c*d)::fastScale e c p

def fastMul : Poly → Poly → Poly
  | [], _ => []
  | (e,c)::p, q => fastAdd (fastScale e c q) (fastMul p q)

def fastNeg (p : Poly) : Poly := fastScale (0,0,0,0) (-1) p
def fastSub (p q : Poly) : Poly := fastAdd p (fastNeg q)
def fastPow (p : Poly) : ℕ → Poly
  | 0 => rconst 1
  | n+1 => fastMul (fastPow p n) p

@[simp] theorem eval_append (r : Fin 4 → ℝ) (p q : Poly) :
    eval r (p++q)=eval r p+eval r q := by
  induction p with
  | nil => simp [eval]
  | cons t p ih =>
    obtain ⟨e,c⟩ := t
    simp [eval,ih,add_assoc]

@[simp] theorem eval_mergeWithFuel (r : Fin 4 → ℝ) (n : ℕ) (p q : Poly) :
    eval r (mergeWithFuel n p q)=eval r p+eval r q := by
  induction n generalizing p q with
  | zero => simp [mergeWithFuel]
  | succ n ih =>
    cases p with
    | nil => simp [mergeWithFuel,eval]
    | cons t p =>
      cases q with
      | nil => simp [mergeWithFuel,eval]
      | cons u q =>
        obtain ⟨e,c⟩ := t
        obtain ⟨f,d⟩ := u
        by_cases h : e=f
        · subst f
          by_cases w : c+d=0
          · have hw : (c:ℝ)+(d:ℝ)=0 := by exact_mod_cast w
            simp only [mergeWithFuel,if_true,w,eval,ih]
            linear_combination -mono r e*hw
          · simp only [mergeWithFuel,if_true,if_false,w,eval,ih,Rat.cast_add]
            ring
        · cases h' : expBefore e f <;> simp [mergeWithFuel,eval,ih,h,h'] <;> ring

@[simp] theorem eval_fastAdd (r : Fin 4 → ℝ) (p q : Poly) :
    eval r (fastAdd p q)=eval r p+eval r q := by simp [fastAdd]

@[simp] theorem eval_fastScale (r : Fin 4 → ℝ) (e : Exp) (c : ℚ) (p : Poly) :
    eval r (fastScale e c p)=(c:ℝ)*mono r e*eval r p := by
  induction p with
  | nil => simp [fastScale,eval]
  | cons u p ih =>
    obtain ⟨f,d⟩ := u
    by_cases h : c*d=0
    · have hh : (c:ℝ)*(d:ℝ)=0 := by exact_mod_cast h
      simp only [fastScale,h,if_true,eval,ih]
      linear_combination -mono r e*mono r f*hh
    · simp only [fastScale,h,if_false,eval,ih,Rat.cast_mul,mono_expAdd]
      ring

@[simp] theorem eval_fastMul (r : Fin 4 → ℝ) (p q : Poly) :
    eval r (fastMul p q)=eval r p*eval r q := by
  induction p with
  | nil => simp [fastMul,eval]
  | cons t p ih =>
    obtain ⟨e,c⟩ := t
    simp [fastMul,eval,ih,add_mul]

@[simp] theorem eval_fastNeg (r : Fin 4 → ℝ) (p : Poly) :
    eval r (fastNeg p)= -eval r p := by simp [fastNeg]

@[simp] theorem eval_fastSub (r : Fin 4 → ℝ) (p q : Poly) :
    eval r (fastSub p q)=eval r p-eval r q := by simp [fastSub,sub_eq_add_neg]

@[simp] theorem eval_fastPow (r : Fin 4 → ℝ) (p : Poly) (n : ℕ) :
    eval r (fastPow p n)=(eval r p)^n := by
  induction n with
  | zero => simp [fastPow]
  | succ n ih => simp [fastPow,ih,pow_succ]

def fastPsum (f : ℕ → Poly) : ℕ → Poly
  | 0 => []
  | n+1 => fastAdd (fastPsum f n) (f n)

@[simp] theorem eval_fastPsum (r : Fin 4 → ℝ) (f : ℕ → Poly) (n : ℕ) :
    eval r (fastPsum f n)=∑ i ∈ Finset.range n, eval r (f i) := by
  induction n with
  | zero => simp [fastPsum,eval]
  | succ n ih => simp [fastPsum,ih,Finset.sum_range_succ]

end QuantumFormalizations.HammingBound.QutritSparse

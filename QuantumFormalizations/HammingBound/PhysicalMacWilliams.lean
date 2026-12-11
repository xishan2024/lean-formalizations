module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic

@[expose] public section

/-! An exact trace-free local frame, independent of roots of unity.
The tensor-product MacWilliams contraction is a separate step. -/
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def localDelta (i j : ι) : ℂ := if i=j then 1 else 0

def localCell (p x : ι × ι) : ℂ := if p=x then 1 else 0

noncomputable def tracelessCell (p x : ι × ι) : ℂ :=
  (Fintype.card ι:ℂ)*localCell p x-localDelta p.1 p.2*localDelta x.1 x.2

private theorem sum_cell_mul (x : ι×ι) (f : ι×ι→ℂ) :
    (∑ p, localCell p x*f p)=f x := by classical simp [localCell]

private theorem sum_diag_square :
    (∑ p : ι×ι, localDelta p.1 p.2*localDelta p.1 p.2)=(Fintype.card ι:ℂ) := by
  classical
  rw [Fintype.sum_prod_type]
  simp [localDelta,apply_ite]

private theorem localDelta_conj (i j : ι) :
    star (localDelta i j)=localDelta i j := by
  unfold localDelta
  split <;> simp

private theorem localCell_conj (p x : ι×ι) :
    star (localCell p x)=localCell p x := by
  unfold localCell
  split <;> simp

theorem tracelessCell_conj (p x : ι×ι) :
    star (tracelessCell p x)=tracelessCell p x := by
  simp [tracelessCell,star_sub,star_mul,localCell_conj,localDelta_conj,mul_comm]

/-- The core one-site completeness identity. Entries may be regarded
as the matrix units with the scalar component removed. -/
theorem tracelessCell_resolution (x y : ι×ι) :
    (∑ p, tracelessCell p x*star (tracelessCell p y)) =
      (Fintype.card ι:ℂ)^2 * localCell x y -
      (Fintype.card ι:ℂ)*localDelta x.1 x.2*localDelta y.1 y.2 := by
  let q : ℂ := Fintype.card ι
  simp only [tracelessCell_conj]
  simp only [tracelessCell]
  change (∑ p, (q*localCell p x-localDelta p.1 p.2*localDelta x.1 x.2)*
    (q*localCell p y-localDelta p.1 p.2*localDelta y.1 y.2)) = _
  calc
    _ = ∑ p, ((q^2*(localCell p x*localCell p y) -
        (q*localDelta y.1 y.2)*(localCell p x*localDelta p.1 p.2)) -
        ((q*localDelta x.1 x.2)*(localCell p y*localDelta p.1 p.2) -
        (localDelta x.1 x.2*localDelta y.1 y.2)*(localDelta p.1 p.2*localDelta p.1 p.2))) := by
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by
      rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib]
      simp only [←Finset.mul_sum,sum_cell_mul,sum_diag_square]
      change _ = q^2*localCell x y-q*localDelta x.1 x.2*localDelta y.1 y.2
      ring

theorem localFrame_marked_kernel [Nonempty ι] (a b : ℂ) (x y : ι×ι) :
    a*(localDelta x.1 x.2*localDelta y.1 y.2) +
        (b/(Fintype.card ι:ℂ))*(∑ p, tracelessCell p x*star (tracelessCell p y)) =
      (a-b)*(localDelta x.1 x.2*localDelta y.1 y.2) +
        (Fintype.card ι:ℂ)*b*localCell x y := by
  rw [tracelessCell_resolution]
  have hq : (Fintype.card ι:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp [hq]
  ring

noncomputable def markedDeltaKernel (x y : ℂ) (a b c d : ι) : ℂ :=
  (x-y)*(localDelta a b*localDelta c d) +
    (Fintype.card ι:ℂ)*y*(localDelta a c*localDelta b d)

private theorem localDelta_symm (a b : ι) : localDelta a b=localDelta b a := by
  unfold localDelta
  by_cases h : a=b
  · simp [h]
  · simp [h,Ne.symm h]

/-- Exchange the matrix contractions, including the q-normalization. -/
theorem local_macwilliams_kernel (x y : ℂ) (a b c d : ι) :
    markedDeltaKernel (x+((Fintype.card ι:ℂ)^2-1)*y) (x-y) a b c d =
      (Fintype.card ι:ℂ)*markedDeltaKernel x y d b c a := by
  unfold markedDeltaKernel
  rw [localDelta_symm d b,localDelta_symm c a,localDelta_symm d c,localDelta_symm b a]
  ring

noncomputable def rawKernelA (n : ℕ)
    (G : (Fin n → ι) → (Fin n → ι) → (Fin n → ι) → (Fin n → ι) → ℂ)
    (x y : ℂ) : ℂ :=
  ∑ a, ∑ b, ∑ c, ∑ d, G a b c d *
    (∏ j : Fin n, markedDeltaKernel x y (a j) (b j) (c j) (d j))

noncomputable def rawKernelB (n : ℕ)
    (G : (Fin n → ι) → (Fin n → ι) → (Fin n → ι) → (Fin n → ι) → ℂ)
    (x y : ℂ) : ℂ :=
  ∑ a, ∑ b, ∑ c, ∑ d, G a b c d *
    (∏ j : Fin n, markedDeltaKernel x y (d j) (b j) (c j) (a j))

/-- The homogeneous inverse transform for the tensor kernels.
Identification with physical trace enumerators via the marked frame
is not part of this statement. -/
theorem tensorKernel_inverse_transform (n : ℕ)
    (G : (Fin n → ι) → (Fin n → ι) → (Fin n → ι) → (Fin n → ι) → ℂ) (x y : ℂ) :
    rawKernelA n G (x+((Fintype.card ι:ℂ)^2-1)*y) (x-y) =
      (Fintype.card ι:ℂ)^n * rawKernelB n G x y := by
  classical
  unfold rawKernelA rawKernelB
  simp only [local_macwilliams_kernel,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  ring

noncomputable def frameEntry (o : Option (ι×ι)) (i j : ι) : ℂ :=
  match o with
  | none => localDelta i j
  | some p => tracelessCell p (i,j)

noncomputable def frameMark (x y : ℂ) : Option (ι×ι) → ℂ
  | none => x
  | some _ => y/(Fintype.card ι:ℂ)

theorem frame_entry_kernel [Nonempty ι] (x y : ℂ) (a b c d : ι) :
    (∑ o, frameMark x y o*frameEntry o a b*star (frameEntry o c d)) =
      markedDeltaKernel x y a b c d := by
  rw [Fintype.sum_option]
  simp only [frameMark,frameEntry,localDelta_conj,mul_assoc,
    ←Finset.mul_sum]
  rw [localFrame_marked_kernel x y (a,b) (c,d)]
  simp only [markedDeltaKernel,localCell,localDelta,Prod.mk.injEq]
  by_cases h : a=c <;> by_cases h' : b=d <;> simp [h,h']

noncomputable def markedTensorEntry (n : ℕ) (x y : ℂ) (o : Fin n → Option (ι×ι))
    (a b c d : Fin n → ι) : ℂ :=
  ∏ j, frameMark x y (o j)*frameEntry (o j) (a j) (b j)*
    star (frameEntry (o j) (c j) (d j))

theorem markedTensorEntry_sum [Nonempty ι] (n : ℕ) (x y : ℂ) (a b c d : Fin n → ι) :
    (∑ o, markedTensorEntry n x y o a b c d) =
      ∏ j : Fin n, markedDeltaKernel x y (a j) (b j) (c j) (d j) := by
  classical
  unfold markedTensorEntry
  rw [←Fintype.prod_sum (fun (j : Fin n) (o : Option (ι×ι)) =>
    frameMark x y o*frameEntry o (a j) (b j)*star (frameEntry o (c j) (d j)))]
  simp only [frame_entry_kernel]

/-- Entries of the two-operator trace contractions, expanded over the
actual weighted frame labels rather than abstract enumerator data. -/
noncomputable def frameTraceA (n : ℕ)
    (M N : (Fin n → ι) → (Fin n → ι) → ℂ) (x y : ℂ) : ℂ :=
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ o, (M b a*N c d)*markedTensorEntry n x y o a b c d

noncomputable def frameTraceB (n : ℕ)
    (M N : (Fin n → ι) → (Fin n → ι) → ℂ) (x y : ℂ) : ℂ :=
  ∑ a, ∑ b, ∑ c, ∑ d, ∑ o, (M b a*N c d)*markedTensorEntry n x y o d b c a

theorem weighted_frame_macwilliams_inverse [Nonempty ι] (n : ℕ)
    (M N : (Fin n → ι) → (Fin n → ι) → ℂ) (x y : ℂ) :
    frameTraceA n M N (x+((Fintype.card ι:ℂ)^2-1)*y) (x-y) =
       (Fintype.card ι:ℂ)^n * frameTraceB n M N x y := by
  unfold frameTraceA frameTraceB
  simp only [←Finset.mul_sum,markedTensorEntry_sum]
  exact tensorKernel_inverse_transform n (fun a b c d => M b a*N c d) x y

#print axioms QuantumFormalizations.HammingBound.weighted_frame_macwilliams_inverse
#print axioms QuantumFormalizations.HammingBound.tensorKernel_inverse_transform

#print axioms QuantumFormalizations.HammingBound.localFrame_marked_kernel
end QuantumFormalizations.HammingBound

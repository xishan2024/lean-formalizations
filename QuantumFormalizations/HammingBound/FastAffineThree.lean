module

public import QuantumFormalizations.HammingBound.BernsteinAffineInteger
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

private def tripleVec : (ℕ×ℕ×ℕ) ↪ (Fin 3 → ℕ) :=
  ⟨fun t => ![t.1,t.2.1,t.2.2], by
    intro a b h
    exact Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (congrFun h 2))⟩

private theorem ratBox3_eq (d : Fin 3 → ℕ) :
    (((Finset.range (d 0+1)).product ((Finset.range (d 1+1)).product
      (Finset.range (d 2+1)))).map tripleVec) = ratBoxIndices 3 d := by
  ext f
  unfold ratBoxIndices
  rw [Finset.mem_map,Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨a,b,c⟩,h,rfl⟩
    have h := Finset.mem_product.mp h
    have h₂ := Finset.mem_product.mp h.2
    intro i
    fin_cases i
    · exact h.1
    · exact h₂.1
    · exact h₂.2
  · intro h
    refine ⟨(f 0,f 1,f 2), Finset.mem_product.mpr ⟨h 0,Finset.mem_product.mpr ⟨h 1,h 2⟩⟩,?_⟩
    funext i
    fin_cases i <;> rfl

theorem ratBox_sum3 {R : Type*} [AddCommMonoid R] (d : Fin 3 → ℕ) (f : (Fin 3 → ℕ) → R) :
    (∑ k ∈ ratBoxIndices 3 d, f k) =
    ∑ a ∈ Finset.range (d 0+1), ∑ b ∈ Finset.range (d 1+1), ∑ c ∈ Finset.range (d 2+1),
      f ![a,b,c] := by
  rw [←ratBox3_eq,Finset.sum_map]
  calc
    _ = ∑ u ∈ Finset.range (d 0+1), ∑ z ∈ (Finset.range (d 1+1)).product (Finset.range (d 2+1)),
        f ![u,z.1,z.2] := Finset.sum_product _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      exact Finset.sum_product' (Finset.range (d 1+1)) (Finset.range (d 2+1)) (fun v w => f ![u,v,w])

def table3 (d : Fin 3 → ℕ) (f : ℕ→ℕ→ℕ→ℤ) : Array (Array (Array ℤ)) :=
  Array.ofFn (fun i : Fin (d 0+1) =>
    Array.ofFn (fun j : Fin (d 1+1) =>
      Array.ofFn (fun k : Fin (d 2+1) => f i j k)))

def table3Read (t : Array (Array (Array ℤ))) (i j k : ℕ) : ℤ :=
  ((t[i]?.getD #[])[j]?.getD #[])[k]?.getD 0

theorem table3_read (d : Fin 3 → ℕ) (f : ℕ→ℕ→ℕ→ℤ) (i j k : ℕ)
    (hi : i≤d 0) (hj : j≤d 1) (hk : k≤d 2) :
    table3Read (table3 d f) i j k=f i j k := by
  have hi' : i<d 0+1 := by omega
  have hj' : j<d 1+1 := by omega
  have hk' : k<d 2+1 := by omega
  simp [table3Read,table3,Array.getElem?_eq_getElem,hi',hj',hk']

def affineControlArray3 (D L W d : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ) :
    Array (Array (Array ℤ)) :=
  let T (j : Fin 3) := affineIntWeight (D j) (L j) (W j) (d j)
  let b := table3 d fun i v w =>
    ∑ u ∈ Finset.range (d 0+1), a ![u,v,w]*T 0 i u
  let c := table3 d fun i j w =>
    ∑ v ∈ Finset.range (d 1+1), table3Read b i v w*T 1 j v
  table3 d fun i j k =>
    ∑ w ∈ Finset.range (d 2+1), table3Read c i j w*T 2 k w

theorem affineControlArray3_eq (D L W d i : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ)
    (hi : i∈ratBoxIndices 3 d) :
    table3Read (affineControlArray3 D L W d a) (i 0) (i 1) (i 2) =
      affineIntControl 3 D L W d a i := by
  let T (j : Fin 3) := affineIntWeight (D j) (L j) (W j) (d j)
  have h (j : Fin 3) : i j≤d j := by
    have hh := Fintype.mem_piFinset.mp hi j
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hh)
  unfold affineControlArray3
  dsimp only
  rw [table3_read _ _ _ _ _ (h 0) (h 1) (h 2)]
  have hA (w : ℕ) (hw : w∈Finset.range (d 2+1)) : w≤d 2 :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
  have hB (v : ℕ) (hv : v∈Finset.range (d 1+1)) : v≤d 1 :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
  calc
    _ = ∑ w ∈ Finset.range (d 2+1), (∑ v ∈ Finset.range (d 1+1),
        (∑ u ∈ Finset.range (d 0+1), a ![u,v,w]*T 0 (i 0) u)*T 1 (i 1) v)*T 2 (i 2) w := by
      apply Finset.sum_congr rfl
      intro w hw
      rw [table3_read _ _ _ _ _ (h 0) (h 1) (hA w hw)]
      congr 1
      apply Finset.sum_congr rfl
      intro v hv
      rw [table3_read _ _ _ _ _ (h 0) (hB v hv) (hA w hw)]
    _ = _ := by
      unfold affineIntControl tensorAffineIntWeight
      rw [ratBox_sum3]
      simp only [Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
      simp_rw [Finset.sum_mul]
      let F (u v w : ℕ) := a ![u,v,w]*T 0 (i 0) u*T 1 (i 1) v*T 2 (i 2) w
      change (∑ w ∈ Finset.range (d 2+1), ∑ v ∈ Finset.range (d 1+1),
        ∑ u ∈ Finset.range (d 0+1), F u v w)=_
      calc
        _ = ∑ w ∈ Finset.range (d 2+1), ∑ u ∈ Finset.range (d 0+1),
            ∑ v ∈ Finset.range (d 1+1), F u v w := by
          apply Finset.sum_congr rfl
          intro w _
          exact Finset.sum_comm
        _ = ∑ u ∈ Finset.range (d 0+1), ∑ w ∈ Finset.range (d 2+1),
            ∑ v ∈ Finset.range (d 1+1), F u v w := Finset.sum_comm
        _ = ∑ u ∈ Finset.range (d 0+1), ∑ v ∈ Finset.range (d 1+1),
            ∑ w ∈ Finset.range (d 2+1), F u v w := by
          apply Finset.sum_congr rfl
          intro u _
          exact Finset.sum_comm
        _ = _ := by
          apply Finset.sum_congr rfl
          intro u _
          apply Finset.sum_congr rfl
          intro v _
          apply Finset.sum_congr rfl
          intro w _
          change _ = a ![u,v,w]*(T 0 (i 0) u*T 1 (i 1) v*T 2 (i 2) w)
          unfold F
          ring

def fastCheckAffine3 (D L W d : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ) : Bool :=
  let A := affineControlArray3 D L W d a
  decide ((Finset.filter (fun i => table3Read A (i 0) (i 1) (i 2) < 0) (ratBoxIndices 3 d)).card = 0)

theorem fastCheckAffine3_eq (D L W d : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ) :
    fastCheckAffine3 D L W d a = checkAffineIntControls 3 D L W d a := by
  unfold fastCheckAffine3 checkAffineIntControls
  dsimp only
  have he : Finset.filter (fun i => table3Read (affineControlArray3 D L W d a) (i 0) (i 1) (i 2) < 0)
      (ratBoxIndices 3 d) = Finset.filter (fun i => affineIntControl 3 D L W d a i < 0)
      (ratBoxIndices 3 d) := by
    ext i
    simp only [Finset.mem_filter]
    by_cases hi : i∈ratBoxIndices 3 d
    · rw [affineControlArray3_eq _ _ _ _ _ _ hi]
    · simp [hi]
  simp only [he]

#print axioms QuantumFormalizations.HammingBound.fastCheckAffine3_eq
end QuantumFormalizations.HammingBound

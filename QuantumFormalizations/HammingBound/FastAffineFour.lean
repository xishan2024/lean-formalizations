module

public import QuantumFormalizations.HammingBound.FastAffineThree
public import Mathlib.Tactic

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

def dropFin4 {R : Type*} (f : Fin 4 → R) : Fin 3 → R := fun j => f j.succ

private def vec4Embed : (ℕ × (Fin 3 → ℕ)) ↪ (Fin 4 → ℕ) :=
  ⟨fun a => Matrix.vecCons a.1 a.2, by
    intro a b h
    apply Prod.ext (congrFun h 0)
    funext i
    exact congrFun h i.succ⟩

private theorem ratBox4_eq (d : Fin 4 → ℕ) :
    ((Finset.range (d 0+1)).product (ratBoxIndices 3 (dropFin4 d))).map vec4Embed =
      ratBoxIndices 4 d := by
  ext f
  unfold ratBoxIndices
  rw [Finset.mem_map,Fintype.mem_piFinset]
  constructor
  · rintro ⟨⟨a,b⟩,h,rfl⟩
    have h := Finset.mem_product.mp h
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h.1
    · exact Fintype.mem_piFinset.mp h.2 j
  · intro h
    refine ⟨(f 0,dropFin4 f),Finset.mem_product.mpr ⟨h 0,?_⟩,?_⟩
    · exact Fintype.mem_piFinset.mpr (fun j => h j.succ)
    · funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl

theorem ratBox_sum4 {R : Type*} [AddCommMonoid R] (d : Fin 4 → ℕ) (f : (Fin 4 → ℕ) → R) :
    (∑ k ∈ ratBoxIndices 4 d, f k) =
      ∑ a ∈ Finset.range (d 0+1), ∑ b ∈ ratBoxIndices 3 (dropFin4 d),
        f (Matrix.vecCons a b) := by
  rw [←ratBox4_eq,Finset.sum_map]
  exact Finset.sum_product _ _ _

def affineCache4 (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ) :
    Array (Array (Array (Array ℤ))) :=
  Array.ofFn (fun k : Fin (d 0+1) =>
    affineControlArray3 (dropFin4 D) (dropFin4 L) (dropFin4 W) (dropFin4 d)
      (fun b => a (Matrix.vecCons k.val b)))

def cachedAffine4At (D L W d : Fin 4 → ℕ)
    (t : Array (Array (Array (Array ℤ)))) (i : Fin 4 → ℕ) : ℤ :=
  ∑ k ∈ Finset.range (d 0+1),
    affineIntWeight (D 0) (L 0) (W 0) (d 0) (i 0) k *
      table3Read (t[k]?.getD #[]) (i 1) (i 2) (i 3)

theorem cachedAffine4At_eq (D L W d i : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ)
    (hi : i∈ratBoxIndices 4 d) :
    cachedAffine4At D L W d (affineCache4 D L W d a) i = affineIntControl 4 D L W d a i := by
  have htail : dropFin4 i∈ratBoxIndices 3 (dropFin4 d) := by
    exact Fintype.mem_piFinset.mpr (fun j => Fintype.mem_piFinset.mp hi j.succ)
  unfold cachedAffine4At affineIntControl tensorAffineIntWeight
  rw [ratBox_sum4]
  apply Finset.sum_congr rfl
  intro k hk
  have hK := Finset.mem_range.mp hk
  simp only [affineCache4,Array.getElem?_ofFn,dif_pos hK,Option.getD_some]
  have he := affineControlArray3_eq (dropFin4 D) (dropFin4 L) (dropFin4 W)
    (dropFin4 d) (dropFin4 i) (fun b => a (Matrix.vecCons k b)) htail
  change (_ : ℤ)*table3Read _ ((dropFin4 i) 0) ((dropFin4 i) 1) ((dropFin4 i) 2)=_
  rw [he]
  unfold affineIntControl tensorAffineIntWeight
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [Fin.prod_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,dropFin4]
  ring

def fastCheckAffine4 (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ) : Bool :=
  let A := affineCache4 D L W d a
  decide ((Finset.filter (fun i => cachedAffine4At D L W d A i < 0) (ratBoxIndices 4 d)).card = 0)

theorem fastCheckAffine4_eq (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ) :
    fastCheckAffine4 D L W d a = checkAffineIntControls 4 D L W d a := by
  unfold fastCheckAffine4 checkAffineIntControls
  dsimp only
  have he : Finset.filter (fun i => cachedAffine4At D L W d (affineCache4 D L W d a) i < 0)
      (ratBoxIndices 4 d) = Finset.filter (fun i => affineIntControl 4 D L W d a i < 0)
      (ratBoxIndices 4 d) := by
    ext i
    simp only [Finset.mem_filter]
    by_cases hi : i∈ratBoxIndices 4 d
    · rw [cachedAffine4At_eq _ _ _ _ _ _ hi]
    · simp [hi]
  simp only [he]

#print axioms QuantumFormalizations.HammingBound.fastCheckAffine4_eq
end QuantumFormalizations.HammingBound

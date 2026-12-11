module

public import QuantumFormalizations.HammingBound.FastAffineFour

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

/-- Affine Bernstein transformation matrices are reused across all slices. -/
@[noinline] def bernWeightTable (D L W d : ℕ) : Array (Array ℤ) :=
  Array.ofFn (fun i : Fin (d+1) =>
    Array.ofFn (fun k : Fin (d+1) => affineIntWeight D L W d i k))

def bernGetWeight (D L W d : ℕ) (T : Array (Array ℤ)) (i k : ℕ) : ℤ :=
  if i≤d ∧ k≤d then ((T[i]?.getD #[])[k]?.getD 0)
  else affineIntWeight D L W d i k

theorem bernGetWeight_eq (D L W d i k : ℕ) :
    bernGetWeight D L W d (bernWeightTable D L W d) i k = affineIntWeight D L W d i k := by
  unfold bernGetWeight
  split
  · rename_i h
    have hi : i<d+1 := by omega
    have hk : k<d+1 := by omega
    simp [bernWeightTable, Array.getElem?_eq_getElem, hi, hk]
  · rfl

def cachedWeightsControlArray3 (D L W d : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ) :
    Array (Array (Array ℤ)) :=
  let T0 := bernWeightTable (D 0) (L 0) (W 0) (d 0)
  let T1 := bernWeightTable (D 1) (L 1) (W 1) (d 1)
  let T2 := bernWeightTable (D 2) (L 2) (W 2) (d 2)
  let b := table3 d fun i v w =>
    ∑ u ∈ Finset.range (d 0+1), a ![u,v,w]*bernGetWeight (D 0) (L 0) (W 0) (d 0) T0 i u
  let c := table3 d fun i j w =>
    ∑ v ∈ Finset.range (d 1+1), table3Read b i v w*bernGetWeight (D 1) (L 1) (W 1) (d 1) T1 j v
  table3 d fun i j k =>
    ∑ w ∈ Finset.range (d 2+1), table3Read c i j w*bernGetWeight (D 2) (L 2) (W 2) (d 2) T2 k w

private theorem cachedWeightsControlArray3_eq (D L W d : Fin 3 → ℕ)
    (a : (Fin 3 → ℕ) → ℤ) :
    cachedWeightsControlArray3 D L W d a = affineControlArray3 D L W d a := by
  unfold cachedWeightsControlArray3 affineControlArray3
  dsimp only
  simp only [bernGetWeight_eq]

def cachedWeightsAffine4 (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ) :
    Array (Array (Array (Array ℤ))) :=
  Array.ofFn (fun k : Fin (d 0+1) =>
    cachedWeightsControlArray3 (dropFin4 D) (dropFin4 L) (dropFin4 W) (dropFin4 d)
      (fun b => a (Matrix.vecCons k.val b)))

private theorem cachedWeightsAffine4_eq (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ) :
    cachedWeightsAffine4 D L W d a = affineCache4 D L W d a := by
  simp only [cachedWeightsAffine4, affineCache4, cachedWeightsControlArray3_eq]

def fastCheckSharedWeights4 (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ) : Bool :=
  let A := cachedWeightsAffine4 D L W d a
  let T := bernWeightTable (D 0) (L 0) (W 0) (d 0)
  decide ((Finset.filter (fun i =>
    (∑ k ∈ Finset.range (d 0+1),
      bernGetWeight (D 0) (L 0) (W 0) (d 0) T (i 0) k *
        table3Read (A[k]?.getD #[]) (i 1) (i 2) (i 3)) < 0) (ratBoxIndices 4 d)).card = 0)

theorem fastCheckSharedWeights4_eq (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ) :
    fastCheckSharedWeights4 D L W d a = fastCheckAffine4 D L W d a := by
  unfold fastCheckSharedWeights4 fastCheckAffine4 cachedAffine4At
  dsimp only
  simp only [bernGetWeight_eq, cachedWeightsAffine4_eq]

#print axioms fastCheckSharedWeights4_eq
end QuantumFormalizations.HammingBound

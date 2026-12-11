module

public import QuantumFormalizations.HammingBound.AffineKernelLiteEquivalence
public import QuantumFormalizations.HammingBound.AffineKernelLiteMemoCore

@[expose] public section

namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

private theorem liteMemoRead_eq (d : Fin 3 → ℕ) (a : (Fin 3 → ℕ) → ℤ)
    (b : Fin 3 → ℕ) (hb : b ∈ ratBoxIndices 3 d) :
    HammingKernelLite.affineMemoRead (HammingKernelLite.affineMemoTable3 d a) b = a b := by
  have h (j : Fin 3) : b j ≤ d j :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp ((Fintype.mem_piFinset.mp hb) j))
  have he : HammingKernelLite.vec3 (b 0) (b 1) (b 2) = b := by
    funext j
    fin_cases j <;> rfl
  change table3Read (table3 d (fun u v w => a (HammingKernelLite.vec3 u v w)))
    (b 0) (b 1) (b 2) = a b
  rw [table3_read _ _ _ _ _ (h 0) (h 1) (h 2),he]

private theorem checkAffineSlab3Skip_congr (D L W d : Fin 3 → ℕ) (a b : (Fin 3 → ℕ) → ℤ)
    (i : ℕ) (hi : i ≤ d 0) (hab : ∀ v ∈ ratBoxIndices 3 d, a v = b v) :
    checkAffineSlab3Skip D L W d a i = checkAffineSlab3Skip D L W d b i := by
  have eqAt (j k : ℕ) (hj : j ≤ d 1) (hk : k ≤ d 2) :
      affineTableRead2 (affineSlab3Skip D L W d a i) j k =
        affineTableRead2 (affineSlab3Skip D L W d b i) j k := by
    rw [affineSlab3Skip_read _ _ _ _ _ _ _ _ hi hj hk,
      affineSlab3Skip_read _ _ _ _ _ _ _ _ hi hj hk]
    let v : Fin 3 → ℕ := ![i,j,k]
    have hv : v ∈ ratBoxIndices 3 d := by
      apply Fintype.mem_piFinset.mpr
      intro q
      have h0 := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi)
      have h1 := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)
      have h2 := Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hk)
      fin_cases q
      · exact h0
      · exact h1
      · exact h2
    change table3Read (affineControlArray3 D L W d a) (v 0) (v 1) (v 2) =
      table3Read (affineControlArray3 D L W d b) (v 0) (v 1) (v 2)
    rw [affineControlArray3_eq _ _ _ _ _ _ hv,affineControlArray3_eq _ _ _ _ _ _ hv]
    unfold affineIntControl
    apply Finset.sum_congr rfl
    intro x hx
    rw [hab x hx]
  apply Bool.eq_iff_iff.mpr
  unfold checkAffineSlab3Skip
  dsimp only
  simp only [List.all_eq_true]
  constructor <;> intro h j hj k hk
  · rw [← eqAt j k (Nat.lt_succ_iff.mp (List.mem_range.mp hj))
      (Nat.lt_succ_iff.mp (List.mem_range.mp hk))]
    exact h j hj k hk
  · rw [eqAt j k (Nat.lt_succ_iff.mp (List.mem_range.mp hj))
      (Nat.lt_succ_iff.mp (List.mem_range.mp hk))]
    exact h j hj k hk

theorem affineKernelLite_memo_check4_eq (D L W d : Fin 4 → ℕ) (a : (Fin 4 → ℕ) → ℤ)
    (i j : ℕ) (hj : j ≤ d 1) (M : Array (Array (Array ℤ))) (hM :
      HammingKernelLite.affineMemoTable3 (HammingKernelLite.dropFin4 d)
        (HammingKernelLite.affineFirstCoeff4Skip D L W d a i) = M) :
    HammingKernelLite.checkAffineSlab3Skip (HammingKernelLite.dropFin4 D)
      (HammingKernelLite.dropFin4 L) (HammingKernelLite.dropFin4 W)
      (HammingKernelLite.dropFin4 d) (HammingKernelLite.affineMemoRead M) j =
    HammingKernelLite.checkAffineSlab4Skip D L W d a i j := by
  unfold HammingKernelLite.checkAffineSlab4Skip
  rw [affineKernelLite_check3_eq,affineKernelLite_check3_eq]
  apply checkAffineSlab3Skip_congr _ _ _ _ _ _ _ hj
  intro b hb
  rw [← hM]
  exact liteMemoRead_eq _ _ b hb

#print axioms affineKernelLite_memo_check4_eq
end QuantumFormalizations.HammingBound
AffineKernelLiteMemoEqualityProbe pid=76 first=0.97 last=8.66 peak_rss_kib=1473088
elapsed=8.81 leaf_concurrency=1 lean_concurrency=1 concurrent_leaf_peak_kib=1473088 exit=0
AffineKernelLiteMemoSignProbe pid=77 first=0.92 last=3.28 peak_rss_kib=683364
elapsed=3.43 leaf_concurrency=1 lean_concurrency=1 concurrent_leaf_peak_kib=683364 exit=0

module

public import QuantumFormalizations.HammingBound.JacobiChain
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! Exact separated-coordinate expansion, using powers of the two commuting
budget shifts. This is the local-type sum underlying (S63) and (S64). -/
namespace QuantumFormalizations.HammingBound
open scoped BigOperators

private abbrev FType := ℤ → ℤ → ℤ
private abbrev Operator := Module.End ℤ FType

private def shift (a b : ℤ) : Operator where
  toFun F u v := F (u-a) (v-b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem shift_apply (F : FType) (a b u v : ℤ) :
    shift a b F u v = F (u-a) (v-b) := rfl

private theorem shift_mul (a b c d : ℤ) : shift a b * shift c d = shift (a+c) (b+d) := by
  ext F u v
  simp only [Module.End.mul_apply,shift_apply]
  congr 1 <;> omega

private theorem shift_commute (a b c d : ℤ) : Commute (shift a b) (shift c d) := by
  show shift a b * shift c d = shift c d * shift a b
  rw [shift_mul,shift_mul,add_comm a c,add_comm b d]

private theorem shift_pow (a b : ℤ) (n : ℕ) :
    shift a b ^ n = shift ((n:ℤ)*a) ((n:ℤ)*b) := by
  induction n with
  | zero =>
    ext F u v
    simp [shift_apply]
  | succ n ih =>
    rw [pow_succ,ih,shift_mul]
    push_cast
    congr 1 <;> ring

private def readAt (F : FType) (a b : ℤ) : Operator →+ ℤ where
  toFun L := L F a b
  map_zero' := rfl
  map_add' _ _ := rfl

private def stepOp (k : ℕ) : Operator :=
  (k:ℤ) • shift 1 1 + (shift 1 0 + shift 0 1)

private theorem stepOp_apply (k : ℕ) (F : FType) (a b : ℤ) :
    stepOp k F a b = step k true F a b := by
  change (k:ℤ)*F (a-1) (b-1) + (F (a-1) (b-0) + F (a-0) (b-1)) = _
  simp [step]
  ring

private theorem trueWalk_eq_pow (k n : ℕ) (F : FType) (a b : ℤ) :
    walk k F (List.replicate n true) a b = ((stepOp k)^n) F a b := by
  induction n generalizing a b with
  | zero => simp [walk]
  | succ n ih =>
    simp only [List.replicate_succ,walk,pow_succ',Module.End.mul_apply, stepOp_apply, ih, step, ↓reduceIte]

private theorem separated_base_pow (n : ℕ) (F : FType) (a b : ℤ) :
    ((shift 1 0 + shift 0 1)^n) F a b =
      ∑ p ∈ Finset.range (n+1), (n.choose p:ℤ)*F (a-p) (b-(n-p:ℕ)) := by
  change readAt F a b ((shift 1 0 + shift 0 1)^n) = _
  rw [(shift_commute 1 0 0 1).add_pow,map_sum]
  apply Finset.sum_congr rfl
  intro p hp
  unfold readAt
  simp [shift_pow,shift_mul,shift_apply,nsmul_eq_mul]

theorem trueWalk_localTypes (k s : ℕ) (F : ℤ → ℤ → ℤ) (a b : ℤ) :
    walk k F (List.replicate s true) a b =
      ∑ c ∈ Finset.range (s+1), ((s.choose c:ℤ)*(k:ℤ)^c) *
        ∑ p ∈ Finset.range (s-c+1), ((s-c).choose p:ℤ) *
          F (a-c-p) (b-c-(s-c-p:ℕ)) := by
  rw [trueWalk_eq_pow]
  change readAt F a b ((stepOp k)^s) = _
  unfold stepOp
  have h : Commute ((k:ℤ) • shift 1 1) (shift 1 0+shift 0 1) :=
    (((shift_commute 1 1 1 0).add_right (shift_commute 1 1 0 1)).symm.smul_right (k:ℤ)).symm
  rw [h.add_pow,map_sum]
  apply Finset.sum_congr rfl
  intro c hc
  change (((k:ℤ) • shift 1 1)^c*(shift 1 0+shift 0 1)^(s-c)*
      (↑(s.choose c):Operator)) F a b = _
  rw [smul_pow,shift_pow]
  simp only [one_mul,mul_one,Module.End.mul_apply,Module.End.natCast_apply,LinearMap.smul_apply,
    shift_apply,Pi.smul_apply]
  rw [map_nsmul]
  simp only [Pi.smul_apply,nsmul_eq_mul,zsmul_eq_mul]
  rw [separated_base_pow]
  push_cast
  ring

private theorem walk_append_op (k : ℕ) (F : FType) (xs ys : List Bool)
    (a b : ℤ) :
    walk k F (xs++ys) a b = walk k (walk k F ys) xs a b := by
  induction xs generalizing a b with
  | nil => rfl
  | cons c xs ih => cases c <;> simp [walk,step,ih]

/-- Exact shell count with coincident centres, when the two budgets agree.
For unequal budgets the exact count vanishes. -/
theorem exactCount_aligned (k n : ℕ) (a b : ℤ) :
    exactCount k (List.replicate n false) a b =
      if a=b then alignedVolume k n a - alignedVolume k n (a-1) else 0 := by
  induction n generalizing a b with
  | zero =>
    simp only [List.replicate_zero, exactCount, walk, alignedVolume,lloydAt,distanceMask,
      List.nil_append,Nat.sub_zero,lloyd]
    split <;> split <;> try omega
  | succ n ih =>
    rw [List.replicate_succ]
    change exactCount k (List.replicate n false) a b +
      ((k:ℤ)+1)*exactCount k (List.replicate n false) (a-1) (b-1) = _
    rw [ih,ih]
    by_cases h : a=b
    · subst b
      simp only [↓reduceIte]
      rw [alignedVolume_succ k n a, alignedVolume_succ k n (a-1)]
      ring
    · have h' : a-1≠b-1 := by omega
      simp [h,h']

/-- Exact two-budget intersection via the local multiplicities. -/
theorem overlapAt_localTypes (k n s : ℕ) (a b : ℤ) :
    overlapAt k n s a b =
      ∑ c ∈ Finset.range (s+1), ((s.choose c:ℤ)*(k:ℤ)^c) *
        ∑ p ∈ Finset.range (s-c+1), ((s-c).choose p:ℤ) *
          alignedVolume k (n-s) (min (a-c-p) (b-c-(s-c-p:ℕ))) := by
  change walk k (fun x y => if 0 ≤ x ∧ 0 ≤ y then 1 else 0)
    (List.replicate s true ++ List.replicate (n-s) false) a b = _
  rw [walk_append_op]
  change walk k (ballCount k (List.replicate (n-s) false)) (List.replicate s true) a b = _
  simp only [trueWalk_localTypes, ballCount_aligned]

/-- Exact balanced-shell count with the same separated-coordinate weights. -/
theorem balancedCoefficient_localTypes (k n s : ℕ) (a b : ℤ) :
    balancedCoefficient k n s a b =
      ∑ c ∈ Finset.range (s+1), ((s.choose c:ℤ)*(k:ℤ)^c) *
        ∑ p ∈ Finset.range (s-c+1), ((s-c).choose p:ℤ) *
          (if a-c-p=b-c-(s-c-p:ℕ) then
            alignedVolume k (n-s-1) (a-c-p) -
              alignedVolume k (n-s-1) (a-c-p-1) else 0) := by
  change walk k (fun x y => if x = 0 ∧ y = 0 then 1 else 0)
    (List.replicate s true ++ List.replicate (n-s-1) false) a b = _
  rw [walk_append_op]
  change walk k (exactCount k (List.replicate (n-s-1) false)) (List.replicate s true) a b = _
  simp only [trueWalk_localTypes, exactCount_aligned]

#print axioms QuantumFormalizations.HammingBound.overlapAt_localTypes
#print axioms QuantumFormalizations.HammingBound.balancedCoefficient_localTypes
#print axioms QuantumFormalizations.HammingBound.trueWalk_localTypes
end QuantumFormalizations.HammingBound

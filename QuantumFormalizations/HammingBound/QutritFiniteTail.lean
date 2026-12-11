module

public import QuantumFormalizations.HammingBound.QutritFiniteCore

@[expose] public section

namespace QuantumFormalizations.HammingBound

def trimmedOverlap (n t j : ℕ) : ℤ → ℤ :=
  let arr := (fastOverlapSuffix 7 n t (2*t+1-j)).toArray
  fun r => if 0≤r ∧ r≤(n:ℤ) then arr[r.toNat-j]?.getD 0 else 0

theorem trimmedOverlap_eq (n t j : ℕ) (hj : j≤2*t+1)
    (r : ℤ) (hr : (j:ℤ)≤r ∨ r<0) :
    trimmedOverlap n t j r=fastQutritOverlap n t r := by
  unfold trimmedOverlap fastQutritOverlap
  split
  · rename_i h
    have hrn : j≤r.toNat := by omega
    by_cases hrt : r.toNat≤2*t+1
    · simpa only [List.getElem?_toArray,
          show 2*t+1-(2*t+1-j)+(r.toNat-j)=r.toNat by omega] using
        fastOverlapSuffix_eq 7 n t (2*t+1-j) (r.toNat-j) (by omega) (by omega)
    · have hl (k : ℕ) : (fastOverlapSuffix 7 n t k).length=k+1 := by
        induction k with
        | zero => rfl
        | succ k ih => simp [fastOverlapSuffix,ih]
      have he : (fastOverlapSuffix 7 n t (2*t+1-j))[r.toNat-j]?=none :=
        List.getElem?_eq_none (by rw [hl]; omega)
      simp [fastOverlap,show 2*t+1-r.toNat=0 by omega,he]
  · rfl

def trimmedDefect (n t j : ℕ) : ℕ → ℤ :=
  let C := trimmedOverlap n t j
  let V : ℤ := fastBinomialVolume 8 n t
  fun s => fastQutritDefectWith n t s V C

theorem trimmedDefect_eq (n t j s : ℕ) (hj : j≤2*t+1) (hs : j=0 ∨ j+2≤s) :
    trimmedDefect n t j s=fastQutritDefectNine n t s := by
  unfold trimmedDefect fastQutritDefectWith fastQutritDefectNine fastQutritGammaNine
    fastQutritAdj
  have he (r : ℤ) (hr : (s:ℤ)-2≤r) :
      trimmedOverlap n t j r=fastQutritOverlap n t r :=
    trimmedOverlap_eq n t j hj r (by omega)
  simp only [he _ (by omega : (s:ℤ)-2≤s),
    he _ (by omega : (s:ℤ)-2≤(s:ℤ)-1),
    he _ (by omega : (s:ℤ)-2≤(s:ℤ)+1),
    he _ (by omega : (s:ℤ)-2≤(s:ℤ)-1-1),
    he _ (by omega : (s:ℤ)-2≤(s:ℤ)-1+1),
    he _ (by omega : (s:ℤ)-2≤(s:ℤ)+1-1),
    he _ (by omega : (s:ℤ)-2≤(s:ℤ)+1+1)]

def finiteBridgeStart (t : ℕ) : ℕ :=
  if t<100 then 0 else 2*t-((29*t-1)/200)-2

theorem finiteBridgeStart_le (t : ℕ) : finiteBridgeStart t≤2*t+1 := by
  unfold finiteBridgeStart
  split <;> omega

theorem finiteBridgeStart_compatible (t s : ℕ) (hs : finiteShellValid t s) :
    finiteBridgeStart t=0 ∨ finiteBridgeStart t+2≤s := by
  unfold finiteBridgeStart
  split
  · exact Or.inl rfl
  · unfold finiteShellValid at hs
    rcases hs with ⟨_,_,ht|ht⟩
    · omega
    · omega

def trimmedCheckRadius (t : ℕ) : Bool :=
  (List.range (5*t+2)).all (fun n => if bridgeValid t n then
    let eval := trimmedDefect n t (finiteBridgeStart t)
    (List.range (2*t+1)).all (fun s => if finiteShellValid t s then decide (0≤eval s) else true)
    else true)

theorem trimmedCheckRadius_eq (t : ℕ) : trimmedCheckRadius t=finiteQutritCheckRadius t := by
  unfold trimmedCheckRadius finiteQutritCheckRadius
  congr 1
  funext n
  split
  · dsimp only
    congr 1
    funext s
    split
    · rename_i hs
      rw [trimmedDefect_eq n t _ s (finiteBridgeStart_le t) (finiteBridgeStart_compatible t s hs),
        fastQutritDefectCached_eq]
    · rfl
  · rfl

def trimmedCheckBlock (start len : ℕ) : Bool :=
  (List.range len).all (fun i => trimmedCheckRadius (start+i))

theorem trimmedCheckBlock_eq (start len : ℕ) :
    trimmedCheckBlock start len=finiteQutritCheckBlock start len := by
  simp only [trimmedCheckBlock,finiteQutritCheckBlock,trimmedCheckRadius_eq]

#print axioms QuantumFormalizations.HammingBound.trimmedCheckBlock_eq
end QuantumFormalizations.HammingBound

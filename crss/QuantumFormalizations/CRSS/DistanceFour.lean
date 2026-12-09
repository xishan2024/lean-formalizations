import QuantumFormalizations.CRSS.DistanceFourLargeRows
import QuantumFormalizations.CRSS.DistanceFourHigh
import QuantumFormalizations.CRSS.DistanceFourShort
import QuantumFormalizations.CRSS.DistanceThree

open scoped BigOperators
namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0
set_option maxRecDepth 4096

noncomputable def q4 (n : Nat) : ℝ := ((d4formula n).1:ℝ)/(d4formula n).2
noncomputable def W4 {n : Nat} (d : D4Data) : Coefficients n := fun i => d4CertW d i
noncomputable def H4 {n : Nat} (d : D4Data) : Coefficients n := fun i => d4CertH d i
noncomputable def A4 {n : Nat} (d : D4Data) : Coefficients n :=
  fun i => (massAt d.a i:ℝ)/d.D

private theorem ints_as_range (n : Nat) (f : Nat → Int) :
    intSum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [intSum]
  | succ n ih => rw [Finset.sum_range_succ, ← ih]; simp [intSum,List.range_succ,List.sum_append]

private theorem w4_zero {d : D4Data} (hd : d.w.length=4) {i : Nat} (hi : 4≤i) :
    d4CertW d i=0 := by
  unfold d4CertW
  rw [List.getElem?_eq_none (hd ▸ hi)]
  rfl

private theorem h4_zero {d : D4Data} (hd : d.h.length=4) {i : Nat} (hi : 4≤i) :
    d4CertH d i=0 := by
  unfold d4CertH
  rw [List.getElem?_eq_none (hd ▸ hi)]
  rfl

private theorem sixF_real {n : Nat} (hn : 10≤n) (d : D4Data)
    (hw : d.w.length=4) (hh : d.h.length=4) (i : Fin (n+1)) :
    (d4CertSixF n d i:ℝ) =
      6*∑ j : Fin (n+1), (W4 d j*(kraw n j i:ℝ)-H4 d j*((kraw n j i:ℝ)*paritySign i)) := by
  unfold d4CertSixF W4 H4
  rw [ints_as_range,Int.cast_sum,
    Fin.sum_univ_eq_sum_range (fun j : Nat =>
      (d4CertW d j:ℝ)*(kraw n j i:ℝ)-(d4CertH d j:ℝ)*((kraw n j i:ℝ)*(paritySign i:ℝ))) (n+1),
    Finset.mul_sum]
  trans ∑ j ∈ Finset.range 4,
      6*((d4CertW d j:ℝ)*(kraw n j i:ℝ)-
        (d4CertH d j:ℝ)*((kraw n j i:ℝ)*(paritySign i:ℝ)))
  · apply Finset.sum_congr rfl
    intro j hj
    rw [sixKraw_exact (Nat.le_of_lt_succ i.isLt) (Finset.mem_range.mp hj)]
    push_cast
    ring
  · apply Finset.sum_subset (fun j hj => Finset.mem_range.mpr (by have h := Finset.mem_range.mp hj; omega))
    intro j _ hj
    have h : 4≤j := Nat.le_of_not_gt (fun hh => hj (Finset.mem_range.mpr hh))
    rw [w4_zero hw h,h4_zero hh h]
    simp

private theorem cert_ordinary_real {n : Nat} (d : D4Data) (j : Fin (n+1)) (hd : 0<d.D)
    (hs : ∀ p ∈ d.a, p.1≤n) :
    (d.D:ℝ)*transform n (A4 d) j = (certOrd4 n d j:ℝ) := by
  have he := weighted_mass n d.a (kraw n j) hs
  have hR : (∑ i : Fin (n+1), (massAt d.a i:ℝ)*(kraw n j i:ℝ)) =
      (certOrd4 n d j:ℝ) := by exact_mod_cast he
  rw [← hR]
  simp only [transform,Finset.mul_sum,A4]
  apply Finset.sum_congr rfl
  intro i _
  have hc : (d.D:ℝ)≠0 := by exact_mod_cast (ne_of_gt hd)
  field_simp [hc]
  <;> ring

private theorem cert_shadow_real {n : Nat} (d : D4Data) (j : Fin (n+1)) (hd : 0<d.D)
    (hs : ∀ p ∈ d.a, p.1≤n) :
    (d.D:ℝ)*shadow n (A4 d) j = (certSha4 n d j:ℝ) := by
  have he : (∑ i : Fin (n+1), massAt d.a i*(paritySign i*kraw n j i)) =
      certSha4 n d j := by
    unfold certSha4
    rw [weighted_mass n d.a (fun i => paritySign i*kraw n j i) hs]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p _
    rcases p with ⟨i,m⟩
    dsimp
    ring
  have hR : (∑ i : Fin (n+1), (massAt d.a i:ℝ)*((paritySign i:ℝ)*(kraw n j i:ℝ))) =
      (certSha4 n d j:ℝ) := by exact_mod_cast he
  rw [← hR]
  simp only [shadow,transform,alternate,Finset.mul_sum,A4]
  apply Finset.sum_congr rfl
  intro i _
  have hc : (d.D:ℝ)≠0 := by exact_mod_cast (ne_of_gt hd)
  field_simp [hc]
  <;> ring

private theorem cert_low4 {n : Nat} {d : D4Data} (hd : 0<d.D)
    (h0 : massAt d.a 0=d.D) (hM : 0<certMass4 d)
    (hS : ∀ p ∈ d.a, p.1≤n ∧ 0≤p.2)
    (hLow : ∀ j<4, j≤n →
      d.D*certOrd4 n d j = certMass4 d*massAt d.a j ∧ 0≤certSha4 n d j) :
    let a : Coefficients n := A4 d
    let q := (certMass4 d:ℝ)/d.D
    0<q ∧ a 0=1 ∧ (∀ i, 0≤a i) ∧
      (∀ i, i.val<4 → transform n a i = q*a i ∧ 0≤shadow n a i) := by
  dsimp only
  have hdR : 0 < (d.D:ℝ) := by exact_mod_cast hd
  have hz : 0<(certMass4 d:ℝ) := by exact_mod_cast hM
  have hnz := ne_of_gt hdR
  refine ⟨div_pos hz hdR,?_,?_,?_⟩
  · change (massAt d.a 0:ℝ)/(d.D:ℝ)=1
    rw [h0,div_self hnz]
  · intro i
    have hm := massAt_nonneg d.a i (fun p hp => (hS p hp).2)
    exact div_nonneg (by exact_mod_cast hm) hdR.le
  · intro i hi
    have h := hLow i hi (Nat.le_of_lt_succ i.isLt)
    have hS' := fun p hp => (hS p hp).1
    constructor
    · have hRe : (d.D:ℝ)*(certOrd4 n d i:ℝ) =
          (certMass4 d:ℝ)*(massAt d.a i:ℝ) := by exact_mod_cast h.1
      have hD2 := mul_pos hdR hdR
      apply mul_left_cancel₀ (ne_of_gt hD2)
      rw [mul_assoc,cert_ordinary_real d i hd hS']
      change _ = (d.D:ℝ)*d.D*((certMass4 d:ℝ)/d.D*((massAt d.a i:ℝ)/d.D))
      have hh : (d.D:ℝ)*d.D*((certMass4 d:ℝ)/d.D*((massAt d.a i:ℝ)/d.D)) =
          (certMass4 d:ℝ)*(massAt d.a i:ℝ) := by field_simp [hnz] <;> ring
      rwa [hh]
    · have hR : 0≤(certSha4 n d i:ℝ) := by exact_mod_cast h.2
      rw [← cert_shadow_real d i hd hS'] at hR
      exact nonneg_of_mul_nonneg_right hR hdR

private theorem finite_data4 {n : Nat} (hn : 10≤n) (hN : n<512) :
    d4LocalCheck n=true := by
  have hi : n-10<502 := by omega
  have h := List.all_eq_true.mp d4_small_certificates (n-10) (List.mem_range.mpr hi)
  rwa [Nat.sub_add_cancel hn] at h

private theorem d4row_spec {n : Nat} {d : D4Data} {q : Int}
    (h : d4rowCheck n d q=true) (i : Fin (n+1)) :
    q*massAt d.a i≤d.D*certOrd4 n d i ∧
    ((i.val<4) → d.D*certOrd4 n d i=q*massAt d.a i) ∧ 0≤certSha4 n d i := by
  have h := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr i.isLt))
  change _ ∧ _ ∧ _ at h
  have hb (k : Nat) : (krawColumn n k).toArray[i.val]! = kraw n i k := by
    rw [List.getElem!_toArray]
    exact List.getElem!_eq_getElem?_getD
  simp only [List.map_map, Function.comp_def, hb, sub_nonneg, sub_eq_zero] at h
  exact h

/-- Real dual consequences shared by the finite and all-length certificates. -/
theorem use_d4_dual {n : Nat} (hn : 10≤n) (d : D4Data) (hd : 0<d.D)
    (hw : d.w.length=4) (hh : d.h.length=4) (hW0 : 0<d4CertW d 0)
    (hW : ∀ i : Fin (n+1), 0≤d4CertW d i)
    (hH : ∀ i : Fin (n+1), 0≤d4CertH d i)
    (hL : ∀ i : Fin (n+1), 0≤d4CertSlack n d (certMass4 d) i)
    (hL' : ∀ i : Fin (n+1), 0<i.val → i.val<4 → 0<d4CertSlack n d (certMass4 d) i)
    (he : (certMass4 d:ℝ)/d.D = q4 n) :
    (∀ q a, FeasibleQ n 4 q a → q4 n≤q) ∧
    (∀ a, FeasibleQ n 4 (q4 n) a → Pure n 4 a) := by
  have hdR : 0 < (d.D:ℝ) := by exact_mod_cast hd
  have hs (i : Fin (n+1)) :
      6*(d.D:ℝ)*dualSlack n (q4 n) (W4 d) (H4 d) i =
        (d4CertSlack n d (certMass4 d) i:ℝ) := by
    unfold d4CertSlack dualSlack
    push_cast
    rw [sixF_real hn d hw hh i,← he]
    unfold W4
    field_simp [ne_of_gt hdR]
    <;> ring
  have hsl (i : Fin (n+1)) : 0 ≤ dualSlack n (q4 n) (W4 d) (H4 d) i := by
    apply nonneg_of_mul_nonneg_right _ (show 0<6*(d.D:ℝ) by positivity)
    rw [hs]
    exact_mod_cast hL i
  have hpos (i : Fin (n+1)) (h1:0<i.val) (h2:i.val<4) :
      0<dualSlack n (q4 n) (W4 d) (H4 d) i := by
    apply pos_of_mul_pos_right _ (show 0≤6*(d.D:ℝ) by positivity)
    rw [hs]
    exact_mod_cast hL' i h1 h2
  have hww (i : Fin (n+1)) (hi : 4≤i.val) : W4 d i=0 := by
    unfold W4
    rw [w4_zero hw hi,Int.cast_zero]
  have hwR (i : Fin (n+1)) : 0≤W4 d i := by
    change 0≤(d4CertW d i:ℝ)
    exact_mod_cast hW i
  have hhR (i : Fin (n+1)) : 0≤H4 d i := by
    change 0≤(d4CertH d i:ℝ)
    exact_mod_cast hH i
  have hw0 : 0<W4 d (0:Fin (n+1)) := by
    change 0<(d4CertW d 0:ℝ)
    exact_mod_cast hW0
  exact ⟨fun _ _ h => certified_optimum_lower_bound h hww hwR hw0 hhR hsl,
    fun _ h => certified_optimum_pure h hww hhR hsl hpos⟩

private theorem table_cast4 {n : Nat} {d : D4Data} (hd : 0<d.D) (hf : 0<(d4formula n).2)
    (h : certMass4 d*(d4formula n).2 = d.D*(d4formula n).1) :
    (certMass4 d:ℝ)/d.D = q4 n := by
  unfold q4
  apply (div_eq_div_iff (by exact_mod_cast (ne_of_gt hd)) (by exact_mod_cast (ne_of_gt hf))).mpr
  rw [mul_comm ((d4formula n).1:ℝ)]
  exact_mod_cast h

/-- Exact attained optimum and strong purity on the full finite portion of the proof. -/
theorem distance_four_finite {n : Nat} (hn : 10≤n) (hN : n<512) :
    (∃ a, FeasibleQ n 4 (q4 n) a) ∧
    q4 n < (2:ℝ)^n ∧ (∀ q a, FeasibleQ n 4 q a → q4 n≤q) ∧
      (∀ a, FeasibleQ n 4 (q4 n) a → Pure n 4 a) := by
  let d := d4data n
  obtain ⟨hA,hB⟩ := Bool.and_eq_true_iff.mp (finite_data4 hn hN)
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hA
  obtain ⟨hd,_,hF,hM,hTable,hUpper,h0,hW0,hw,hh,hSupport⟩ := of_decide_eq_true h1
  have hS p (hp:p∈d.a) : p.1≤n ∧ 0≤p.2 :=
    of_decide_eq_true (List.all_eq_true.mp hSupport p hp)
  have hC (i : Fin (n+1)) := of_decide_eq_true
    (List.all_eq_true.mp h2 i (List.mem_range.mpr i.isLt))
  have he : (certMass4 d:ℝ)/d.D = q4 n := table_cast4 hd hF hTable
  have ⟨hp,hnorm,hnone,hLow⟩ := cert_low4 (n:=n) hd h0 hM hS (fun j hj hjn =>
    (d4row_spec hB ⟨j,Nat.lt_succ_of_le hjn⟩).2 |> fun hc => ⟨hc.1 hj,hc.2⟩)
  have hdR : 0<(d.D:ℝ) := by exact_mod_cast hd
  have hmul (i : Fin (n+1)) :
      (d.D:ℝ)*d.D*((certMass4 d:ℝ)/d.D*A4 d i) =
        (certMass4 d:ℝ)*(massAt d.a i:ℝ) := by
    unfold A4
    field_simp [ne_of_gt hdR]
    <;> ring
  have hFeas : FeasibleQ n 4 ((certMass4 d:ℝ)/d.D) (A4 d) := by
    refine ⟨hp,hnorm,hnone,?_,fun j hj => (hLow j hj).1,?_⟩
    · intro j
      have hr : (certMass4 d:ℝ)*(massAt d.a j:ℝ) ≤
          (d.D:ℝ)*(certOrd4 n d j:ℝ) := by exact_mod_cast (d4row_spec hB j).1
      apply (mul_le_mul_left (mul_pos hdR hdR)).mp
      rw [hmul,mul_assoc,cert_ordinary_real d j hd (fun p hp => (hS p hp).1)]
      exact hr
    · intro j
      have hr : 0≤(certSha4 n d j:ℝ) := by exact_mod_cast (d4row_spec hB j).2.2
      rw [← cert_shadow_real d j hd (fun p hp => (hS p hp).1)] at hr
      exact nonneg_of_mul_nonneg_right hr hdR
  have hq : q4 n < (2:ℝ)^n := by
    rw [← he]
    apply (div_lt_iff₀ hdR).mpr
    exact_mod_cast hUpper
  exact ⟨⟨A4 d,he ▸ hFeas⟩,hq,use_d4_dual hn d hd hw hh hW0
    (fun i => (hC i).1) (fun i => (hC i).2.1) (fun i => (hC i).2.2.1)
    (fun i h1 h2 => (hC i).2.2.2 ⟨h1,h2⟩) he⟩


private theorem massAt_none (s : List (Nat × Int)) (i : Nat)
    (h : ∀ p∈s, p.1≠i) : massAt s i=0 := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rcases p with ⟨j,a⟩
    have hz := h (j,a) (List.mem_cons_self ..)
    simp [massAt,hz,ih (fun p hp => h p (List.mem_cons_of_mem _ hp))]

private theorem exp_thirteen {n : Nat} (hn : 10≤n) : 13*(n:ℝ)<2^n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ (2:ℝ) n]
    push_cast
    have hnR : (10:ℝ)≤n := by exact_mod_cast hn
    linarith

theorem distance_four_large {n : Nat} (hn : 512≤n) :
    (∃ a, FeasibleQ n 4 (q4 n) a) ∧
    q4 n < (2:ℝ)^n ∧ (∀ q a, FeasibleQ n 4 q a → q4 n≤q) ∧
      (∀ a, FeasibleQ n 4 (q4 n) a → Pure n 4 a) := by
  let r := n%8
  let k := (n-512)/8
  have hr : r<8 := Nat.mod_lt n (by decide)
  have h_n : n=512+r+8*k := by dsimp [r,k]; omega
  let d := d4LargeData r k
  have hSupport := d4_large_support r k hr
  have hPar := d4_large_parameters r k hr
  have hL j hj := d4_large_low_checks r k j hr hj
  have hSign i (hi:i≤n) := d4_large_slack_nonnegative r k i hr (h_n ▸ hi)
  dsimp only at hSupport hPar
  rw [← h_n] at hSupport hPar
  have hL' (i : Nat) (hi : i<4) :
      d.D*certOrdSix4 n d i=6*certMass4 d*massAt d.a i ∧
      0≤certShaSix4 n d i ∧ 0≤d4CertW d i ∧ 0≤d4CertH d i ∧
      (0<i → 0<d4CertSlack n d (certMass4 d) i) := by
    have hl := hL i hi
    dsimp only at hl
    rw [← h_n] at hl
    exact hl
  obtain ⟨hd,_,hM,hF,hTable,hUpper,hEdge,h0,_,_,_,hW0,hw,hh⟩ := hPar
  have he : (certMass4 d:ℝ)/d.D = q4 n := table_cast4 hd hF hTable
  have hs := hSupport.1
  have hLow4 (i : Nat) (hi : i<4) (_ : i≤n) :
      d.D*certOrd4 n d i=certMass4 d*massAt d.a i ∧ 0≤certSha4 n d i := by
    have h := hL' i hi
    rw [certOrdSix4_exact d hi (fun p hp => (hs p hp).1),
      certShaSix4_exact d hi (fun p hp => (hs p hp).1)] at h
    exact ⟨by nlinarith only [h.1],by omega⟩
  have ⟨hp,hnorm,hnone,hlow⟩ := cert_low4 (n:=n) hd h0 hM hs hLow4
  let a : Coefficients n := A4 d
  let q : ℝ := (certMass4 d:ℝ)/d.D
  have hq : 0<q := hp
  have hDR : 0<(d.D:ℝ) := by exact_mod_cast hd
  have hq13 : q≤13*(n:ℝ) := by
    unfold q
    apply (div_le_iff₀ hDR).mpr
    exact_mod_cast hUpper
  have hE : a ⟨n,by omega⟩+a ⟨n-1,by omega⟩≤40 := by
    change ((massAt d.a n:ℝ)/d.D) + ((massAt d.a (n-1):ℝ)/d.D) ≤ 40
    rw [← add_div]
    apply (div_le_iff₀ hDR).mpr
    exact_mod_cast hEdge
  have hMass : (∑ i, a i)=q := by
    have ht : transform n a 0 = ∑ i, a i := by simp [transform,kraw_zero_row]
    rw [← ht]
    have hh := (hlow 0 (by simp)).1
    rw [hnorm,mul_one] at hh
    exact hh
  have hsp (i : Fin (n+1)) (hi0 : i≠0) (hiz : a i≠0) :
      i.val=n ∨ i.val=n-1 ∨
        ((-7:Int)≤3*(n:Int)-4*(i.val:Int) ∧ 3*(n:Int)-4*(i.val:Int)≤9) := by
    have hg (p : Nat × Int) (hp:p∈d.a) (hpi:p.1=i.val) :
        i.val=n ∨ i.val=n-1 ∨
          ((-7:Int)≤3*(n:Int)-4*(i.val:Int) ∧ 3*(n:Int)-4*(i.val:Int)≤9) := by
      rcases hSupport.2 p hp with hz|he|he|he
      · exact False.elim (hi0 (Fin.ext (hpi ▸ hz)))
      · exact Or.inl (hpi ▸ he)
      · exact Or.inr (Or.inl (hpi ▸ he))
      · exact Or.inr (Or.inr (hpi ▸ he.2))
    by_contra hn
    have hzero : massAt d.a i=0 :=
      massAt_none d.a i (fun p hp hEq => hn (hg p hp hEq))
    exact hiz (by simp [a,A4,hzero])
  have hhi (j : Fin (n+1)) (hj:4≤j.val) :=
    distance_four_high_rows hn hnorm hnone hq hMass hq13 hE hsp j hj
  have hA : FeasibleQ n 4 q a := ⟨hq,hnorm,hnone,
    fun j => if h : j.val<4 then (hlow j h).1.ge else (hhi j (Nat.le_of_not_gt h)).1,
    fun j h => (hlow j h).1,
    fun j => if h : j.val<4 then (hlow j h).2 else (hhi j (Nat.le_of_not_gt h)).2⟩
  have hqUpper : q4 n < (2:ℝ)^n := he ▸ hq13.trans_lt (exp_thirteen (by omega))
  have hwPos (i : Fin (n+1)) : 0≤d4CertW d i := by
    by_cases hi : i.val<4
    · exact (hL' i hi).2.2.1
    · rw [w4_zero hw (Nat.le_of_not_gt hi)]
  have hhPos (i : Fin (n+1)) : 0≤d4CertH d i := by
    by_cases hi : i.val<4
    · exact (hL' i hi).2.2.2.1
    · rw [h4_zero hh (Nat.le_of_not_gt hi)]
  have hsl (i : Fin (n+1)) :
      0≤d4CertSlack n d (certMass4 d) i ∧
      ((0<i.val∧i.val<4)→0<d4CertSlack n d (certMass4 d) i) := by
    have h := hSign i (Nat.le_of_lt_succ i.isLt)
    dsimp only at h
    rw [← h_n] at h
    exact h
  exact ⟨⟨a,he ▸ hA⟩, hqUpper,
    use_d4_dual (by omega) d hd hw hh hW0 hwPos hhPos
       (fun i => (hsl i).1) (fun i h j => (hsl i).2 ⟨h,j⟩) he⟩

/-- Exact attained optimum and strong purity at distance four, at all lengths
which admit real dimension above one. -/
theorem distance_four_exact {n : Nat} (hn : 10≤n) :
    let K : ℝ := (2:ℝ)^n/q4 n
    1<K ∧ (∃ a, Feasible n 4 K a) ∧
      (∀ L a, Feasible n 4 L a → L≤K) ∧
      (∀ a, Feasible n 4 K a → Pure n 4 a) := by
  have h : (∃ a, FeasibleQ n 4 (q4 n) a) ∧
      q4 n<(2:ℝ)^n ∧ (∀ q a, FeasibleQ n 4 q a→q4 n≤q) ∧
      (∀ a, FeasibleQ n 4 (q4 n) a→Pure n 4 a) := by
    by_cases he : n<512
    · exact distance_four_finite hn he
    · exact distance_four_large (Nat.le_of_not_gt he)
  obtain ⟨⟨a,ha⟩,hGt,hBound,hPure⟩ := h
  have hp : 0<(2:ℝ)^n := by positivity
  have hr := ha.positive
  have hK : 1<(2:ℝ)^n/q4 n :=
    (lt_div_iff₀ hr).mpr (by simpa using hGt)
  have he : (2:ℝ)^n/((2:ℝ)^n/q4 n)=q4 n := by field_simp [ne_of_gt hp,ne_of_gt hr]
  refine ⟨hK,⟨a, div_pos hp hr,he.symm ▸ ha⟩,?_,?_⟩
  · intro L b hb
    apply (le_div_iff₀ hr).mpr
    simpa [mul_comm] using (le_div_iff₀ hb.1).mp (hBound _ _ hb.2)
  · intro b hb
    have h := hb.2
    rw [he] at h
    exact hPure _ h

#print axioms distance_four_exact
end QuantumFormalizations.CRSS

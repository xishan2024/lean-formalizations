import QuantumFormalizations.CRSS.DistanceFourSymbolicLow
import QuantumFormalizations.CRSS.Krawtchouk
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0
set_option maxRecDepth 2048

def certOrd4 (n : Nat) (d : D4Data) (j : Nat) : Int :=
  (d.a.map fun (i,m) => m*kraw n j i).sum

def certSha4 (n : Nat) (d : D4Data) (j : Nat) : Int :=
  (d.a.map fun (i,m) => paritySign i*m*kraw n j i).sum

theorem sixKraw_exact {n i j : Nat} (hi : i≤n) (hj : j<4) :
    sixKraw n j i = 6*kraw n j i := by
  interval_cases j
  · simp [sixKraw,kraw_zero_row]
  · simp [sixKraw,kraw_first_row n i hi]
  · have h := kraw_second_row n i hi
    dsimp [sixKraw]
    omega
  · exact (kraw_third_row n i hi).symm

theorem certOrdSix4_exact {n : Nat} (d : D4Data) {j : Nat} (hj : j<4)
    (hd : ∀ p ∈ d.a, p.1≤n) : certOrdSix4 n d j = 6*certOrd4 n d j := by
  unfold certOrdSix4 certOrd4
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rcases p with ⟨i,m⟩
  dsimp only [Function.comp_def]
  rw [sixKraw_exact (hd (i,m) hp) hj]
  ring

theorem certShaSix4_exact {n : Nat} (d : D4Data) {j : Nat} (hj : j<4)
    (hd : ∀ p ∈ d.a, p.1≤n) : certShaSix4 n d j = 6*certSha4 n d j := by
  unfold certShaSix4 certSha4
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rcases p with ⟨i,m⟩
  dsimp only [Function.comp_def]
  rw [sixKraw_exact (hd (i,m) hp) hj]
  ring

theorem d4_large_support (r k : Nat) (hr : r<8) :
    let n := 512+r+8*k
    let d := d4LargeData r k
    (∀ p ∈ d.a, p.1≤n ∧ 0≤p.2) ∧
    (∀ p ∈ d.a, p.1=0 ∨ p.1=n ∨ p.1=n-1 ∨
      (4≤p.1 ∧ (-7:Int) ≤ 3*(n:Int)-4*(p.1:Int) ∧ 3*(n:Int)-4*(p.1:Int) ≤ 9)) := by
  dsimp only
  have hk : 0 ≤ (k:Int) := by positivity
  interval_cases r <;> simp only [d4LargeData, List.mem_cons,List.not_mem_nil,or_false]
  all_goals
    constructor
    · intro p hp
      repeat' rcases hp with hp | hp
      all_goals exact ⟨by simp only [Prod.fst]; omega,by simp only [Prod.snd]; positivity⟩
    · intro p hp
      repeat' rcases hp with hp | hp
      all_goals
        simp only [Prod.fst]
        first
        | (left; first | exact True.intro | rfl)
        | (right; left; first | rfl | exact True.intro | omega)
        | (right; right; left; first | rfl | exact True.intro | omega)
        | (right; right; right; refine ⟨by omega,?_,?_⟩ <;> push_cast <;> (try omega))

theorem d4_large_parameters (r k : Nat) (hr : r<8) :
    let n := 512+r+8*k
    let d := d4LargeData r k
    let M := certMass4 d
    let f := d4formula n
    0<d.D ∧ 0<d.G ∧ 0<M ∧ 0<f.2 ∧ M*f.2=d.D*f.1 ∧
    M≤13*(n:Int)*d.D ∧
    massAt d.a n + massAt d.a (n-1)≤40*d.D ∧
    massAt d.a 0=d.D ∧ massAt d.a 1=0 ∧ massAt d.a 2=0 ∧ massAt d.a 3=0 ∧
    0<d4CertW d 0 ∧ d.w.length=4 ∧ d.h.length=4 := by
  dsimp only
  have hmod : (512+r+8*k)%8=r := by omega
  have h12 : 512+r+8*k ≠ 12 := by omega
  have hk : 0 ≤ (k:Int) := by positivity
  have hu := d4_symbolic_upper r k hr
  dsimp only at hu
  interval_cases r
  all_goals
    simp (disch := omega) only [d4LargeData, certMass4,d4formula,h12,hmod,if_neg,if_pos,if_false,if_true,Prod.fst,Prod.snd,
      massAt,d4CertW,List.getElem?_cons_zero,Option.getD_some,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil]
    repeat' apply And.intro
    all_goals
      (try norm_num only [Nat.cast_add,Nat.cast_mul]) <;>
      first
      | exact hu
      | (apply sub_nonneg.mp; ring_nf; positivity)
      | (ring_nf <;> first | rfl | positivity | nlinarith)

theorem d4_large_low_checks (r k j : Nat) (hr : r<8) (hj : j<4) :
    let n := 512+r+8*k
    let d := d4LargeData r k
    let M := certMass4 d
    d.D*certOrdSix4 n d j = 6*M*(massAt d.a j) ∧
    0≤certShaSix4 n d j ∧ 0≤d4CertW d j ∧ 0≤d4CertH d j ∧
    (0<j → 0<d4CertSlack n d M j) := by
  dsimp only
  have ho := d4_symbolic_ord r k j hr hj
  have hp := d4_symbolic_sh r k j hr hj
  have hq := d4_symbolic_slack r k j hr hj
  dsimp only at ho
  have ⟨_,_,_,_,_,_,_,h0,h1,h2,h3,_,_,_⟩ := d4_large_parameters r k hr
  refine ⟨?_,hp,?_,?_,?_⟩
  · interval_cases j
    · simp only [if_pos rfl,if_true] at ho
      rw [ho,h0]
      ring
    · rw [if_neg (by decide : (1:Nat)≠0)] at ho
      rw [ho,h1,mul_zero,mul_zero]
    · rw [if_neg (by decide : (2:Nat)≠0)] at ho
      rw [ho,h2,mul_zero,mul_zero]
    · rw [if_neg (by decide : (3:Nat)≠0)] at ho
      rw [ho,h3,mul_zero,mul_zero]
  · have hk : 0 ≤ (k:Int) := by positivity
    interval_cases r <;> interval_cases j <;> norm_num [d4CertW,d4LargeData] <;> positivity
  · have hk : 0 ≤ (k:Int) := by positivity
    interval_cases r <;> interval_cases j <;> norm_num [d4CertH,d4LargeData] <;> positivity
  · intro h
    rw [if_neg (Nat.ne_of_gt h)] at hq
    exact hq

theorem d4_large_slack_nonnegative (r k i : Nat) (hr : r<8) (hi : i≤512+r+8*k) :
    let n := 512+r+8*k
    let d := d4LargeData r k
    0≤d4CertSlack n d (certMass4 d) i ∧ ((0<i ∧ i<4) → 0<d4CertSlack n d (certMass4 d) i) := by
  dsimp only
  constructor
  · by_cases he : i=0
    · subst i
      have h := d4_symbolic_slack r k 0 hr (by decide)
      rw [if_pos rfl] at h
      exact h.ge
    · by_cases h : i<4
      · exact ((d4_large_low_checks r k i hr h).2.2.2.2 (by omega)).le
      · have hz : d4CertW (d4LargeData r k) i = 0 := by
          unfold d4CertW
          rw [List.getElem?_eq_none]
          · rfl
          · rw [(d4_large_parameters r k hr).2.2.2.2.2.2.2.2.2.2.2.2.1]
            exact Nat.le_of_not_gt h
        rw [d4CertSlack,hz,mul_zero,sub_zero]
        exact mul_nonneg (d4_large_parameters r k hr).1.le (d4_large_cubic_nonnegative r k i hr hi)
  · intro h
    exact (d4_large_low_checks r k i hr h.2).2.2.2.2 h.1

end QuantumFormalizations.CRSS

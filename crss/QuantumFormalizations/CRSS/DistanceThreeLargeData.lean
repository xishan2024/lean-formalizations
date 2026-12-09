import QuantumFormalizations.CRSS.DistanceThreeData
import QuantumFormalizations.CRSS.Krawtchouk
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0
set_option maxRecDepth 1024

private def data3 (r : Nat) (k : Nat) : List (Nat × Int) :=
  let t : Int := k
  match r with
  | 0 => [(0,12288+384*t), (192+6*k,7114752+443520*t+6912*t^2), (193+6*k,2359296+147456*t+2304*t^2)]
  | 1 => [(0,12224+384*t), (192+6*k,2390080+148416*t+2304*t^2), (193+6*k,4767744+296448*t+4608*t^2), (194+6*k,2365440+147648*t+2304*t^2)]
  | 2 => [(0,12192+384*t), (192+6*k,1201248+74400*t+1152*t^2), (194+6*k,8322048+518112*t+8064*t^2)]
  | 3 => [(0,12384+384*t), (194+6*k,4848480+298944*t+4608*t^2), (195+6*k,4823616+298176*t+4608*t^2)]
  | 4 => [(0,12352+384*t), (194+6*k,1223040+75072*t+1152*t^2), (195+6*k,4867072+299520*t+4608*t^2), (196+6*k,3631680+224064*t+3456*t^2)]
  | 5 => [(0,12608+384*t), (196+6*k,9872064+603264*t+9216*t^2), (197+6*k,0)]
  | 6 => [(0,12512+384*t), (196+6*k,3728736+227040*t+3456*t^2), (197+6*k,4967424+302592*t+4608*t^2), (198+6*k,1226176+75168*t+1152*t^2)]
  | 7 => [(0,12448+384*t), (196+6*k,630432+38112*t+576*t^2), (197+6*k,4346496+264768*t+4032*t^2), (198+6*k,4324544+264096*t+4032*t^2), (199+6*k,620928+37824*t+576*t^2)]
  | _ => []


private theorem primal_eq_data (r k : Nat) (hr : r < 8) :
    d3primal (256+r+8*k) = data3 r k := by
  have hmod : (256+r+8*k)%8 = r := by omega
  interval_cases r
  · have hu : (3*(256+8*k)+1)/4 = 192+6*k := by omega
    have hv : (192+6*k)%2 = 0 := by omega
    norm_num [d3primal,d3support,d3den,d3num,d3dual,data3,hmod,hu,hv,
      show 256+0+8*k = 256+8*k by omega,
      show 192+6*k+1 = 193+6*k by omega,
      show 192+6*k+2 = 194+6*k by omega,
      show 192+6*k-1 = 191+6*k by omega,
      show 192+6*k+1-1 = 192+6*k by omega,
      show 192+6*k+1+1 = 194+6*k by omega]
    <;> ring <;> simp
  · have hu : (3*(257+8*k)+1)/4 = 193+6*k := by omega
    have hv : (193+6*k)%2 = 1 := by omega
    norm_num [d3primal,d3support,d3den,d3num,d3dual,data3,hmod,hu,hv,
      show 256+1+8*k = 257+8*k by omega,
      show 193+6*k+1 = 194+6*k by omega,
      show 193+6*k+2 = 195+6*k by omega,
      show 193+6*k-1 = 192+6*k by omega,
      show 193+6*k+1-1 = 193+6*k by omega,
      show 193+6*k+1+1 = 195+6*k by omega]
    <;> ring <;> simp
  · have hu : (3*(258+8*k)+1)/4 = 193+6*k := by omega
    have hv : (193+6*k)%2 = 1 := by omega
    norm_num [d3primal,d3support,d3den,d3num,d3dual,data3,hmod,hu,hv,
      show 256+2+8*k = 258+8*k by omega,
      show 193+6*k+1 = 194+6*k by omega,
      show 193+6*k+2 = 195+6*k by omega,
      show 193+6*k-1 = 192+6*k by omega,
      show 193+6*k+1-1 = 193+6*k by omega,
      show 193+6*k+1+1 = 195+6*k by omega]
    <;> ring <;> simp
  · have hu : (3*(259+8*k)+1)/4 = 194+6*k := by omega
    have hv : (194+6*k)%2 = 0 := by omega
    norm_num [d3primal,d3support,d3den,d3num,d3dual,data3,hmod,hu,hv,
      show 256+3+8*k = 259+8*k by omega,
      show 194+6*k+1 = 195+6*k by omega,
      show 194+6*k+2 = 196+6*k by omega,
      show 194+6*k-1 = 193+6*k by omega,
      show 194+6*k+1-1 = 194+6*k by omega,
      show 194+6*k+1+1 = 196+6*k by omega]
    <;> ring <;> simp
  · have hu : (3*(260+8*k)+1)/4 = 195+6*k := by omega
    have hv : (195+6*k)%2 = 1 := by omega
    norm_num [d3primal,d3support,d3den,d3num,d3dual,data3,hmod,hu,hv,
      show 256+4+8*k = 260+8*k by omega,
      show 195+6*k+1 = 196+6*k by omega,
      show 195+6*k+2 = 197+6*k by omega,
      show 195+6*k-1 = 194+6*k by omega,
      show 195+6*k+1-1 = 195+6*k by omega,
      show 195+6*k+1+1 = 197+6*k by omega]
    <;> ring <;> simp
  · have hu : (3*(261+8*k)+1)/4 = 196+6*k := by omega
    have hv : (196+6*k)%2 = 0 := by omega
    norm_num [d3primal,d3support,d3den,d3num,d3dual,data3,hmod,hu,hv,
      show 256+5+8*k = 261+8*k by omega,
      show 196+6*k+1 = 197+6*k by omega,
      show 196+6*k+2 = 198+6*k by omega,
      show 196+6*k-1 = 195+6*k by omega,
      show 196+6*k+1-1 = 196+6*k by omega,
      show 196+6*k+1+1 = 198+6*k by omega]
    <;> ring <;> simp
  · have hu : (3*(262+8*k)+1)/4 = 196+6*k := by omega
    have hv : (196+6*k)%2 = 0 := by omega
    norm_num [d3primal,d3support,d3den,d3num,d3dual,data3,hmod,hu,hv,
      show 256+6+8*k = 262+8*k by omega,
      show 196+6*k+1 = 197+6*k by omega,
      show 196+6*k+2 = 198+6*k by omega,
      show 196+6*k-1 = 195+6*k by omega,
      show 196+6*k+1-1 = 196+6*k by omega,
      show 196+6*k+1+1 = 198+6*k by omega]
    <;> ring <;> simp
  · have hu : (3*(263+8*k)+1)/4 = 197+6*k := by omega
    have hv : (197+6*k)%2 = 1 := by omega
    norm_num [d3primal,d3support,d3den,d3num,d3dual,data3,hmod,hu,hv,
      show 256+7+8*k = 263+8*k by omega,
      show 197+6*k+1 = 198+6*k by omega,
      show 197+6*k+2 = 199+6*k by omega,
      show 197+6*k-1 = 196+6*k by omega,
      show 197+6*k+1-1 = 197+6*k by omega,
      show 197+6*k+1+1 = 199+6*k by omega]
    <;> ring <;> simp

private theorem support_data (r k : Nat) (hr : r < 8) :
    (∀ p ∈ data3 r k, p.1 ≤ 256+r+8*k ∧ 0 ≤ p.2) ∧
    (∀ p ∈ data3 r k, p.1 = 0 ∨
      ((3 : Nat) ≤ p.1 ∧ (-7 : Int) ≤ 3*((256+r+8*k : Nat):Int)-4*(p.1:Int) ∧
        3*((256+r+8*k : Nat):Int)-4*(p.1:Int) ≤ 7)) := by
  have hk : 0 ≤ (k:Int) := by positivity
  interval_cases r <;> simp only [data3, List.mem_cons, List.not_mem_nil, or_false]
  all_goals
    constructor
    · intro p hp
      repeat' rcases hp with hp | hp
      all_goals exact ⟨by simp only [Prod.fst]; omega, by simp only [Prod.snd]; positivity⟩
    · intro p hp
      repeat' rcases hp with hp | hp
      all_goals
        simp only [Prod.fst]
        first
        | (left; first | exact True.intro | rfl)
        | (right; exact ⟨by omega, by omega, by omega⟩)

theorem d3_large_support {n : Nat} (hn : 256 ≤ n) :
    (∀ p ∈ d3primal n, p.1 ≤ n ∧ 0 ≤ p.2) ∧
      (∀ p ∈ d3primal n, p.1 = 0 ∨
        ((3 : Nat) ≤ p.1 ∧ (-7 : Int) ≤ 3*(n:Int)-4*(p.1:Int) ∧
          3*(n:Int)-4*(p.1:Int) ≤ 7)) := by
  let r := n % 8
  let k := (n-256)/8
  have hr : r < 8 := Nat.mod_lt n (by decide)
  have he : n = 256+r+8*k := by dsimp [r,k]; omega
  rw [he, primal_eq_data r k hr]
  exact support_data r k hr

private def lowTwice (n j i : Nat) : Int :=
  let x : Int := 3*n-4*(i:Int)
  match j with
  | 0 => 2
  | 1 => 2*x
  | _ => x^2-2*x-3*(n:Int)

private theorem lowTwice_eq (n j i : Nat) (hi : i ≤ n) (hj : j < 3) :
    lowTwice n j i = 2*kraw n j i := by
  interval_cases j
  · simp [lowTwice,kraw_zero_row]
  · simp [lowTwice,kraw_first_row n i hi]
  · exact (kraw_second_row n i hi).symm

private theorem parity_six (i k : Nat) : paritySign (i+6*k) = paritySign i := by
  unfold paritySign
  have hx : (i+6*k)%2=i%2 := by omega
  rw [hx]

private theorem large_symbolic_moments (k r : Nat) (hr : r < 8) :
    let n := 256+r+8*k
    let a := data3 r k
    massAt a 0 = 16 * d3den n ∧ massAt a 1 = 0 ∧ massAt a 2 = 0 ∧
    (a.map (fun (i,m) => m*lowTwice n 0 i)).sum = 32*d3num n ∧
    (a.map (fun (i,m) => m*lowTwice n 1 i)).sum = 0 ∧
    (a.map (fun (i,m) => m*lowTwice n 2 i)).sum = 0 ∧
    0 ≤ (a.map (fun (i,m) => paritySign i*m*lowTwice n 0 i)).sum ∧
    0 ≤ (a.map (fun (i,m) => paritySign i*m*lowTwice n 1 i)).sum ∧
    0 ≤ (a.map (fun (i,m) => paritySign i*m*lowTwice n 2 i)).sum ∧
    0 < d3den n ∧ 0 < d3num n ∧ d3num n ≤ 4*(n:Int)*d3den n := by
  dsimp only
  have hm : (256+r+8*k)%8 = r := by omega
  have h : 0 ≤ (k:Int) := by positivity
  interval_cases r
  all_goals
    simp (disch := omega) only [data3,d3den,d3num,hm,d3dual,massAt,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil,lowTwice,parity_six,if_pos,if_neg]
    repeat' apply And.intro
    all_goals
      try norm_num [paritySign,Nat.cast_add,Nat.cast_mul]
      try ring_nf <;> first | rfl | positivity | nlinarith

theorem d3_large_low_data {n : Nat} (hn : 256 ≤ n) :
    d3A n 0 = 16*d3den n ∧ d3A n 1 = 0 ∧ d3A n 2 = 0 ∧
    d3primalOrdinary n 0 = 16*d3num n ∧ d3primalOrdinary n 1 = 0 ∧
    d3primalOrdinary n 2 = 0 ∧ 0 ≤ d3primalShadow n 0 ∧
    0 ≤ d3primalShadow n 1 ∧ 0 ≤ d3primalShadow n 2 ∧
    0 < d3den n ∧ 0 < d3num n ∧ d3num n ≤ 4*(n:Int)*d3den n := by
  let r := n%8
  let k := (n-256)/8
  have hr : r < 8 := Nat.mod_lt n (by decide)
  have he : n = 256+r+8*k := by dsimp [r,k]; omega
  have hs := large_symbolic_moments k r hr
  dsimp only at hs
  rw [← primal_eq_data r k hr, ← he] at hs
  have hh := (d3_large_support hn).1
  have ho (j : Nat) (hj : j<3) :
      ((d3primal n).map fun (i,m) => m*lowTwice n j i).sum =
        2*d3primalOrdinary n j := by
    unfold d3primalOrdinary
    rw [← List.sum_map_mul_left]
    simp only [List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    rcases p with ⟨i,m⟩
    dsimp only
    rw [lowTwice_eq n j i (hh (i,m) hp).1 hj]
    ring
  have hs' (j : Nat) (hj : j<3) :
      ((d3primal n).map fun (i,m) => paritySign i*m*lowTwice n j i).sum =
        2*d3primalShadow n j := by
    unfold d3primalShadow
    rw [← List.sum_map_mul_left]
    simp only [List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    rcases p with ⟨i,m⟩
    dsimp only
    rw [lowTwice_eq n j i (hh (i,m) hp).1 hj]
    ring
  rw [ho 0 (by decide),ho 1 (by decide),ho 2 (by decide),
    hs' 0 (by decide),hs' 1 (by decide),hs' 2 (by decide)] at hs
  rcases hs with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11⟩
  exact ⟨h0,h1,h2,by omega,by omega,by omega,by omega,by omega,by omega,h9,h10,h11⟩

end QuantumFormalizations.CRSS

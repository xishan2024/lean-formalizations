import QuantumFormalizations.CRSS.DistanceFourCubic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace QuantumFormalizations.CRSS
set_option maxHeartbeats 0
set_option maxRecDepth 1024

def certMass4 (d : D4Data) : Int := (d.a.map Prod.snd).sum
def certOrdSix4 (n : Nat) (d : D4Data) (j : Nat) : Int :=
  (d.a.map fun (i,m) => m*sixKraw n j i).sum
def certShaSix4 (n : Nat) (d : D4Data) (j : Nat) : Int :=
  (d.a.map fun (i,m) => paritySign i*m*sixKraw n j i).sum

private theorem parity_six4 (i k : Nat) : paritySign (i+6*k) = paritySign i := by
  unfold paritySign
  have hx : (i+6*k)%2=i%2 := by omega
  rw [hx]
private theorem parity_eight4 (i k : Nat) : paritySign (i+8*k) = paritySign i := by
  unfold paritySign
  have hx : (i+8*k)%2=i%2 := by omega
  rw [hx]

theorem d4_symbolic_upper (r k : Nat) (hr : r<8) :
    let n := 512+r+8*k
    let d := d4LargeData r k
    certMass4 d ≤ 13*(n:Int)*d.D := by
  dsimp only
  let t : Int := k
  have ht : 0 ≤ t := by positivity
  apply sub_nonneg.mp
  interval_cases r
  · have h : 13*((512+0+8*k:Nat):Int)*(d4LargeData 0 k).D -
        certMass4 (d4LargeData 0 k) = 7754240+373576*t+5992*t^2+32*t^3 := by
      simp [d4LargeData,certMass4,t]
      <;> ring
    rw [h]
    positivity
  · have h : 13*((512+1+8*k:Nat):Int)*(d4LargeData 1 k).D -
        certMass4 (d4LargeData 1 k) = 121663+3948*t+32*t^2 := by
      simp [d4LargeData,certMass4,t]
      <;> ring
    rw [h]
    positivity
  · have h : 13*((512+2+8*k:Nat):Int)*(d4LargeData 2 k).D -
        certMass4 (d4LargeData 2 k) = 3023037030+192118922*t+4576004*t^2+48416*t^3+192*t^4 := by
      simp [d4LargeData,certMass4,t]
      <;> ring
    rw [h]
    positivity
  · have h : 13*((512+3+8*k:Nat):Int)*(d4LargeData 3 k).D -
        certMass4 (d4LargeData 3 k) = 4100855265+259487581*t+6153980*t^2+64832*t^3+256*t^4 := by
      simp [d4LargeData,certMass4,t]
      <;> ring
    rw [h]
    positivity
  · have h : 13*((512+4+8*k:Nat):Int)*(d4LargeData 4 k).D -
        certMass4 (d4LargeData 4 k) = 137343348480+10732956092*t+335474900*t^2+5242520*t^3+40960*t^4+128*t^5 := by
      simp [d4LargeData,certMass4,t]
      <;> ring
    rw [h]
    positivity
  · have h : 13*((512+5+8*k:Nat):Int)*(d4LargeData 5 k).D -
        certMass4 (d4LargeData 5 k) = 3099304000+195681985*t+4631489*t^2+48704*t^3+192*t^4 := by
      simp [d4LargeData,certMass4,t]
      <;> ring
    rw [h]
    positivity
  · have h : 13*((512+6+8*k:Nat):Int)*(d4LargeData 6 k).D -
        certMass4 (d4LargeData 6 k) = 273520+8368*t+64*t^2 := by
      simp [d4LargeData,certMass4,t]
      <;> ring
    rw [h]
    positivity
  · have h : 13*((512+7+8*k:Nat):Int)*(d4LargeData 7 k).D -
        certMass4 (d4LargeData 7 k) = 12679810572+796018509*t+18734260*t^2+195904*t^3+768*t^4 := by
      simp [d4LargeData,certMass4,t]
      <;> ring
    rw [h]
    positivity

theorem d4_symbolic_ord (r k j : Nat) (hr : r<8) (hj : j<4) :
    let n := 512+r+8*k
    let d := d4LargeData r k
    certOrdSix4 n d j = if j=0 then 6*certMass4 d else 0 := by
  dsimp only
  interval_cases r <;> interval_cases j <;>
    norm_num [d4LargeData,certOrdSix4,certMass4,sixKraw,Nat.cast_add,Nat.cast_mul] <;> ring

theorem d4_symbolic_sh (r k j : Nat) (hr : r<8) (hj : j<4) :
    0≤certShaSix4 (512+r+8*k) (d4LargeData r k) j := by
  let t : Int := k
  have ht : 0 ≤ t := by positivity
  interval_cases r <;> interval_cases j
  · have h : certShaSix4 (512+0+8*k) (d4LargeData 0 k) 0 = 610222080+28507392*t+443904*t^2+2304*t^3 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+0+8*k) (d4LargeData 0 k) 1 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+0+8*k) (d4LargeData 0 k) 2 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+0+8*k) (d4LargeData 0 k) 3 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+1+8*k) (d4LargeData 1 k) 0 = 4706688+147264*t+1152*t^2 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+1+8*k) (d4LargeData 1 k) 1 = 18320256+581184*t+4608*t^2 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+1+8*k) (d4LargeData 1 k) 2 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+1+8*k) (d4LargeData 1 k) 3 = 590938177536+37360051200*t+885680640*t^2+9331200*t^3+36864*t^4 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+2+8*k) (d4LargeData 2 k) 0 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+2+8*k) (d4LargeData 2 k) 1 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+2+8*k) (d4LargeData 2 k) 2 = 62040708587520+4804651456128*t+148833658368*t^2+2305178496*t^3+17851392*t^4+55296*t^5 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+2+8*k) (d4LargeData 2 k) 3 = 20526204091760640+1920330612074496*t+74855647082496*t^2+1556196120576*t^3+18197809152*t^4+113491968*t^5+294912*t^6 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+3+8*k) (d4LargeData 3 k) 0 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+3+8*k) (d4LargeData 3 k) 1 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+3+8*k) (d4LargeData 3 k) 2 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+3+8*k) (d4LargeData 3 k) 3 = 41621946642432000+3884914011532800*t+151086650296320*t^2+3133764807168*t^3+36561678336*t^4+227500032*t^5+589824*t^6 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+4+8*k) (d4LargeData 4 k) 0 = 19654502400+1223294880*t+28551168*t^2+296160*t^3+1152*t^4 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+4+8*k) (d4LargeData 4 k) 1 = 238628782080+14808713472*t+344618496*t^2+3564288*t^3+13824*t^4 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+4+8*k) (d4LargeData 4 k) 2 = 7711587378892800+721247558114880*t+28106269329024*t^2+584131140288*t^3+6828568704*t^4+42573312*t^5+110592*t^6 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+4+8*k) (d4LargeData 4 k) 3 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+5+8*k) (d4LargeData 5 k) 0 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+5+8*k) (d4LargeData 5 k) 1 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+5+8*k) (d4LargeData 5 k) 2 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+5+8*k) (d4LargeData 5 k) 3 = 31911986113413120+2967665939478528*t+114990766113792*t^2+2376335032320*t^3+27623132160*t^4+171251712*t^5+442368*t^6 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+6+8*k) (d4LargeData 6 k) 0 = 19368960+597504*t+4608*t^2 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+6+8*k) (d4LargeData 6 k) 1 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+6+8*k) (d4LargeData 6 k) 2 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+6+8*k) (d4LargeData 6 k) 3 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+7+8*k) (d4LargeData 7 k) 0 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+7+8*k) (d4LargeData 7 k) 1 = 1952696229120+120494648448*t+2788248960*t^2+28675584*t^3+110592*t^4 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+7+8*k) (d4LargeData 7 k) 2 = 0 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity
  · have h : certShaSix4 (512+7+8*k) (d4LargeData 7 k) 3 = 130314484647809280+12076862900790912*t+466341066303360*t^2+9603979774464*t^3+111255287808*t^4+687366144*t^5+1769472*t^6 := by
      simp only [d4LargeData,certShaSix4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        parity_six4,parity_eight4]
      norm_num [sixKraw,paritySign,t,Nat.cast_add,Nat.cast_mul] <;> ring
    rw [h] <;> positivity

theorem d4_symbolic_slack (r k j : Nat) (hr : r<8) (hj : j<4) :
    if j=0 then d4CertSlack (512+r+8*k) (d4LargeData r k) (certMass4 (d4LargeData r k)) j=0
    else 0<d4CertSlack (512+r+8*k) (d4LargeData r k) (certMass4 (d4LargeData r k)) j := by
  let t : Int := k
  have ht : 0 ≤ t := by positivity
  interval_cases r <;> interval_cases j
  · have h : d4CertSlack (512+0+8*k) (d4LargeData 0 k) (certMass4 (d4LargeData 0 k)) 0 =
          0 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+0+8*k) (d4LargeData 0 k) (certMass4 (d4LargeData 0 k)) 1 =
          104884221834362880+9856833979640832*t+385963178429952*t^2+8060192296704*t^3+94680338688*t^4+593150976*t^5+1548288*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+0+8*k) (d4LargeData 0 k) (certMass4 (d4LargeData 0 k)) 2 =
          104113228356433920+9796430021618688*t+384070269631488*t^2+8030533499904*t^3+94447991808*t^4+592422912*t^5+1548288*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+0+8*k) (d4LargeData 0 k) (certMass4 (d4LargeData 0 k)) 3 =
          103880987710755840+9778203593174016*t+383498119717632*t^2+8021553569280*t^3+94377523968*t^4+592201728*t^5+1548288*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+1+8*k) (d4LargeData 1 k) (certMass4 (d4LargeData 1 k)) 0 =
          0 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+1+8*k) (d4LargeData 1 k) (certMass4 (d4LargeData 1 k)) 1 =
          58409740688818176+5512837802342400*t+216793864885248*t^2+4546849434624*t^3+53640124416*t^4+337489920*t^5+884736*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+1+8*k) (d4LargeData 1 k) (certMass4 (d4LargeData 1 k)) 2 =
          58027698619656192+5482777505591040*t+215847783674880*t^2+4531961766912*t^3+53522989056*t^4+337121280*t^5+884736*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+1+8*k) (d4LargeData 1 k) (certMass4 (d4LargeData 1 k)) 3 =
          57802223757445632+5464977512163840*t+215285712576768*t^2+4523087706624*t^3+53452938240*t^4+336900096*t^5+884736*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+2+8*k) (d4LargeData 2 k) (certMass4 (d4LargeData 2 k)) 0 =
          0 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+2+8*k) (d4LargeData 2 k) (certMass4 (d4LargeData 2 k)) 1 =
          92194533770526720+8627865324945408*t+336422355614208*t^2+6996158032896*t^3+81837328896*t^4+510547968*t^5+1327104*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+2+8*k) (d4LargeData 2 k) (certMass4 (d4LargeData 2 k)) 2 =
          91896881759354880+8604622468541952*t+335696382858240*t^2+6984820689408*t^3+81748804608*t^4+510271488*t^5+1327104*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+2+8*k) (d4LargeData 2 k) (certMass4 (d4LargeData 2 k)) 3 =
          91420674385847040+8567436305978496*t+334534886760192*t^2+6966681608064*t^3+81607168512*t^4+509829120*t^5+1327104*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+3+8*k) (d4LargeData 3 k) (certMass4 (d4LargeData 3 k)) 0 =
          0 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+3+8*k) (d4LargeData 3 k) (certMass4 (d4LargeData 3 k)) 1 =
          123965417689251840+11584864439448576*t+451090815246336*t^2+9367627570176*t^3+109423767552*t^4+681689088*t^5+1769472*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+3+8*k) (d4LargeData 3 k) (certMass4 (d4LargeData 3 k)) 2 =
          122442957490913280+11466205046241792*t+447391603402752*t^2+9309967228416*t^3+108974395392*t^4+680288256*t^5+1769472*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+3+8*k) (d4LargeData 3 k) (certMass4 (d4LargeData 3 k)) 3 =
          122604596118650880+11478781199642112*t+447782989953024*t^2+9316057397760*t^3+109021777920*t^4+680435712*t^5+1769472*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+4+8*k) (d4LargeData 4 k) (certMass4 (d4LargeData 4 k)) 0 =
          0 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+4+8*k) (d4LargeData 4 k) (certMass4 (d4LargeData 4 k)) 1 =
          518561746494223131648000+72790600314106134979200*t+4541131263876978420480*t^2+165259355570673121152*t^3+3866152507675140864*t^4+60297194487112704*t^5+626931988893696*t^6+4190392369152*t^7+16338124800*t^8+28311552*t^9 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+4+8*k) (d4LargeData 4 k) (certMass4 (d4LargeData 4 k)) 2 =
          513503841339500572753920+72159557714083791422208*t+4506686694612027799296*t^2+164185017863569649664*t^3+3845209602309633024*t^4+60035912751077376*t^5+624894678343680*t^6+4181314928640*t^7+16320430080*t^8+28311552*t^9 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+4+8*k) (d4LargeData 4 k) (certMass4 (d4LargeData 4 k)) 3 =
          513529661931357923205120+72162377033627773968768*t+4506818623740162240768*t^2+164188447591325028480*t^3+3845263098755268864*t^4+60036413403746304*t^5+624897281323008*t^6+4181320728576*t^7+16320430080*t^8+28311552*t^9 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+5+8*k) (d4LargeData 5 k) (certMass4 (d4LargeData 5 k)) 0 =
          0 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+5+8*k) (d4LargeData 5 k) (certMass4 (d4LargeData 5 k)) 1 =
          94074147501834240+8774098029351936*t+340973034080256*t^2+7066964597760*t^3+82388183040*t^4+512262144*t^5+1327104*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+5+8*k) (d4LargeData 5 k) (certMass4 (d4LargeData 5 k)) 2 =
          93406603523850240+8722172536544256*t+339357423627264*t^2+7041830808576*t^3+82192684032*t^4+511653888*t^5+1327104*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+5+8*k) (d4LargeData 5 k) (certMass4 (d4LargeData 5 k)) 3 =
          93044486725632000+8693973950192640*t+338479086352896*t^2+7028151611904*t^3+82086165504*t^4+511322112*t^5+1327104*t^6 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+6+8*k) (d4LargeData 6 k) (certMass4 (d4LargeData 6 k)) 0 =
          0 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+6+8*k) (d4LargeData 6 k) (certMass4 (d4LargeData 6 k)) 1 =
          15391040471040+953281806336*t+22141206528*t^2+228556800*t^3+884736*t^4 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+6+8*k) (d4LargeData 6 k) (certMass4 (d4LargeData 6 k)) 2 =
          15371257774080+952361644032*t+22126940160*t^2+228483072*t^3+884736*t^4 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+6+8*k) (d4LargeData 6 k) (certMass4 (d4LargeData 6 k)) 3 =
          15282222858240+948220517376*t+22062738432*t^2+228151296*t^3+884736*t^4 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+7+8*k) (d4LargeData 7 k) (certMass4 (d4LargeData 7 k)) 0 =
          0 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+7+8*k) (d4LargeData 7 k) (certMass4 (d4LargeData 7 k)) 1 =
          25197895142061981696+2726177997233878272*t+126405313654820736*t^2+3256131344050176*t^3+50325456165888*t^4+466683826176*t^5+2404270080*t^6+5308416*t^7 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+7+8*k) (d4LargeData 7 k) (certMass4 (d4LargeData 7 k)) 2 =
          25085097651340247040+2715705537608088576*t+126000193059439104*t^2+3247773076002816*t^3+50228456907264*t^4+466083459072*t^5+2402721792*t^6+5308416*t^7 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity
  · have h : d4CertSlack (512+7+8*k) (d4LargeData 7 k) (certMass4 (d4LargeData 7 k)) 3 =
          24988060288679952384+2706701733481644288*t+125652097412145408*t^2+3240595684801536*t^3+50145212720640*t^4+465568542720*t^5+2401394688*t^6+5308416*t^7 := by
      simp [d4CertSlack,d4CertSixF,d4CertW,d4CertH,d4LargeData,certMass4,sixKraw,
        intSum,List.range_succ,paritySign,t]
      <;> ring
    rw [h]
    norm_num
    <;> positivity

end QuantumFormalizations.CRSS

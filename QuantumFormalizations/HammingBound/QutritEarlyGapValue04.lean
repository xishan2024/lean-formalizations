module

import QuantumFormalizations.HammingBound.QutritEarlyGapValue03
public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolationCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem earlySpecialized04Row00 (P : ℝ) :
    earlyCollapsedZRow 4 0 P = (281810231652933798644651045639159808:ℝ)*P^0 + (-183357819167584948873527289871073280:ℝ)*P^1 + (23686301458531424165943018829381632:ℝ)*P^2 + (315383149952240718201781011160760320:ℝ)*P^3 + (162227045852398556402642474255777792:ℝ)*P^4 + (-26130573642832417113474615963811840:ℝ)*P^5 + (431271398242334376947062439149568:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 4 0 0 = 281810231652933798644651045639159808 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 4 0 1 = -183357819167584948873527289871073280 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 4 0 2 = 23686301458531424165943018829381632 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 4 0 3 = 315383149952240718201781011160760320 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 4 0 4 = 162227045852398556402642474255777792 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 4 0 5 = -26130573642832417113474615963811840 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 4 0 6 = 431271398242334376947062439149568 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized04Row01 (P : ℝ) :
    earlyCollapsedZRow 4 1 P = (-86936809460495746999593791972179968:ℝ)*P^0 + (10860881906793959888893100996165632:ℝ)*P^1 + (-37865768134367614765579596814090240:ℝ)*P^2 + (258974804470338192041479779527950336:ℝ)*P^3 + (260529137213677795329943713713487872:ℝ)*P^4 + (-55202048970577392887519495240286208:ℝ)*P^5 + (1125739461660124688043516973285376:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 4 1 0 = -86936809460495746999593791972179968 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 4 1 1 = 10860881906793959888893100996165632 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 4 1 2 = -37865768134367614765579596814090240 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 4 1 3 = 258974804470338192041479779527950336 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 4 1 4 = 260529137213677795329943713713487872 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 4 1 5 = -55202048970577392887519495240286208 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 4 1 6 = 1125739461660124688043516973285376 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized04Row02 (P : ℝ) :
    earlyCollapsedZRow 4 2 P = (677473527694755370883961295077376:ℝ)*P^0 + (27947882159814007035108721934729216:ℝ)*P^1 + (-13340725497750619834174242566307840:ℝ)*P^2 + (-16771198136226582891828658617974784:ℝ)*P^3 + (125104760736142240460982339736567808:ℝ)*P^4 + (-41609271171614483077504109341048832:ℝ)*P^5 + (1139779482692374455835423765037056:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 4 2 0 = 677473527694755370883961295077376 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 4 2 1 = 27947882159814007035108721934729216 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 4 2 2 = -13340725497750619834174242566307840 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 4 2 3 = -16771198136226582891828658617974784 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 4 2 4 = 125104760736142240460982339736567808 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 4 2 5 = -41609271171614483077504109341048832 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 4 2 6 = 1139779482692374455835423765037056 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized04Row03 (P : ℝ) :
    earlyCollapsedZRow 4 3 P = (4475621875300704495738646078619648:ℝ)*P^0 + (-9411755403600852329219694886518784:ℝ)*P^1 + (11276206059385695285659318514417664:ℝ)*P^2 + (-31551996102661781919380516643799040:ℝ)*P^3 + (3846843177028850833740236015075328:ℝ)*P^4 + (-11206013667716080810727122947932160:ℝ)*P^5 + (525868511241539711465894548537344:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 4 3 0 = 4475621875300704495738646078619648 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 4 3 1 = -9411755403600852329219694886518784 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 4 3 2 = 11276206059385695285659318514417664 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 4 3 3 = -31551996102661781919380516643799040 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 4 3 4 = 3846843177028850833740236015075328 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 4 3 5 = -11206013667716080810727122947932160 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 4 3 6 = 525868511241539711465894548537344 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized04Row04 (P : ℝ) :
    earlyCollapsedZRow 4 4 P = (-1086965380789632934191567377793024:ℝ)*P^0 + (1582525423097929373198172178481152:ℝ)*P^1 + (-1575991004196171909802425122357248:ℝ)*P^2 + (7174189414382154077383865761529856:ℝ)*P^3 + (-8617558908206278423824818358190080:ℝ)*P^4 + (826118304048061310292992421134336:ℝ)*P^5 + (77782789062904662510274121105408:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 4 4 0 = -1086965380789632934191567377793024 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 4 4 1 = 1582525423097929373198172178481152 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 4 4 2 = -1575991004196171909802425122357248 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 4 4 3 = 7174189414382154077383865761529856 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 4 4 4 = -8617558908206278423824818358190080 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 4 4 5 = 826118304048061310292992421134336 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 4 4 6 = 77782789062904662510274121105408 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized04Row05 (P : ℝ) :
    earlyCollapsedZRow 4 5 P = (110181346350541918096586304061440:ℝ)*P^0 + (-49813723344951270306609130438656:ℝ)*P^1 + (-914081459974336167739170441494528:ℝ)*P^2 + (1223815871643647921157677798522880:ℝ)*P^3 + (-98046774011033761069325755809792:ℝ)*P^4 + (667255098560832693015707060076544:ℝ)*P^5 + (-17943710928178135583414302834688:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 4 5 0 = 110181346350541918096586304061440 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 4 5 1 = -49813723344951270306609130438656 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 4 5 2 = -914081459974336167739170441494528 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 4 5 3 = 1223815871643647921157677798522880 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 4 5 4 = -98046774011033761069325755809792 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 4 5 5 = 667255098560832693015707060076544 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 4 5 6 = -17943710928178135583414302834688 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized04Row06 (P : ℝ) :
    earlyCollapsedZRow 4 6 P = (1945522715722665351586275311616:ℝ)*P^0 + (-76135239366194928901670039486464:ℝ)*P^1 + (427634618158586174305892925489152:ℝ)*P^2 + (-667509818442741592825742004453376:ℝ)*P^3 + (301087730109597942964245330903040:ℝ)*P^4 + (-32678551556630203071064527765504:ℝ)*P^5 + (-4916731606646337364210321342464:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 4 6 0 = 1945522715722665351586275311616 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 4 6 1 = -76135239366194928901670039486464 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 4 6 2 = 427634618158586174305892925489152 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 4 6 3 = -667509818442741592825742004453376 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 4 6 4 = 301087730109597942964245330903040 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 4 6 5 = -32678551556630203071064527765504 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 4 6 6 = -4916731606646337364210321342464 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized04Row07 (P : ℝ) :
    earlyCollapsedZRow 4 7 P = (-2626840526543877428956032884736:ℝ)*P^0 + (23580141944256005474713581142016:ℝ)*P^1 + (-80489865479942749520159632728064:ℝ)*P^2 + (104635919065913360270032173400064:ℝ)*P^3 + (-34875893263598318376425269944320:ℝ)*P^4 + (-15992858512471763324345131515904:ℝ)*P^5 + (542748753551785529287100063744:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 4 7 0 = -2626840526543877428956032884736 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 4 7 1 = 23580141944256005474713581142016 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 4 7 2 = -80489865479942749520159632728064 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 4 7 3 = 104635919065913360270032173400064 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 4 7 4 = -34875893263598318376425269944320 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 4 7 5 = -15992858512471763324345131515904 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 4 7 6 = 542748753551785529287100063744 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized04Row08 (P : ℝ) :
    earlyCollapsedZRow 4 8 P = (485644879818039236395089231872:ℝ)*P^0 + (-3400491442336953802384530436096:ℝ)*P^1 + (8425307180285208005074448992256:ℝ)*P^2 + (-8193460317733092106588551487488:ℝ)*P^3 + (964595276358275661579838197760:ℝ)*P^4 + (2409490883685577529956553248768:ℝ)*P^5 + (90382684135378043913767446528:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 4 8 0 = 485644879818039236395089231872 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 4 8 1 = -3400491442336953802384530436096 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 4 8 2 = 8425307180285208005074448992256 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 4 8 3 = -8193460317733092106588551487488 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 4 8 4 = 964595276358275661579838197760 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 4 8 5 = 2409490883685577529956553248768 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 4 8 6 = 90382684135378043913767446528 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized04Row09 (P : ℝ) :
    earlyCollapsedZRow 4 9 P = (-50876306239004335024026011648:ℝ)*P^0 + (280863641459378633773564119040:ℝ)*P^1 + (-528467987987927752532388731904:ℝ)*P^2 + (336389744879723794114494513152:ℝ)*P^3 + (82293221108826902166960918528:ℝ)*P^4 + (-142767868795192649446287091712:ℝ)*P^5 + (-17676508175609168296278035456:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 4 9 0 = -50876306239004335024026011648 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 4 9 1 = 280863641459378633773564119040 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 4 9 2 = -528467987987927752532388731904 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 4 9 3 = 336389744879723794114494513152 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 4 9 4 = 82293221108826902166960918528 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 4 9 5 = -142767868795192649446287091712 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 4 9 6 = -17676508175609168296278035456 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized04Row10 (P : ℝ) :
    earlyCollapsedZRow 4 10 P = (3273624784106786557860926976:ℝ)*P^0 + (-13980187140592088573942916096:ℝ)*P^1 + (19843336167691120789624607232:ℝ)*P^2 + (-5818863279499139602196305920:ℝ)*P^3 + (-7472327569124546359197255168:ℝ)*P^4 + (3960421829852926081900280832:ℝ)*P^5 + (1163488348905264253824966144:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 4 10 0 = 3273624784106786557860926976 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 4 10 1 = -13980187140592088573942916096 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 4 10 2 = 19843336167691120789624607232 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 4 10 3 = -5818863279499139602196305920 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 4 10 4 = -7472327569124546359197255168 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 4 10 5 = 3960421829852926081900280832 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 4 10 6 = 1163488348905264253824966144 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized04Row11 (P : ℝ) :
    earlyCollapsedZRow 4 11 P = (-126291161023450178005087488:ℝ)*P^0 + (414795933674349306845262336:ℝ)*P^1 + (-416735479109054399679237888:ℝ)*P^2 + (-43447910187923538551313408:ℝ)*P^3 + (238947725498236644205165824:ℝ)*P^4 + (-39823272766582496612974080:ℝ)*P^5 + (-36613490150234209869732096:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 4 11 0 = -126291161023450178005087488 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 4 11 1 = 414795933674349306845262336 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 4 11 2 = -416735479109054399679237888 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 4 11 3 = -43447910187923538551313408 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 4 11 4 = 238947725498236644205165824 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 4 11 5 = -39823272766582496612974080 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 4 11 6 = -36613490150234209869732096 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized04Row12 (P : ℝ) :
    earlyCollapsedZRow 4 12 P = (2661443894920996774987776:ℝ)*P^0 + (-6768527531834076536973312:ℝ)*P^1 + (4000472110664422144045056:ℝ)*P^2 + (3089427310756252699398144:ℝ)*P^3 + (-3266176835847468580927488:ℝ)*P^4 + (-257138064623036392925184:ℝ)*P^5 + (540499115962909892395008:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 4 12 0 = 2661443894920996774987776 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 4 12 1 = -6768527531834076536973312 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 4 12 2 = 4000472110664422144045056 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 4 12 3 = 3089427310756252699398144 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 4 12 4 = -3266176835847468580927488 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 4 12 5 = -257138064623036392925184 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 4 12 6 = 540499115962909892395008 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized04Row13 (P : ℝ) :
    earlyCollapsedZRow 4 13 P = (-23433574267641042747648:ℝ)*P^0 + (46867148535282085495296:ℝ)*P^1 + (-7173543143155421249280:ℝ)*P^2 + (-32520062248971242996736:ℝ)*P^3 + (13439413480442197360896:ℝ)*P^4 + (5641235288086848274944:ℝ)*P^5 + (-2820617644043424137472:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 4 13 0 = -23433574267641042747648 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 4 13 1 = 46867148535282085495296 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 4 13 2 = -7173543143155421249280 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 4 13 3 = -32520062248971242996736 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 4 13 4 = 13439413480442197360896 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 4 13 5 = 5641235288086848274944 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 4 13 6 = -2820617644043424137472 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

theorem earlyGapValue04 (Y P : ℝ) :
    eval (4:ℝ) (earlyGapPolynomial Y P) =
      eval (4:ℝ) (earlyGapCoefficientPolynomial Y P) := by
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval]
  have hc : (4:ℝ) = ((4:ℤ):ℝ) := by norm_num
  rw [show (∑ i ∈ Finset.range 14, (4:ℝ)^i * gapEarlyYRow i Y P) =
    ∑ i ∈ Finset.range 14, ((4:ℤ):ℝ)^i * gapEarlyYRow i Y P from by rw [←hc]]
  rw [earlyGapCoefficients_collapse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [earlySpecialized04Row00,earlySpecialized04Row01,earlySpecialized04Row02,earlySpecialized04Row03,earlySpecialized04Row04,earlySpecialized04Row05,earlySpecialized04Row06,earlySpecialized04Row07,earlySpecialized04Row08,earlySpecialized04Row09,earlySpecialized04Row10,earlySpecialized04Row11,earlySpecialized04Row12,earlySpecialized04Row13]
  unfold gapEarlyExpr coreHalfGapNumerator coreHalfGapZ
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

#print axioms earlyGapValue04
end QuantumFormalizations.HammingBound

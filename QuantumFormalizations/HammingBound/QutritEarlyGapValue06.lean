module

import QuantumFormalizations.HammingBound.QutritEarlyGapValue05
public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolationCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem earlySpecialized06Row00 (P : ℝ) :
    earlyCollapsedZRow 6 0 P = (619295009637625912349824740636229632:ℝ)*P^0 + (-685128874151203268453513192810741760:ℝ)*P^1 + (60930568355125056491877915142914048:ℝ)*P^2 + (1037068638872722531021043914002923520:ℝ)*P^3 + (371367881124495421486087810849701888:ℝ)*P^4 + (-113464995551013694818267520208732160:ℝ)*P^5 + (2690273991785411241334115953016832:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 6 0 0 = 619295009637625912349824740636229632 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 6 0 1 = -685128874151203268453513192810741760 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 6 0 2 = 60930568355125056491877915142914048 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 6 0 3 = 1037068638872722531021043914002923520 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 6 0 4 = 371367881124495421486087810849701888 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 6 0 5 = -113464995551013694818267520208732160 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 6 0 6 = 2690273991785411241334115953016832 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized06Row01 (P : ℝ) :
    earlyCollapsedZRow 6 1 P = (232223533789864460888860691784265728:ℝ)*P^0 + (-127268986115438928127409133013696512:ℝ)*P^1 + (75040690468553266006208269542666240:ℝ)*P^2 + (-487869278880051097001795982880014336:ℝ)*P^3 + (-328336464347325914974775086415818752:ℝ)*P^4 + (140668205675078200043276940950765568:ℝ)*P^5 + (-4226283564740808047353879658459136:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 6 1 0 = 232223533789864460888860691784265728 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 6 1 1 = -127268986115438928127409133013696512 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 6 1 2 = 75040690468553266006208269542666240 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 6 1 3 = -487869278880051097001795982880014336 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 6 1 4 = -328336464347325914974775086415818752 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 6 1 5 = 140668205675078200043276940950765568 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 6 1 6 = -4226283564740808047353879658459136 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized06Row02 (P : ℝ) :
    earlyCollapsedZRow 6 2 P = (32522671187546876388758740577163264:ℝ)*P^0 + (39846795006627526323467207278485504:ℝ)*P^1 + (-2747606107853874376941131027589120:ℝ)*P^2 + (-55526085861114296409120378518224896:ℝ)*P^3 + (54726182053264444591287949880788992:ℝ)*P^4 + (-53757015314872200874918836651859968:ℝ)*P^5 + (2377324706120188230267834990004224:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 6 2 0 = 32522671187546876388758740577163264 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 6 2 1 = 39846795006627526323467207278485504 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 6 2 2 = -2747606107853874376941131027589120 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 6 2 3 = -55526085861114296409120378518224896 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 6 2 4 = 54726182053264444591287949880788992 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 6 2 5 = -53757015314872200874918836651859968 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 6 2 6 = 2377324706120188230267834990004224 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized06Row03 (P : ℝ) :
    earlyCollapsedZRow 6 3 P = (91822687389610888207515593524992:ℝ)*P^0 + (18194523181356011667839088749973504:ℝ)*P^1 + (-11303629790947671232931807387245824:ℝ)*P^2 + (22441779655000519166180252910305280:ℝ)*P^3 + (19178013616057037695351790023771392:ℝ)*P^4 + (1468044784256344136519307949486080:ℝ)*P^5 + (-454564690943479498520414906183424:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 6 3 0 = 91822687389610888207515593524992 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 6 3 1 = 18194523181356011667839088749973504 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 6 3 2 = -11303629790947671232931807387245824 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 6 3 3 = 22441779655000519166180252910305280 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 6 3 4 = 19178013616057037695351790023771392 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 6 3 5 = 1468044784256344136519307949486080 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 6 3 6 = -454564690943479498520414906183424 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized06Row04 (P : ℝ) :
    earlyCollapsedZRow 6 4 P = (-961361401419286546773196186914816:ℝ)*P^0 + (2562970028452344528002242313430528:ℝ)*P^1 + (-2256412256145865010009896342221312:ℝ)*P^2 + (6161164268983644830563949012112384:ℝ)*P^3 + (-3580989737454096155973188971269120:ℝ)*P^4 + (2818366606960267322874477836404224:ℝ)*P^5 + (-56246448365766520210493509759488:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 6 4 0 = -961361401419286546773196186914816 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 6 4 1 = 2562970028452344528002242313430528 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 6 4 2 = -2256412256145865010009896342221312 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 6 4 3 = 6161164268983644830563949012112384 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 6 4 4 = -3580989737454096155973188971269120 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 6 4 5 = 2818366606960267322874477836404224 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 6 4 6 = -56246448365766520210493509759488 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized06Row05 (P : ℝ) :
    earlyCollapsedZRow 6 5 P = (-187514220190105218090468225473280:ℝ)*P^0 + (142110930935158727584431626804736:ℝ)*P^1 + (121302957202620367462094420736768:ℝ)*P^2 + (377709815803324292698000925445120:ℝ)*P^3 + (-787377542377542901727772091108608:ℝ)*P^4 + (-191433721505426675678462045612544:ℝ)*P^5 + (26728920770039475209704013131008:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 6 5 0 = -187514220190105218090468225473280 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 6 5 1 = 142110930935158727584431626804736 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 6 5 2 = 121302957202620367462094420736768 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 6 5 3 = 377709815803324292698000925445120 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 6 5 4 = -787377542377542901727772091108608 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 6 5 5 = -191433721505426675678462045612544 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 6 5 6 = 26728920770039475209704013131008 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized06Row06 (P : ℝ) :
    earlyCollapsedZRow 6 6 P = (-13937519800045823540238269485056:ℝ)*P^0 + (-6335929969889079779488939309056:ℝ)*P^1 + (133451925651072136450906428653568:ℝ)*P^2 + (-176354629458264317738528446961664:ℝ)*P^3 + (49769395107142694780724498708480:ℝ)*P^4 + (-78253356907031313403078450753536:ℝ)*P^5 + (389734068971771480673586059264:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 6 6 0 = -13937519800045823540238269485056 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 6 6 1 = -6335929969889079779488939309056 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 6 6 2 = 133451925651072136450906428653568 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 6 6 3 = -176354629458264317738528446961664 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 6 6 4 = 49769395107142694780724498708480 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 6 6 5 = -78253356907031313403078450753536 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 6 6 6 = 389734068971771480673586059264 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized06Row07 (P : ℝ) :
    earlyCollapsedZRow 6 7 P = (71949185130504564726791947776:ℝ)*P^0 + (-4771147788050644180659510245376:ℝ)*P^1 + (30659781268007487238935318879744:ℝ)*P^2 + (-47142250511910774134627244017664:ℝ)*P^3 + (18650241076159741676803921267200:ℝ)*P^4 + (580639766289448040685636009984:ℝ)*P^5 + (-630919468338752838447214308864:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 6 7 0 = 71949185130504564726791947776 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 6 7 1 = -4771147788050644180659510245376 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 6 7 2 = 30659781268007487238935318879744 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 6 7 3 = -47142250511910774134627244017664 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 6 7 4 = 18650241076159741676803921267200 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 6 7 5 = 580639766289448040685636009984 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 6 7 6 = -630919468338752838447214308864 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized06Row08 (P : ℝ) :
    earlyCollapsedZRow 6 8 P = (115513031054462392273410367488:ℝ)*P^0 + (-1072395894561122688560232643584:ℝ)*P^1 + (3944794139098562292063737969664:ℝ)*P^2 + (-5044493555501043554828946542592:ℝ)*P^3 + (1229143365265539747454380748800:ℝ)*P^4 + (1139472543764580894596949691392:ℝ)*P^5 + (-23512252401205432377238637568:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 6 8 0 = 115513031054462392273410367488 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 6 8 1 = -1072395894561122688560232643584 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 6 8 2 = 3944794139098562292063737969664 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 6 8 3 = -5044493555501043554828946542592 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 6 8 4 = 1229143365265539747454380748800 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 6 8 5 = 1139472543764580894596949691392 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 6 8 6 = -23512252401205432377238637568 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized06Row09 (P : ℝ) :
    earlyCollapsedZRow 6 9 P = (15893628054030053619549239808:ℝ)*P^0 + (-124450328643466377973998873600:ℝ)*P^1 + (306980860275008635165674591744:ℝ)*P^2 + (-270973199517207293425424781312:ℝ)*P^3 + (-7938835309292652101437198848:ℝ)*P^4 + (99175900169236068221737761792:ℝ)*P^5 + (6578648468314747657476604416:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 6 9 0 = 15893628054030053619549239808 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 6 9 1 = -124450328643466377973998873600 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 6 9 2 = 306980860275008635165674591744 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 6 9 3 = -270973199517207293425424781312 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 6 9 4 = -7938835309292652101437198848 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 6 9 5 = 99175900169236068221737761792 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 6 9 6 = 6578648468314747657476604416 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized06Row10 (P : ℝ) :
    earlyCollapsedZRow 6 10 P = (1404502253151669892460427264:ℝ)*P^0 + (-8068206718130965367203436544:ℝ)*P^1 + (14180371355046644637481064448:ℝ)*P^2 + (-6721259656718545708601272320:ℝ)*P^3 + (-4249755716248416360690450432:ℝ)*P^4 + (3512670122108448075767021568:ℝ)*P^5 + (709978032413857625957462016:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 6 10 0 = 1404502253151669892460427264 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 6 10 1 = -8068206718130965367203436544 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 6 10 2 = 14180371355046644637481064448 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 6 10 3 = -6721259656718545708601272320 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 6 10 4 = -4249755716248416360690450432 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 6 10 5 = 3512670122108448075767021568 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 6 10 6 = 709978032413857625957462016 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized06Row11 (P : ℝ) :
    earlyCollapsedZRow 6 11 P = (74972289283809723959747328:ℝ)*P^0 + (-296201857881794526075488256:ℝ)*P^1 + (359090114769673518917484288:ℝ)*P^2 + (-17905926740902123157010432:ℝ)*P^3 + (-186886641507281359464201984:ℝ)*P^4 + (47067455642925178393067520:ℝ)*P^5 + (28385539506115592628116736:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 6 11 0 = 74972289283809723959747328 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 6 11 1 = -296201857881794526075488256 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 6 11 2 = 359090114769673518917484288 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 6 11 3 = -17905926740902123157010432 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 6 11 4 = -186886641507281359464201984 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 6 11 5 = 47067455642925178393067520 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 6 11 6 = 28385539506115592628116736 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized06Row12 (P : ℝ) :
    earlyCollapsedZRow 6 12 P = (2099038112497611749044224:ℝ)*P^0 + (-5782404467754977962572288:ℝ)*P^1 + (4026296865979781660542464:ℝ)*P^2 + (2346541038804663524146176:ℝ)*P^3 + (-3061101341257017273050112:ℝ)*P^4 + (-118098206640189956030976:ℝ)*P^5 + (489727998370128257920512:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 6 12 0 = 2099038112497611749044224 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 6 12 1 = -5782404467754977962572288 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 6 12 2 = 4026296865979781660542464 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 6 12 3 = 2346541038804663524146176 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 6 12 4 = -3061101341257017273050112 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 6 12 5 = -118098206640189956030976 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 6 12 6 = 489727998370128257920512 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized06Row13 (P : ℝ) :
    earlyCollapsedZRow 6 13 P = (23433574267641042747648:ℝ)*P^0 + (-46867148535282085495296:ℝ)*P^1 + (7173543143155421249280:ℝ)*P^2 + (32520062248971242996736:ℝ)*P^3 + (-13439413480442197360896:ℝ)*P^4 + (-5641235288086848274944:ℝ)*P^5 + (2820617644043424137472:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 6 13 0 = 23433574267641042747648 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 6 13 1 = -46867148535282085495296 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 6 13 2 = 7173543143155421249280 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 6 13 3 = 32520062248971242996736 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 6 13 4 = -13439413480442197360896 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 6 13 5 = -5641235288086848274944 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 6 13 6 = 2820617644043424137472 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

theorem earlyGapValue06 (Y P : ℝ) :
    eval (6:ℝ) (earlyGapPolynomial Y P) =
      eval (6:ℝ) (earlyGapCoefficientPolynomial Y P) := by
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval]
  have hc : (6:ℝ) = ((6:ℤ):ℝ) := by norm_num
  rw [show (∑ i ∈ Finset.range 14, (6:ℝ)^i * gapEarlyYRow i Y P) =
    ∑ i ∈ Finset.range 14, ((6:ℤ):ℝ)^i * gapEarlyYRow i Y P from by rw [←hc]]
  rw [earlyGapCoefficients_collapse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [earlySpecialized06Row00,earlySpecialized06Row01,earlySpecialized06Row02,earlySpecialized06Row03,earlySpecialized06Row04,earlySpecialized06Row05,earlySpecialized06Row06,earlySpecialized06Row07,earlySpecialized06Row08,earlySpecialized06Row09,earlySpecialized06Row10,earlySpecialized06Row11,earlySpecialized06Row12,earlySpecialized06Row13]
  unfold gapEarlyExpr coreHalfGapNumerator coreHalfGapZ
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

#print axioms earlyGapValue06
end QuantumFormalizations.HammingBound

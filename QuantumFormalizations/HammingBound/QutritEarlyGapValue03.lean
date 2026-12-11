module

import QuantumFormalizations.HammingBound.QutritEarlyGapValue02
public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolationCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem earlySpecialized03Row00 (P : ℝ) :
    earlyCollapsedZRow 3 0 P = (136097717144332527185627770627322916:ℝ)*P^0 + (-62491844940548741574592374641676240:ℝ)*P^1 + (17310065121490333579778752703880804:ℝ)*P^2 + (121705035239474544557610396421881120:ℝ)*P^3 + (72796481463187624753167769193646924:ℝ)*P^4 + (-8023711781941631332540453079200080:ℝ)*P^5 + (101582774207012558383008118400556:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 3 0 0 = 136097717144332527185627770627322916 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 3 0 1 = -62491844940548741574592374641676240 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 3 0 2 = 17310065121490333579778752703880804 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 3 0 3 = 121705035239474544557610396421881120 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 3 0 4 = 72796481463187624753167769193646924 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 3 0 5 = -8023711781941631332540453079200080 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 3 0 6 = 101582774207012558383008118400556 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized03Row01 (P : ℝ) :
    earlyCollapsedZRow 3 1 P = (-59664032486928041706292807127511936:ℝ)*P^0 + (-7789834872721679451859986179502816:ℝ)*P^1 + (-13990407620524413605918473412544480:ℝ)*P^2 + (277580766440024505677322492353560512:ℝ)*P^3 + (334442102608583958846297609005465664:ℝ)*P^4 + (-47550371259539947468474645535522016:ℝ)*P^5 + (736930298024897338896262451587872:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 3 1 0 = -59664032486928041706292807127511936 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 3 1 1 = -7789834872721679451859986179502816 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 3 1 2 = -13990407620524413605918473412544480 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 3 1 3 = 277580766440024505677322492353560512 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 3 1 4 = 334442102608583958846297609005465664 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 3 1 5 = -47550371259539947468474645535522016 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 3 1 6 = 736930298024897338896262451587872 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized03Row02 (P : ℝ) :
    earlyCollapsedZRow 3 2 P = (-27329741199464768078336855440913628:ℝ)*P^0 + (54609301569660685172916122284116912:ℝ)*P^1 + (-17614568611723764833504811638070300:ℝ)*P^2 + (-44550766863809245172333522492856288:ℝ)*P^3 + (504452496866702225210564168506876236:ℝ)*P^4 + (-104822348761003891238916476957755344:ℝ)*P^5 + (2126068763552345904264013145834412:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 3 2 0 = -27329741199464768078336855440913628 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 3 2 1 = 54609301569660685172916122284116912 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 3 2 2 = -17614568611723764833504811638070300 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 3 2 3 = -44550766863809245172333522492856288 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 3 2 4 = 504452496866702225210564168506876236 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 3 2 5 = -104822348761003891238916476957755344 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 3 2 6 = 2126068763552345904264013145834412 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized03Row03 (P : ℝ) :
    earlyCollapsedZRow 3 3 P = (31987855090469878689833334810651096:ℝ)*P^0 + (-53950257031676716596013684875223488:ℝ)*P^1 + (95481991128856951137746510368568568:ℝ)*P^2 + (-305350224157541102712473906348169600:ℝ)*P^3 + (194240180598383924603527569892225416:ℝ)*P^4 + (-96197447063982153083717938849778880:ℝ)*P^5 + (2976964970162842884856464438654888:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 3 3 0 = 31987855090469878689833334810651096 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 3 3 1 = -53950257031676716596013684875223488 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 3 3 2 = 95481991128856951137746510368568568 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 3 3 3 = -305350224157541102712473906348169600 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 3 3 4 = 194240180598383924603527569892225416 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 3 3 5 = -96197447063982153083717938849778880 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 3 3 6 = 2976964970162842884856464438654888 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized03Row04 (P : ℝ) :
    earlyCollapsedZRow 3 4 P = (-12434566203055227310498788769019088:ℝ)*P^0 + (25164218019642349490236533517513344:ℝ)*P^1 + (-13541436773966344049561819557032336:ℝ)*P^2 + (74243548398810329574341712830860032:ℝ)*P^3 + (-129662755149633172593534612410920560:ℝ)*P^4 + (-15874946608815397393770079561719168:ℝ)*P^5 + (1810975541997571579388311661524176:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 3 4 0 = -12434566203055227310498788769019088 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 3 4 1 = 25164218019642349490236533517513344 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 3 4 2 = -13541436773966344049561819557032336 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 3 4 3 = 74243548398810329574341712830860032 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 3 4 4 = -129662755149633172593534612410920560 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 3 4 5 = -15874946608815397393770079561719168 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 3 4 6 = 1810975541997571579388311661524176 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized03Row05 (P : ℝ) :
    earlyCollapsedZRow 3 5 P = (1311905120048574765109287695143200:ℝ)*P^0 + (6802581892508842895559440959339008:ℝ)*P^1 + (-65529195819958016014587474063590496:ℝ)*P^2 + (107533216588811667440140509570524160:ℝ)*P^3 + (-46181764464269033669151885700104864:ℝ)*P^4 + (22552757816256233587965901274178048:ℝ)*P^5 + (-24934885622174506280931568781856:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 3 5 0 = 1311905120048574765109287695143200 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 3 5 1 = 6802581892508842895559440959339008 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 3 5 2 = -65529195819958016014587474063590496 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 3 5 3 = 107533216588811667440140509570524160 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 3 5 4 = -46181764464269033669151885700104864 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 3 5 5 = 22552757816256233587965901274178048 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 3 5 6 = -24934885622174506280931568781856 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized03Row06 (P : ℝ) :
    earlyCollapsedZRow 3 6 P = (1235762121452051922913949961192192:ℝ)*P^0 + (-12616171256023987504973916801385728:ℝ)*P^1 + (48598127687797782396737206306189824:ℝ)*P^2 + (-70350282986960481212515021699087872:ℝ)*P^3 + (31355952466330269420832834546072320:ℝ)*P^4 + (3018910137506132149809539950609152:ℝ)*P^5 + (-417623721966987795001541009829888:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 3 6 0 = 1235762121452051922913949961192192 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 3 6 1 = -12616171256023987504973916801385728 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 3 6 2 = 48598127687797782396737206306189824 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 3 6 3 = -70350282986960481212515021699087872 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 3 6 4 = 31355952466330269420832834546072320 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 3 6 5 = 3018910137506132149809539950609152 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 3 6 6 = -417623721966987795001541009829888 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized03Row07 (P : ℝ) :
    earlyCollapsedZRow 3 7 P = (-787944165071075180191732095378432:ℝ)*P^0 + (5799895319024568485391000920804352:ℝ)*P^1 + (-16055499935893264841510415467900928:ℝ)*P^2 + (18453620932780141870402257474213888:ℝ)*P^3 + (-5293271199341179294847890011694080:ℝ)*P^4 + (-3661695834298166318581547146257408:ℝ)*P^5 + (-2419781428530929168659461998592:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 3 7 0 = -787944165071075180191732095378432 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 3 7 1 = 5799895319024568485391000920804352 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 3 7 2 = -16055499935893264841510415467900928 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 3 7 3 = 18453620932780141870402257474213888 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 3 7 4 = -5293271199341179294847890011694080 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 3 7 5 = -3661695834298166318581547146257408 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 3 7 6 = -2419781428530929168659461998592 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized03Row08 (P : ℝ) :
    earlyCollapsedZRow 3 8 P = (236446629959680836790131266310144:ℝ)*P^0 + (-1402875545618889298020768828936192:ℝ)*P^1 + (3010480526182462806148290493857792:ℝ)*P^2 + (-2538382742960311452404416527507456:ℝ)*P^3 + (111761193323763823010938722570240:ℝ)*P^4 + (822431100430911666167449648459776:ℝ)*P^5 + (51176035507865641399912709431296:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 3 8 0 = 236446629959680836790131266310144 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 3 8 1 = -1402875545618889298020768828936192 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 3 8 2 = 3010480526182462806148290493857792 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 3 8 3 = -2538382742960311452404416527507456 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 3 8 4 = 111761193323763823010938722570240 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 3 8 5 = 822431100430911666167449648459776 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 3 8 6 = 51176035507865641399912709431296 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized03Row09 (P : ℝ) :
    earlyCollapsedZRow 3 9 P = (-42423137546879374196886697476096:ℝ)*P^0 + (203071072337576918640758091202560:ℝ)*P^1 + (-341976785532702945993647267954688:ℝ)*P^2 + (183351156298557379202515981860864:ℝ)*P^3 + (70292510741536798712421734055936:ℝ)*P^4 + (-84695100324323774969879860690944:ℝ)*P^5 + (-13084340408108720622655893061632:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 3 9 0 = -42423137546879374196886697476096 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 3 9 1 = 203071072337576918640758091202560 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 3 9 2 = -341976785532702945993647267954688 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 3 9 3 = 183351156298557379202515981860864 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 3 9 4 = 70292510741536798712421734055936 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 3 9 5 = -84695100324323774969879860690944 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 3 9 6 = -13084340408108720622655893061632 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized03Row10 (P : ℝ) :
    earlyCollapsedZRow 3 10 P = (4732825422013588062671842639872:ℝ)*P^0 + (-18170607694044801208418419802112:ℝ)*P^1 + (23468839171886995251967827247104:ℝ)*P^2 + (-5005098112015485591104518225920:ℝ)*P^3 + (-9599174634611261894547142803456:ℝ)*P^4 + (4212082996839554114523727724544:ℝ)*P^5 + (1470873192588966824584110931968:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 3 10 0 = 4732825422013588062671842639872 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 3 10 1 = -18170607694044801208418419802112 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 3 10 2 = 23468839171886995251967827247104 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 3 10 3 = -5005098112015485591104518225920 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 3 10 4 = -9599174634611261894547142803456 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 3 10 5 = 4212082996839554114523727724544 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 3 10 6 = 1470873192588966824584110931968 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized03Row11 (P : ℝ) :
    earlyCollapsedZRow 3 11 P = (-320759170274107225813441314816:ℝ)*P^0 + (985597565169260337382742556672:ℝ)*P^1 + (-909496453200251576776794832896:ℝ)*P^2 + (-163444117735783031987926204416:ℝ)*P^3 + (544595000330398630748442329088:ℝ)*P^4 + (-71880182291106515404192481280:ℝ)*P^5 + (-84050198858755562586114097152:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 3 11 0 = -320759170274107225813441314816 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 3 11 1 = 985597565169260337382742556672 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 3 11 2 = -909496453200251576776794832896 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 3 11 3 = -163444117735783031987926204416 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 3 11 4 = 544595000330398630748442329088 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 3 11 5 = -71880182291106515404192481280 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 3 11 6 = -84050198858755562586114097152 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized03Row12 (P : ℝ) :
    earlyCollapsedZRow 3 12 P = (12053081235999495323482324992:ℝ)*P^0 + (-29743468805626371375815983104:ℝ)*P^1 + (16333044666395616812221857792:ℝ)*P^2 + (14175725349814465687650828288:ℝ)*P^3 + (-13798254932552475586011856896:ℝ)*P^4 + (-1337991141844826568180891648:ℝ)*P^5 + (2317863627814095706653720576:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 3 12 0 = 12053081235999495323482324992 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 3 12 1 = -29743468805626371375815983104 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 3 12 2 = 16333044666395616812221857792 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 3 12 3 = 14175725349814465687650828288 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 3 12 4 = -13798254932552475586011856896 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 3 12 5 = -1337991141844826568180891648 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 3 12 6 = 2317863627814095706653720576 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized03Row13 (P : ℝ) :
    earlyCollapsedZRow 3 13 P = (-191967840400515422188732416:ℝ)*P^0 + (383935680801030844377464832:ℝ)*P^1 + (-58765665428729210874101760:ℝ)*P^2 + (-266404349943572422629261312:ℝ)*P^3 + (110095675231782480780460032:ℝ)*P^4 + (46212999480007461068341248:ℝ)*P^5 + (-23106499740003730534170624:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 3 13 0 = -191967840400515422188732416 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 3 13 1 = 383935680801030844377464832 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 3 13 2 = -58765665428729210874101760 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 3 13 3 = -266404349943572422629261312 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 3 13 4 = 110095675231782480780460032 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 3 13 5 = 46212999480007461068341248 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 3 13 6 = -23106499740003730534170624 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

theorem earlyGapValue03 (Y P : ℝ) :
    eval (3:ℝ) (earlyGapPolynomial Y P) =
      eval (3:ℝ) (earlyGapCoefficientPolynomial Y P) := by
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval]
  have hc : (3:ℝ) = ((3:ℤ):ℝ) := by norm_num
  rw [show (∑ i ∈ Finset.range 14, (3:ℝ)^i * gapEarlyYRow i Y P) =
    ∑ i ∈ Finset.range 14, ((3:ℤ):ℝ)^i * gapEarlyYRow i Y P from by rw [←hc]]
  rw [earlyGapCoefficients_collapse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [earlySpecialized03Row00,earlySpecialized03Row01,earlySpecialized03Row02,earlySpecialized03Row03,earlySpecialized03Row04,earlySpecialized03Row05,earlySpecialized03Row06,earlySpecialized03Row07,earlySpecialized03Row08,earlySpecialized03Row09,earlySpecialized03Row10,earlySpecialized03Row11,earlySpecialized03Row12,earlySpecialized03Row13]
  unfold gapEarlyExpr coreHalfGapNumerator coreHalfGapZ
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

#print axioms earlyGapValue03
end QuantumFormalizations.HammingBound

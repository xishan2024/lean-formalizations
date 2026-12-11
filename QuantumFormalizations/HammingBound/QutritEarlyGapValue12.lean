module

import QuantumFormalizations.HammingBound.QutritEarlyGapValue11
public import QuantumFormalizations.HammingBound.QutritEarlyGapInterpolationCoefficients

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix
open Polynomial

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem earlySpecialized12Row00 (P : ℝ) :
    earlyCollapsedZRow 12 0 P = (985678156580427610502297297306517504:ℝ)*P^0 + (-2073406095518832252086313498889420800:ℝ)*P^1 + (1132206597024974777442115903038160896:ℝ)*P^2 + (3029823655352597414499227155688325120:ℝ)*P^3 + (226702396012259875052439097888997376:ℝ)*P^4 + (-422135906768332807483750451977912320:ℝ)*P^5 + (17442417219865170601686469691572224:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 12 0 0 = 985678156580427610502297297306517504 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 12 0 1 = -2073406095518832252086313498889420800 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 12 0 2 = 1132206597024974777442115903038160896 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 12 0 3 = 3029823655352597414499227155688325120 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 12 0 4 = 226702396012259875052439097888997376 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 12 0 5 = -422135906768332807483750451977912320 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 12 0 6 = 17442417219865170601686469691572224 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized12Row01 (P : ℝ) :
    earlyCollapsedZRow 12 1 P = (3633045033553384101531300182861807616:ℝ)*P^0 + (-5601629684551647749503761828262969344:ℝ)*P^1 + (1873664186478060216563458201339822080:ℝ)*P^2 + (1028557712566592033756325997600309248:ℝ)*P^3 + (-466627833046655882215820549422055424:ℝ)*P^4 + (655628512403918363313455069274832896:ℝ)*P^5 + (-45990188312883293595578294301622272:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 12 1 0 = 3633045033553384101531300182861807616 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 12 1 1 = -5601629684551647749503761828262969344 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 12 1 2 = 1873664186478060216563458201339822080 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 12 1 3 = 1028557712566592033756325997600309248 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 12 1 4 = -466627833046655882215820549422055424 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 12 1 5 = 655628512403918363313455069274832896 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 12 1 6 = -45990188312883293595578294301622272 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized12Row02 (P : ℝ) :
    earlyCollapsedZRow 12 2 P = (3526324590382622325298480019681968128:ℝ)*P^0 + (-5252344725352201542929545098009772032:ℝ)*P^1 + (-3311779573178173767539172598317711360:ℝ)*P^2 + (-9437621211160450449663440482095071232:ℝ)*P^3 + (131043308854383957458544657691705344:ℝ)*P^4 + (1618156997746026188768823196548071424:ℝ)*P^5 + (-41111394284882055442227629994934272:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 12 2 0 = 3526324590382622325298480019681968128 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 12 2 1 = -5252344725352201542929545098009772032 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 12 2 2 = -3311779573178173767539172598317711360 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 12 2 3 = -9437621211160450449663440482095071232 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 12 2 4 = 131043308854383957458544657691705344 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 12 2 5 = 1618156997746026188768823196548071424 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 12 2 6 = -41111394284882055442227629994934272 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized12Row03 (P : ℝ) :
    earlyCollapsedZRow 12 3 P = (-317452313526680590500625703150616576:ℝ)*P^0 + (630206944949035030386847510923706368:ℝ)*P^1 + (-2875625034069504999069867748581900288:ℝ)*P^2 + (-5337714287269386834797585193255567360:ℝ)*P^3 + (110069201151083234976485593413648384:ℝ)*P^4 + (-2294125272933569377509851564536627200:ℝ)*P^5 + (177221636543252145085409781627420672:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 12 3 0 = -317452313526680590500625703150616576 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 12 3 1 = 630206944949035030386847510923706368 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 12 3 2 = -2875625034069504999069867748581900288 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 12 3 3 = -5337714287269386834797585193255567360 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 12 3 4 = 110069201151083234976485593413648384 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 12 3 5 = -2294125272933569377509851564536627200 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 12 3 6 = 177221636543252145085409781627420672 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized12Row04 (P : ℝ) :
    earlyCollapsedZRow 12 4 P = (26975998115336639482298122238558208:ℝ)*P^0 + (7895442304193773333034957798371885056:ℝ)*P^1 + (3830101034144485848773663536277815296:ℝ)*P^2 + (8343179163455343187071781458856378368:ℝ)*P^3 + (-863067285466147004982478544423485440:ℝ)*P^4 + (-2853687404264063772521255119044083712:ℝ)*P^5 + (17520229341122679192059976175386624:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 12 4 0 = 26975998115336639482298122238558208 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 12 4 1 = 7895442304193773333034957798371885056 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 12 4 2 = 3830101034144485848773663536277815296 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 12 4 3 = 8343179163455343187071781458856378368 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 12 4 4 = -863067285466147004982478544423485440 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 12 4 5 = -2853687404264063772521255119044083712 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 12 4 6 = 17520229341122679192059976175386624 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized12Row05 (P : ℝ) :
    earlyCollapsedZRow 12 5 P = (2991937447579943705866865202859868160:ℝ)*P^0 + (9648588363118627433421787245210304512:ℝ)*P^1 + (-656465774950514793541106420766572544:ℝ)*P^2 + (6348369133935988039050157202292080640:ℝ)*P^3 + (1530500993620419972193777648605855744:ℝ)*P^4 + (3073147857057041839837339593808084992:ℝ)*P^5 + (-279204069278488728613460333813858304:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 12 5 0 = 2991937447579943705866865202859868160 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 12 5 1 = 9648588363118627433421787245210304512 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 12 5 2 = -656465774950514793541106420766572544 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 12 5 3 = 6348369133935988039050157202292080640 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 12 5 4 = 1530500993620419972193777648605855744 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 12 5 5 = 3073147857057041839837339593808084992 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 12 5 6 = -279204069278488728613460333813858304 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized12Row06 (P : ℝ) :
    earlyCollapsedZRow 12 6 P = (1174363121486139934502351046620233728:ℝ)*P^0 + (4552490318035778316984948184922554368:ℝ)*P^1 + (-4411842369722339050308409857101021184:ℝ)*P^2 + (-50340041651523920478594547874070528:ℝ)*P^3 + (906308464332671792459545732569907200:ℝ)*P^4 + (2927376899501813276480560492016467968:ℝ)*P^5 + (22378574198491744969945486494056448:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 12 6 0 = 1174363121486139934502351046620233728 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 12 6 1 = 4552490318035778316984948184922554368 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 12 6 2 = -4411842369722339050308409857101021184 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 12 6 3 = -50340041651523920478594547874070528 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 12 6 4 = 906308464332671792459545732569907200 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 12 6 5 = 2927376899501813276480560492016467968 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 12 6 6 = 22378574198491744969945486494056448 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized12Row07 (P : ℝ) :
    earlyCollapsedZRow 12 7 P = (-1339629484730772481435828945179353088:ℝ)*P^0 + (-29241475912696772158222099594493952:ℝ)*P^1 + (774070131178245874213080010390560768:ℝ)*P^2 + (129964813953741934218013792686538752:ℝ)*P^3 + (-1958484247386223643115641624376483840:ℝ)*P^4 + (-1749651720481933385043754144938442752:ℝ)*P^5 + (226931640044800875364245189492006912:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 12 7 0 = -1339629484730772481435828945179353088 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 12 7 1 = -29241475912696772158222099594493952 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 12 7 2 = 774070131178245874213080010390560768 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 12 7 3 = 129964813953741934218013792686538752 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 12 7 4 = -1958484247386223643115641624376483840 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 12 7 5 = -1749651720481933385043754144938442752 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 12 7 6 = 226931640044800875364245189492006912 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized12Row08 (P : ℝ) :
    earlyCollapsedZRow 12 8 P = (-708327798974952542624569198363582464:ℝ)*P^0 + (-497754737831519502172044983859253248:ℝ)*P^1 + (2547876386886383288616362179631474688:ℝ)*P^2 + (-842756383783557461686191144718639104:ℝ)*P^3 + (-593870691262418425740411897427169280:ℝ)*P^4 + (-1710268868694029155304798216741031936:ℝ)*P^5 + (-13898749982417750258822519676205056:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 12 8 0 = -708327798974952542624569198363582464 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 12 8 1 = -497754737831519502172044983859253248 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 12 8 2 = 2547876386886383288616362179631474688 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 12 8 3 = -842756383783557461686191144718639104 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 12 8 4 = -593870691262418425740411897427169280 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 12 8 5 = -1710268868694029155304798216741031936 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 12 8 6 = -13898749982417750258822519676205056 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized12Row09 (P : ℝ) :
    earlyCollapsedZRow 12 9 P = (89817819762274302838304754260453376:ℝ)*P^0 + (5889348127006970598183966792468480:ℝ)*P^1 + (1125658241259610676539003075303769088:ℝ)*P^2 + (-2161362650783092141373046617854869504:ℝ)*P^3 + (839697042689456692204064785479450624:ℝ)*P^4 + (222062193623496650625005024879253504:ℝ)*P^5 + (-96739111835606779560694443332717568:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 12 9 0 = 89817819762274302838304754260453376 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 12 9 1 = 5889348127006970598183966792468480 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 12 9 2 = 1125658241259610676539003075303769088 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 12 9 3 = -2161362650783092141373046617854869504 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 12 9 4 = 839697042689456692204064785479450624 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 12 9 5 = 222062193623496650625005024879253504 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 12 9 6 = -96739111835606779560694443332717568 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized12Row10 (P : ℝ) :
    earlyCollapsedZRow 12 10 P = (40562299507058824503272902441993728:ℝ)*P^0 + (-66436359114829847231787278117465088:ℝ)*P^1 + (640679924335590141515531913578052096:ℝ)*P^2 + (-1196966411705263775049767102184990720:ℝ)*P^3 + (266938245130303729407591636482750976:ℝ)*P^4 + (430099568701413062862790706142974976:ℝ)*P^5 + (-6696563356674500839761441698707968:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 12 10 0 = 40562299507058824503272902441993728 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 12 10 1 = -66436359114829847231787278117465088 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 12 10 2 = 640679924335590141515531913578052096 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 12 10 3 = -1196966411705263775049767102184990720 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 12 10 4 = 266938245130303729407591636482750976 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 12 10 5 = 430099568701413062862790706142974976 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 12 10 6 = -6696563356674500839761441698707968 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized12Row11 (P : ℝ) :
    earlyCollapsedZRow 12 11 P = (-8429064036510513806513040902356224:ℝ)*P^0 + (-108581068521971410161857547907026432:ℝ)*P^1 + (321640830233845966474436188058409216:ℝ)*P^2 + (-219597016475639294928350529519227904:ℝ)*P^3 + (-90362941796952171287683043339582208:ℝ)*P^4 + (101130429988067457582890581682373120:ℝ)*P^5 + (17211479682204432496220978428837632:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 12 11 0 = -8429064036510513806513040902356224 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 12 11 1 = -108581068521971410161857547907026432 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 12 11 2 = 321640830233845966474436188058409216 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 12 11 3 = -219597016475639294928350529519227904 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 12 11 4 = -90362941796952171287683043339582208 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 12 11 5 = 101130429988067457582890581682373120 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 12 11 6 = 17211479682204432496220978428837632 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized12Row12 (P : ℝ) :
    earlyCollapsedZRow 12 12 P = (5700129486848821877050423895943168:ℝ)*P^0 + (-39088283314195403828966147734204416:ℝ)*P^1 + (56801474844158691406068298780428288:ℝ)*P^2 + (1631641703741823946800388436508672:ℝ)*P^3 + (-33854056360164011159293932738422784:ℝ)*P^4 + (4138840624150575742976465275957248:ℝ)*P^5 + (4670253015459502015364504083789824:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 12 12 0 = 5700129486848821877050423895943168 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 12 12 1 = -39088283314195403828966147734204416 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 12 12 2 = 56801474844158691406068298780428288 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 12 12 3 = 1631641703741823946800388436508672 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 12 12 4 = -33854056360164011159293932738422784 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 12 12 5 = 4138840624150575742976465275957248 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 12 12 6 = 4670253015459502015364504083789824 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

private theorem earlySpecialized12Row13 (P : ℝ) :
    earlyCollapsedZRow 12 13 P = (2270455821090680394117198946772736:ℝ)*P^0 + (-4540911642181360788234397893545472:ℝ)*P^1 + (695037496252249100239958861256960:ℝ)*P^2 + (3150836649676862587754480171031552:ℝ)*P^3 + (-1302131472570540151061800478844672:ℝ)*P^4 + (-546573704535782285630879213342208:ℝ)*P^5 + (273286852267891142815439606671104:ℝ)*P^6 := by
  have h0 : earlyCollapsedCoefficient 12 13 0 = 2270455821090680394117198946772736 := by decide +kernel
  have h1 : earlyCollapsedCoefficient 12 13 1 = -4540911642181360788234397893545472 := by decide +kernel
  have h2 : earlyCollapsedCoefficient 12 13 2 = 695037496252249100239958861256960 := by decide +kernel
  have h3 : earlyCollapsedCoefficient 12 13 3 = 3150836649676862587754480171031552 := by decide +kernel
  have h4 : earlyCollapsedCoefficient 12 13 4 = -1302131472570540151061800478844672 := by decide +kernel
  have h5 : earlyCollapsedCoefficient 12 13 5 = -546573704535782285630879213342208 := by decide +kernel
  have h6 : earlyCollapsedCoefficient 12 13 6 = 273286852267891142815439606671104 := by decide +kernel
  simp only [earlyCollapsedZRow,Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6]
  norm_num <;> ring

theorem earlyGapValue12 (Y P : ℝ) :
    eval (12:ℝ) (earlyGapPolynomial Y P) =
      eval (12:ℝ) (earlyGapCoefficientPolynomial Y P) := by
  rw [earlyGapPolynomial_eval,earlyGapCoefficientPolynomial_eval]
  have hc : (12:ℝ) = ((12:ℤ):ℝ) := by norm_num
  rw [show (∑ i ∈ Finset.range 14, (12:ℝ)^i * gapEarlyYRow i Y P) =
    ∑ i ∈ Finset.range 14, ((12:ℤ):ℝ)^i * gapEarlyYRow i Y P from by rw [←hc]]
  rw [earlyGapCoefficients_collapse]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [earlySpecialized12Row00,earlySpecialized12Row01,earlySpecialized12Row02,earlySpecialized12Row03,earlySpecialized12Row04,earlySpecialized12Row05,earlySpecialized12Row06,earlySpecialized12Row07,earlySpecialized12Row08,earlySpecialized12Row09,earlySpecialized12Row10,earlySpecialized12Row11,earlySpecialized12Row12,earlySpecialized12Row13]
  unfold gapEarlyExpr coreHalfGapNumerator coreHalfGapZ
  dsimp only
  norm_num [Matrix.vecHead, Matrix.vecTail, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> ring

#print axioms earlyGapValue12
end QuantumFormalizations.HammingBound

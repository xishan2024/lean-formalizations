module

import QuantumFormalizations.HammingBound.QutritLateC0Value4
public import QuantumFormalizations.HammingBound.QutritMultiplierC0Grid
public import QuantumFormalizations.HammingBound.QutritSparseLateC0Data
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem rowLateC0Value5I0 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 5 0 j:ℝ)*Y^j) = (416693032487739950286200676367701363407322363:ℝ)*Y^0 + (5966030042765523779315993816061827253137716494:ℝ)*Y^1 + (23970637937795488582612088607906069134777036358:ℝ)*Y^2 + (4023501086600347546550071070914307437118746890:ℝ)*Y^3 + (-79070857119858202521767814123292409382489399315:ℝ)*Y^4 + (65470222513161523436497875496665236143850189004:ℝ)*Y^5 + (-6642237901076564826323293368314228556391399788:ℝ)*Y^6 + (-10646717617368909994190874241252992072098810796:ℝ)*Y^7 + (3200183786689175202271964866791356643655631685:ℝ)*Y^8 + (375199031351455433742396632114808050290080390:ℝ)*Y^9 + (-206000066820099851003368569988678965794922042:ℝ)*Y^10 + (2097455474080135373657891918486530661564994:ℝ)*Y^11 + (3137943359184397755101244108516419876243763:ℝ)*Y^12 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 0 0 = 416693032487739950286200676367701363407322363 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 0 1 = 5966030042765523779315993816061827253137716494 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 0 2 = 23970637937795488582612088607906069134777036358 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 0 3 = 4023501086600347546550071070914307437118746890 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 0 4 = -79070857119858202521767814123292409382489399315 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 0 5 = 65470222513161523436497875496665236143850189004 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 0 6 = -6642237901076564826323293368314228556391399788 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 0 7 = -10646717617368909994190874241252992072098810796 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 0 8 = 3200183786689175202271964866791356643655631685 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 0 9 = 375199031351455433742396632114808050290080390 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 0 10 = -206000066820099851003368569988678965794922042 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 0 11 = 2097455474080135373657891918486530661564994 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 0 12 = 3137943359184397755101244108516419876243763 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value5I1 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 5 1 j:ℝ)*Y^j) = (121002353769291617282847283784938560571835028:ℝ)*Y^0 + (1222420780538230291009347430583988411760716042:ℝ)*Y^1 + (2399527884935524195380345518003658531435225540:ℝ)*Y^2 + (-3944115576287207171407498730483728264396031370:ℝ)*Y^3 + (-1617266627594469808679413320849570208891352760:ℝ)*Y^4 + (4044912080882986468471082215728102590831250564:ℝ)*Y^5 + (-1566144960364700650217287373945824060817982264:ℝ)*Y^6 + (-136713827253845791186869487456749158753650740:ℝ)*Y^7 + (185544504694266712132387128966136997746867620:ℝ)*Y^8 + (-21783175392515801352710007818654997551615790:ℝ)*Y^9 + (-4119975771399427240641645763917093427015692:ℝ)*Y^10 + (700090640215254580250989251618691491753822:ℝ)*Y^11 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 1 0 = 121002353769291617282847283784938560571835028 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 1 1 = 1222420780538230291009347430583988411760716042 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 1 2 = 2399527884935524195380345518003658531435225540 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 1 3 = -3944115576287207171407498730483728264396031370 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 1 4 = -1617266627594469808679413320849570208891352760 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 1 5 = 4044912080882986468471082215728102590831250564 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 1 6 = -1566144960364700650217287373945824060817982264 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 1 7 = -136713827253845791186869487456749158753650740 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 1 8 = 185544504694266712132387128966136997746867620 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 1 9 = -21783175392515801352710007818654997551615790 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 1 10 = -4119975771399427240641645763917093427015692 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 1 11 = 700090640215254580250989251618691491753822 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 1 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value5I2 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 5 2 j:ℝ)*Y^j) = (11339391077559316573767162495513215428899128:ℝ)*Y^0 + (82183871337057497439442439963325586863711720:ℝ)*Y^1 + (49670720231454936727828136704375360549223760:ℝ)*Y^2 + (-225167277403940504797928860484277795533307360:ℝ)*Y^3 + (97047395449846779819357882245498545734284880:ℝ)*Y^4 + (54957519599684153254497692624156328126957744:ℝ)*Y^5 + (-48826190439716606889736493038619406325461120:ℝ)*Y^6 + (8858547710343658362432902245110934236116640:ℝ)*Y^7 + (1388659636094598758265304961849957387672760:ℝ)*Y^8 + (-573265416575744994565131968448758945384280:ℝ)*Y^9 + (43541446799284510453364251516032477286128:ℝ)*Y^10 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 2 0 = 11339391077559316573767162495513215428899128 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 2 1 = 82183871337057497439442439963325586863711720 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 2 2 = 49670720231454936727828136704375360549223760 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 2 3 = -225167277403940504797928860484277795533307360 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 2 4 = 97047395449846779819357882245498545734284880 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 2 5 = 54957519599684153254497692624156328126957744 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 2 6 = -48826190439716606889736493038619406325461120 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 2 7 = 8858547710343658362432902245110934236116640 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 2 8 = 1388659636094598758265304961849957387672760 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 2 9 = -573265416575744994565131968448758945384280 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 2 10 = 43541446799284510453364251516032477286128 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 2 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 2 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value5I3 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 5 3 j:ℝ)*Y^j) = (459961796517795119108460878491621429301792:ℝ)*Y^0 + (3367580711310027761195786171748106084378272:ℝ)*Y^1 + (-1223582271598518732827884142898224457650688:ℝ)*Y^2 + (-4551396409404342597253317319297080500387328:ℝ)*Y^3 + (3771629398447772790061661137191966995779392:ℝ)*Y^4 + (-513348867393736604775190095198617453817792:ℝ)*Y^5 + (-395946335321627532638645709335874903535872:ℝ)*Y^6 + (153929844394194811269354929353238774738688:ℝ)*Y^7 + (-16888261251444615167043520203605335359072:ℝ)*Y^8 + (318752295490718425345670148469366552608:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 3 0 = 459961796517795119108460878491621429301792 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 3 1 = 3367580711310027761195786171748106084378272 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 3 2 = -1223582271598518732827884142898224457650688 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 3 3 = -4551396409404342597253317319297080500387328 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 3 4 = 3771629398447772790061661137191966995779392 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 3 5 = -513348867393736604775190095198617453817792 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 3 6 = -395946335321627532638645709335874903535872 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 3 7 = 153929844394194811269354929353238774738688 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 3 8 = -16888261251444615167043520203605335359072 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 3 9 = 318752295490718425345670148469366552608 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 3 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 3 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 3 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value5I4 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 5 4 j:ℝ)*Y^j) = (20003572367951618340986321868497941460736:ℝ)*Y^0 + (97972604724286210303351081484020828346112:ℝ)*Y^1 + (-83126649915921012177757100019070680283392:ℝ)*Y^2 + (-34674671494239218974282292279566659369216:ℝ)*Y^3 + (50588392438358085699968552594067006731520:ℝ)*Y^4 + (-15219665191523010704779739027641541481216:ℝ)*Y^5 + (569037067968568577177723485869625828608:ℝ)*Y^6 + (352186403503122386743891911045394298112:ℝ)*Y^7 + (-31479497399676460260920017221915531264:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 4 0 = 20003572367951618340986321868497941460736 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 4 1 = 97972604724286210303351081484020828346112 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 4 2 = -83126649915921012177757100019070680283392 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 4 3 = -34674671494239218974282292279566659369216 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 4 4 = 50588392438358085699968552594067006731520 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 4 5 = -15219665191523010704779739027641541481216 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 4 6 = 569037067968568577177723485869625828608 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 4 7 = 352186403503122386743891911045394298112 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 4 8 = -31479497399676460260920017221915531264 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 4 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 4 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 4 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 4 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value5I5 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 5 5 j:ℝ)*Y^j) = (959146654298219176836640859638578860032:ℝ)*Y^0 + (1811125717031180618418412533710762251776:ℝ)*Y^1 + (-2063363698262553747528837648593466851328:ℝ)*Y^2 + (153084919093134571687073544571448378880:ℝ)*Y^3 + (339072762343282601972813042326569861120:ℝ)*Y^4 + (-107269893533135747971638801105321180672:ℝ)*Y^5 + (8229331823788780219981112177847988224:ℝ)*Y^6 + (203693732780988113420957273580691968:ℝ)*Y^7 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 5 0 = 959146654298219176836640859638578860032 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 5 1 = 1811125717031180618418412533710762251776 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 5 2 = -2063363698262553747528837648593466851328 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 5 3 = 153084919093134571687073544571448378880 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 5 4 = 339072762343282601972813042326569861120 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 5 5 = -107269893533135747971638801105321180672 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 5 6 = 8229331823788780219981112177847988224 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 5 7 = 203693732780988113420957273580691968 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 5 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 5 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 5 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 5 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 5 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value5I6 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 5 6 j:ℝ)*Y^j) = (29529519197524172943141190127384246272:ℝ)*Y^0 + (15791835830012699173354797499427309568:ℝ)*Y^1 + (-29163406915252705725715661790530641920:ℝ)*Y^2 + (6343116011030135446955475716548546560:ℝ)*Y^3 + (1257910576652603951759425078901422080:ℝ)*Y^4 + (-431899784422346453278716486767941632:ℝ)*Y^5 + (15300182116437365094465855037059072:ℝ)*Y^6 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 6 0 = 29529519197524172943141190127384246272 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 6 1 = 15791835830012699173354797499427309568 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 6 2 = -29163406915252705725715661790530641920 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 6 3 = 6343116011030135446955475716548546560 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 6 4 = 1257910576652603951759425078901422080 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 6 5 = -431899784422346453278716486767941632 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 6 6 = 15300182116437365094465855037059072 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 6 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 6 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 6 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 6 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 6 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 6 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value5I7 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 5 7 j:ℝ)*Y^j) = (525424533549118218852290255456083968:ℝ)*Y^0 + (-42178655577708789666862778332323840:ℝ)*Y^1 + (-228320448501534157664749590935224320:ℝ)*Y^2 + (67949219557512843116789822510776320:ℝ)*Y^3 + (-118046199629143673721077767004160:ℝ)*Y^4 + (-1050505535697861547319110932307968:ℝ)*Y^5 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 7 0 = 525424533549118218852290255456083968 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 7 1 = -42178655577708789666862778332323840 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 7 2 = -228320448501534157664749590935224320 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 7 3 = 67949219557512843116789822510776320 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 7 4 = -118046199629143673721077767004160 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 7 5 = -1050505535697861547319110932307968 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 7 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 7 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 7 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 7 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 7 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 7 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 7 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value5I8 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 5 8 j:ℝ)*Y^j) = (5388517905903984678452808095563776:ℝ)*Y^0 + (-2164179582806798534221026929147904:ℝ)*Y^1 + (-751808421411948738382229179858944:ℝ)*Y^2 + (318630164030142705737087564906496:ℝ)*Y^3 + (-18427552312322739071106751463424:ℝ)*Y^4 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 8 0 = 5388517905903984678452808095563776 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 8 1 = -2164179582806798534221026929147904 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 8 2 = -751808421411948738382229179858944 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 8 3 = 318630164030142705737087564906496 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 8 4 = -18427552312322739071106751463424 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 8 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 8 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 8 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 8 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 8 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 8 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 8 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 8 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value5I9 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 5 9 j:ℝ)*Y^j) = (30436143356925648738153718087680:ℝ)*Y^0 + (-17504774636694863119628280791040:ℝ)*Y^1 + (637979369584736726500418519040:ℝ)*Y^2 + (444454375096459709578944184320:ℝ)*Y^3 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 9 0 = 30436143356925648738153718087680 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 9 1 = -17504774636694863119628280791040 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 9 2 = 637979369584736726500418519040 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 9 3 = 444454375096459709578944184320 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 9 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 9 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 9 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 9 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 9 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 9 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 9 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 9 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 9 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value5I10 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 5 10 j:ℝ)*Y^j) = (80548353925971057102657945600:ℝ)*Y^0 + (-51450411561334712934019891200:ℝ)*Y^1 + (6602328831622233509697945600:ℝ)*Y^2 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 10 0 = 80548353925971057102657945600 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 10 1 = -51450411561334712934019891200 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 10 2 = 6602328831622233509697945600 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 10 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 10 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 10 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 10 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 10 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 10 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 10 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 10 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 10 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 10 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value5I11 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 5 11 j:ℝ)*Y^j) = (54140984057115734704128000:ℝ)*Y^0 + (-24954469740611295510528000:ℝ)*Y^1 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 11 0 = 54140984057115734704128000 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 11 1 = -24954469740611295510528000 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 11 2 = 0 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 11 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 11 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 11 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 11 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 11 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 11 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 11 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 11 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 11 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 5 11 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

theorem multiplierLateC0Value5 (X Y : ℝ) :
    let x := X/100
    let u := 29/200+(171/200)*Y
    let lam := (72/17:ℝ)+(5:ℝ)*(373/84+x-72/17)
    (11633655260086272000000000000000000000000:ℝ)*coreMultiplierNumerator x u 0 lam =
    1 * (∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 13,
      (multiplierC0GridCoefficient 5 multLateC0Coeff 5 i j:ℝ)*X^i*Y^j) := by
  dsimp only
  have reorder (a : ℝ) (i j : ℕ) : a*X^i*Y^j = a*Y^j*X^i := by ring
  simp_rw [reorder, ←Finset.sum_mul]
  let row (i : ℕ) := ∑ j ∈ Finset.range 13,
    (multiplierC0GridCoefficient 5 multLateC0Coeff 5 i j:ℝ)*Y^j
  change _ = 1 * (∑ i ∈ Finset.range 12,row i*X^i)
  simp (config := {zetaDelta := false}) only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [row]
  norm_num only [Nat.reduceAdd]
  rw [rowLateC0Value5I0,rowLateC0Value5I1,rowLateC0Value5I2,rowLateC0Value5I3,rowLateC0Value5I4,rowLateC0Value5I5,rowLateC0Value5I6,rowLateC0Value5I7,rowLateC0Value5I8,rowLateC0Value5I9,rowLateC0Value5I10,rowLateC0Value5I11]
  unfold coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  norm_num <;> ring

#print axioms multiplierLateC0Value5
end QuantumFormalizations.HammingBound

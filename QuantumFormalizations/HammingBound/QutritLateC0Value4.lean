module

import QuantumFormalizations.HammingBound.QutritLateC0Value3
public import QuantumFormalizations.HammingBound.QutritMultiplierC0Grid
public import QuantumFormalizations.HammingBound.QutritSparseLateC0Data
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem rowLateC0Value4I0 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 4 0 j:ℝ)*Y^j) = (341612180328566368681417605438374004401015763:ℝ)*Y^0 + (4900926244651362237841197295680000323842862844:ℝ)*Y^1 + (19816330624201897191697274675820480176767748358:ℝ)*Y^2 + (4082280328328530476305710198365224629317592140:ℝ)*Y^3 + (-64567338128720659522287583223671773211782177315:ℝ)*Y^4 + (50385503201709337588527124322962765552945075704:ℝ)*Y^5 + (-2088612630856854861840770043895592606560658988:ℝ)*Y^6 + (-9819776944162218497524032787449690053177020296:ℝ)*Y^7 + (2500486132873669021683993409815290374078442685:ℝ)*Y^8 + (452751700299159738994016454291272196290512140:ℝ)*Y^9 + (-189237170000443490125874182645592596914219642:ℝ)*Y^10 + (-843665404913082475574968819275209085417156:ℝ)*Y^11 + (3137943359184397755101244108516419876243763:ℝ)*Y^12 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 0 0 = 341612180328566368681417605438374004401015763 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 0 1 = 4900926244651362237841197295680000323842862844 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 0 2 = 19816330624201897191697274675820480176767748358 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 0 3 = 4082280328328530476305710198365224629317592140 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 0 4 = -64567338128720659522287583223671773211782177315 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 0 5 = 50385503201709337588527124322962765552945075704 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 0 6 = -2088612630856854861840770043895592606560658988 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 0 7 = -9819776944162218497524032787449690053177020296 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 0 8 = 2500486132873669021683993409815290374078442685 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 0 9 = 452751700299159738994016454291272196290512140 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 0 10 = -189237170000443490125874182645592596914219642 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 0 11 = -843665404913082475574968819275209085417156 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 0 12 = 3137943359184397755101244108516419876243763 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value4I1 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 4 1 j:ℝ)*Y^j) = (97085188110494245140119956771232859494679792:ℝ)*Y^0 + (974496100289407665213991717007011354793538888:ℝ)*Y^1 + (1877406119755061673672472835194587417939262560:ℝ)*Y^2 + (-3168631619271019914120884780522642095272778680:ℝ)*Y^3 + (-1022661928044678295599920804048487967300220640:ℝ)*Y^4 + (2858558229081592964121027510645903338656062096:ℝ)*Y^5 + (-1045198541589697194649423548396664538217079296:ℝ)*Y^6 + (-148849768814745484078387234275644664387885360:ℝ)*Y^7 + (141923250643129156256625139316065958639533680:ℝ)*Y^8 + (-13872417689335405977367547102473890049081560:ℝ)*Y^9 + (-3654088061461578765859847317178009666328288:ℝ)*Y^10 + (556748639696404235926602728290235370296808:ℝ)*Y^11 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 1 0 = 97085188110494245140119956771232859494679792 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 1 1 = 974496100289407665213991717007011354793538888 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 1 2 = 1877406119755061673672472835194587417939262560 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 1 3 = -3168631619271019914120884780522642095272778680 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 1 4 = -1022661928044678295599920804048487967300220640 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 1 5 = 2858558229081592964121027510645903338656062096 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 1 6 = -1045198541589697194649423548396664538217079296 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 1 7 = -148849768814745484078387234275644664387885360 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 1 8 = 141923250643129156256625139316065958639533680 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 1 9 = -13872417689335405977367547102473890049081560 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 1 10 = -3654088061461578765859847317178009666328288 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 1 11 = 556748639696404235926602728290235370296808 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 1 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value4I2 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 4 2 j:ℝ)*Y^j) = (8731722907341062529505846365482531274239180:ℝ)*Y^0 + (61813226454219192950715341151391471355928600:ℝ)*Y^1 + (32082881050936221996596176560620460958519500:ℝ)*Y^2 + (-159127538270585699312888949367610989742287200:ℝ)*Y^3 + (70114504939400053266336052206905128669234200:ℝ)*Y^4 + (35038585560706490890571253037133486940257040:ℝ)*Y^5 + (-30964771254854540758064802374100949293342600:ℝ)*Y^6 + (4956681190308412866708802576617834882372000:ℝ)*Y^7 + (1106604627967649226781891925491393267148700:ℝ)*Y^8 + (-378453031641193961654125440566015142628200:ℝ)*Y^9 + (26430353077271928739713358635646830558780:ℝ)*Y^10 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 2 0 = 8731722907341062529505846365482531274239180 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 2 1 = 61813226454219192950715341151391471355928600 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 2 2 = 32082881050936221996596176560620460958519500 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 2 3 = -159127538270585699312888949367610989742287200 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 2 4 = 70114504939400053266336052206905128669234200 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 2 5 = 35038585560706490890571253037133486940257040 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 2 6 = -30964771254854540758064802374100949293342600 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 2 7 = 4956681190308412866708802576617834882372000 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 2 8 = 1106604627967649226781891925491393267148700 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 2 9 = -378453031641193961654125440566015142628200 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 2 10 = 26430353077271928739713358635646830558780 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 2 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 2 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value4I3 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 4 3 j:ℝ)*Y^j) = (329462681020675725091066953409085585866832:ℝ)*Y^0 + (2398618765307714645889836169328088843259312:ℝ)*Y^1 + (-1005538693842408175533303440807958209120448:ℝ)*Y^2 + (-2841627524152234238276774081325163984231488:ℝ)*Y^3 + (2332255278668728746284891688282625655176032:ℝ)*Y^4 + (-281305543267420321091570054513734040564832:ℝ)*Y^5 + (-245116450723232176638742424101667820990912:ℝ)*Y^6 + (85874805621513574407538643092164607136448:ℝ)*Y^7 + (-7742367090075456774744558937307514564912:ℝ)*Y^8 + (800341150949500425105573866878033968:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 3 0 = 329462681020675725091066953409085585866832 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 3 1 = 2398618765307714645889836169328088843259312 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 3 2 = -1005538693842408175533303440807958209120448 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 3 3 = -2841627524152234238276774081325163984231488 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 3 4 = 2332255278668728746284891688282625655176032 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 3 5 = -281305543267420321091570054513734040564832 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 3 6 = -245116450723232176638742424101667820990912 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 3 7 = 85874805621513574407538643092164607136448 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 3 8 = -7742367090075456774744558937307514564912 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 3 9 = 800341150949500425105573866878033968 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 3 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 3 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 3 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value4I4 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 4 4 j:ℝ)*Y^j) = (14241377710536096702438441054777775585152:ℝ)*Y^0 + (64295465864368125140060641210070642409984:ℝ)*Y^1 + (-54968130452543839125709944067073695494144:ℝ)*Y^2 + (-19074361709665987809352342166500366413312:ℝ)*Y^3 + (28421023364999638200272095435984889168640:ℝ)*Y^4 + (-7791287282260483764311820492849899776512:ℝ)*Y^5 + (10604239030445232742997516488253869056:ℝ)*Y^6 + (231027797385604908789732627860938397184:ℝ)*Y^7 + (-17853009296282677618441118758537746048:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 4 0 = 14241377710536096702438441054777775585152 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 4 1 = 64295465864368125140060641210070642409984 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 4 2 = -54968130452543839125709944067073695494144 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 4 3 = -19074361709665987809352342166500366413312 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 4 4 = 28421023364999638200272095435984889168640 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 4 5 = -7791287282260483764311820492849899776512 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 4 6 = 10604239030445232742997516488253869056 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 4 7 = 231027797385604908789732627860938397184 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 4 8 = -17853009296282677618441118758537746048 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 4 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 4 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 4 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 4 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value4I5 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 4 5 j:ℝ)*Y^j) = (638054766817648215399953375925103641088:ℝ)*Y^0 + (1059662058832236729199761206184799517184:ℝ)*Y^1 + (-1201618292103061934985162622031983805952:ℝ)*Y^2 + (83812155203201049749231502522194833920:ℝ)*Y^3 + (181361580527740292219742960913240942080:ℝ)*Y^4 + (-52186896803589528272020394032222990848:ℝ)*Y^5 + (3145218548755414382141272811340258816:ℝ)*Y^6 + (112206935867950889674297707527603712:ℝ)*Y^7 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 5 0 = 638054766817648215399953375925103641088 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 5 1 = 1059662058832236729199761206184799517184 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 5 2 = -1201618292103061934985162622031983805952 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 5 3 = 83812155203201049749231502522194833920 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 5 4 = 181361580527740292219742960913240942080 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 5 5 = -52186896803589528272020394032222990848 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 5 6 = 3145218548755414382141272811340258816 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 5 7 = 112206935867950889674297707527603712 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 5 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 5 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 5 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 5 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 5 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value4I6 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 4 6 j:ℝ)*Y^j) = (17583446414701338268161912558830156800:ℝ)*Y^0 + (7908191462018336857081734288224102400:ℝ)*Y^1 + (-15193032028758128696469810934587264000:ℝ)*Y^2 + (2981490005153113227706223626384896000:ℝ)*Y^3 + (698968157216092640654883642875520000:ℝ)*Y^4 + (-195588796078159793659391780658124800:ℝ)*Y^5 + (2312308389474259907232598930713600:ℝ)*Y^6 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 6 0 = 17583446414701338268161912558830156800 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 6 1 = 7908191462018336857081734288224102400 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 6 2 = -15193032028758128696469810934587264000 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 6 3 = 2981490005153113227706223626384896000 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 6 4 = 698968157216092640654883642875520000 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 6 5 = -195588796078159793659391780658124800 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 6 6 = 2312308389474259907232598930713600 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 6 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 6 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 6 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 6 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 6 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 6 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value4I7 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 4 7 j:ℝ)*Y^j) = (277944529512708734488358876446298112:ℝ)*Y^0 + (-27956873624992867595019037555445760:ℝ)*Y^1 + (-108628526507337928977276190131118080:ℝ)*Y^2 + (29435787482543891532603304607047680:ℝ)*Y^3 + (814864107984827436784535569551360:ℝ)*Y^4 + (-512370941431166230342368936333312:ℝ)*Y^5 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 7 0 = 277944529512708734488358876446298112 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 7 1 = -27956873624992867595019037555445760 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 7 2 = -108628526507337928977276190131118080 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 7 3 = 29435787482543891532603304607047680 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 7 4 = 814864107984827436784535569551360 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 7 5 = -512370941431166230342368936333312 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 7 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 7 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 7 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 7 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 7 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 7 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 7 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value4I8 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 4 8 j:ℝ)*Y^j) = (2529098042582930077872072934096896:ℝ)*Y^0 + (-1003548503888681643253704257961984:ℝ)*Y^1 + (-342449941752136492814753479655424:ℝ)*Y^2 + (134719173739078804454214844809216:ℝ)*Y^3 + (-5220838348133311071858841288704:ℝ)*Y^4 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 8 0 = 2529098042582930077872072934096896 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 8 1 = -1003548503888681643253704257961984 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 8 2 = -342449941752136492814753479655424 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 8 3 = 134719173739078804454214844809216 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 8 4 = -5220838348133311071858841288704 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 8 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 8 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 8 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 8 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 8 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 8 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 8 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 8 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value4I9 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 4 9 j:ℝ)*Y^j) = (12638558751763472494933192998912:ℝ)*Y^0 + (-7203458803377251054484099956736:ℝ)*Y^1 + (179901385328356796601373556736:ℝ)*Y^2 + (209857866722663121793437401088:ℝ)*Y^3 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 9 0 = 12638558751763472494933192998912 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 9 1 = -7203458803377251054484099956736 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 9 2 = 179901385328356796601373556736 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 9 3 = 209857866722663121793437401088 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 9 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 9 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 9 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 9 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 9 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 9 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 9 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 9 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 9 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value4I10 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 4 10 j:ℝ)*Y^j) = (29224240999486714941731241984:ℝ)*Y^0 + (-19037142291676924948846215168:ℝ)*Y^1 + (2566018214487578294756573184:ℝ)*Y^2 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 10 0 = 29224240999486714941731241984 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 10 1 = -19037142291676924948846215168 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 10 2 = 2566018214487578294756573184 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 10 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 10 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 10 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 10 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 10 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 10 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 10 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 10 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 10 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 10 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value4I11 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 4 11 j:ℝ)*Y^j) = (15592603408449331594788864:ℝ)*Y^0 + (-7186887285296053107032064:ℝ)*Y^1 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 11 0 = 15592603408449331594788864 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 11 1 = -7186887285296053107032064 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 11 2 = 0 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 11 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 11 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 11 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 11 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 11 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 11 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 11 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 11 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 11 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 4 11 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

theorem multiplierLateC0Value4 (X Y : ℝ) :
    let x := X/100
    let u := 29/200+(171/200)*Y
    let lam := (72/17:ℝ)+(4:ℝ)*(373/84+x-72/17)
    (11633655260086272000000000000000000000000:ℝ)*coreMultiplierNumerator x u 0 lam =
    1 * (∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 13,
      (multiplierC0GridCoefficient 5 multLateC0Coeff 4 i j:ℝ)*X^i*Y^j) := by
  dsimp only
  have reorder (a : ℝ) (i j : ℕ) : a*X^i*Y^j = a*Y^j*X^i := by ring
  simp_rw [reorder, ←Finset.sum_mul]
  let row (i : ℕ) := ∑ j ∈ Finset.range 13,
    (multiplierC0GridCoefficient 5 multLateC0Coeff 4 i j:ℝ)*Y^j
  change _ = 1 * (∑ i ∈ Finset.range 12,row i*X^i)
  simp (config := {zetaDelta := false}) only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [row]
  norm_num only [Nat.reduceAdd]
  rw [rowLateC0Value4I0,rowLateC0Value4I1,rowLateC0Value4I2,rowLateC0Value4I3,rowLateC0Value4I4,rowLateC0Value4I5,rowLateC0Value4I6,rowLateC0Value4I7,rowLateC0Value4I8,rowLateC0Value4I9,rowLateC0Value4I10,rowLateC0Value4I11]
  unfold coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  norm_num <;> ring

#print axioms multiplierLateC0Value4
end QuantumFormalizations.HammingBound

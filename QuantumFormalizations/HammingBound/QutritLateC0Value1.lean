module

import QuantumFormalizations.HammingBound.QutritLateC0Value0
public import QuantumFormalizations.HammingBound.QutritMultiplierC0Grid
public import QuantumFormalizations.HammingBound.QutritSparseLateC0Data
public import QuantumFormalizations.HammingBound.QutritCoreMultiplierAlgebra

@[expose] public section
namespace QuantumFormalizations.HammingBound
open scoped BigOperators Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 16000
set_option Elab.async false

private theorem rowLateC0Value1I0 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 1 0 j:ℝ)*Y^j) = (172033072467935448333126996659437936757190963:ℝ)*Y^0 + (2489024988887791305919900883766460496578851894:ℝ)*Y^1 + (10324456417198189638409805832355161223500659358:ℝ)*Y^2 + (3683735674458758369502011396951846242476727890:ℝ)*Y^3 + (-31931691624401241477953496291127633397796561315:ℝ)*Y^4 + (18747248680311595813405637501738656237914795804:ℝ)*Y^5 + (5266336873349989013593919057279304686642513412:ℝ)*Y^6 + (-6555341460667603724260398679268489044817048796:ℝ)*Y^7 + (709179518559991665495612355164018390152150685:ℝ)*Y^8 + (575541109653751056213829915620465894084357390:ℝ)*Y^9 + (-129067176737380693127776662215184657043517442:ℝ)*Y^10 + (-9667028041892736023273551032560428326363606:ℝ)*Y^11 + (3137943359184397755101244108516419876243763:ℝ)*Y^12 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 0 0 = 172033072467935448333126996659437936757190963 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 0 1 = 2489024988887791305919900883766460496578851894 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 0 2 = 10324456417198189638409805832355161223500659358 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 0 3 = 3683735674458758369502011396951846242476727890 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 0 4 = -31931691624401241477953496291127633397796561315 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 0 5 = 18747248680311595813405637501738656237914795804 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 0 6 = 5266336873349989013593919057279304686642513412 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 0 7 = -6555341460667603724260398679268489044817048796 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 0 8 = 709179518559991665495612355164018390152150685 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 0 9 = 575541109653751056213829915620465894084357390 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 0 10 = -129067176737380693127776662215184657043517442 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 0 11 = -9667028041892736023273551032560428326363606 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 0 12 = 3137943359184397755101244108516419876243763 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value1I1 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 1 1 j:ℝ)*Y^j) = (44468637743349329820320315542536503955206484:ℝ)*Y^0 + (433254119253137582457993469972412937648783426:ℝ)*Y^1 + (757614234744279213740780049323452493396731620:ℝ)*Y^2 + (-1485362988889772155388090340742192781748908610:ℝ)*Y^3 + (83586517901263463187864863675189137036779720:ℝ)*Y^4 + (654260214174914657099302913972425690836611892:ℝ)*Y^5 + (-216475616790126985915777421032293527640166392:ℝ)*Y^6 + (-60474019270476944999155438624220177662877220:ℝ)*Y^7 + (33506738054472777162178584164393036183989860:ℝ)*Y^8 + (-487802033314398243955871651261791539102870:ℝ)*Y^9 + (-1293250842621014630654567758746387472973676:ℝ)*Y^10 + (126722638139853202953443158304867005925766:ℝ)*Y^11 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 1 0 = 44468637743349329820320315542536503955206484 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 1 1 = 433254119253137582457993469972412937648783426 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 1 2 = 757614234744279213740780049323452493396731620 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 1 3 = -1485362988889772155388090340742192781748908610 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 1 4 = 83586517901263463187864863675189137036779720 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 1 5 = 654260214174914657099302913972425690836611892 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 1 6 = -216475616790126985915777421032293527640166392 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 1 7 = -60474019270476944999155438624220177662877220 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 1 8 = 33506738054472777162178584164393036183989860 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 1 9 = -487802033314398243955871651261791539102870 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 1 10 = -1293250842621014630654567758746387472973676 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 1 11 = 126722638139853202953443158304867005925766 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 1 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value1I2 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 1 2 j:ℝ)*Y^j) = (3252759410136039473142768836795838164422688:ℝ)*Y^0 + (20220817796096200804707396898365609349826520:ℝ)*Y^1 + (475655749159890958055483483931468697710360:ℝ)*Y^2 + (-31392095899619271304020160777765244044160160:ℝ)*Y^3 + (12834162588856750665309752490370697859038880:ℝ)*Y^4 + (5911076388405328790170522165722015188691024:ℝ)*Y^5 + (-3526011156213681393978962129814603730063920:ℝ)*Y^6 + (-113384296372076825682297335566164789756960:ℝ)*Y^7 + (245321447898878079030894798819844375858560:ℝ)*Y^8 + (-19730090786953275267817722860949625106280:ℝ)*Y^9 + (-1431723325445292184380707998511446460712:ℝ)*Y^10 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 2 0 = 3252759410136039473142768836795838164422688 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 2 1 = 20220817796096200804707396898365609349826520 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 2 2 = 475655749159890958055483483931468697710360 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 2 3 = -31392095899619271304020160777765244044160160 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 2 4 = 12834162588856750665309752490370697859038880 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 2 5 = 5911076388405328790170522165722015188691024 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 2 6 = -3526011156213681393978962129814603730063920 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 2 7 = -113384296372076825682297335566164789756960 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 2 8 = 245321447898878079030894798819844375858560 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 2 9 = -19730090786953275267817722860949625106280 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 2 10 = -1431723325445292184380707998511446460712 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 2 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 2 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value1I3 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 1 3 j:ℝ)*Y^j) = (76740723608201583919392325309697466477824:ℝ)*Y^0 + (590582989523670797032086422045111875262784:ℝ)*Y^1 + (-357719344768454280735998601372284854263936:ℝ)*Y^2 + (-290278430686779466876411861345796943647616:ℝ)*Y^3 + (206543368095568986571419786295081810506624:ℝ)*Y^4 + (12249183526565693610055095877962956818176:ℝ)*Y^5 + (-25576983757762069427501483993613359001984:ℝ)*Y^6 + (2233052915565726337440899954939024727936:ℝ)*Y^7 + (788847889522946936701450616304589074816:ℝ)*Y^8 + (-93860298456280542608033387402565954624:ℝ)*Y^9 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 3 0 = 76740723608201583919392325309697466477824 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 3 1 = 590582989523670797032086422045111875262784 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 3 2 = -357719344768454280735998601372284854263936 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 3 3 = -290278430686779466876411861345796943647616 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 3 4 = 206543368095568986571419786295081810506624 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 3 5 = 12249183526565693610055095877962956818176 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 3 6 = -25576983757762069427501483993613359001984 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 3 7 = 2233052915565726337440899954939024727936 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 3 8 = 788847889522946936701450616304589074816 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 3 9 = -93860298456280542608033387402565954624 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 3 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 3 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 3 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value1I4 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 1 4 j:ℝ)*Y^j) = (3850131597933615208793640664547528849664:ℝ)*Y^0 + (8957770412653742462380189232609564729088:ℝ)*Y^1 + (-6466264790601824430562665420811618814208:ℝ)*Y^2 + (-1928830018395937691333680358383946006784:ℝ)*Y^3 + (1532917569992184909809928867611427252480:ℝ)*Y^4 + (24492627796266273224504353469746242816:ℝ)*Y^5 + (-94144602042810694639530214195727063808:ℝ)*Y^6 + (7719189876042953265811469678765407488:ℝ)*Y^7 + (-446420196184618368598594525740596736:ℝ)*Y^8 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 4 0 = 3850131597933615208793640664547528849664 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 4 1 = 8957770412653742462380189232609564729088 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 4 2 = -6466264790601824430562665420811618814208 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 4 3 = -1928830018395937691333680358383946006784 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 4 4 = 1532917569992184909809928867611427252480 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 4 5 = 24492627796266273224504353469746242816 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 4 6 = -94144602042810694639530214195727063808 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 4 7 = 7719189876042953265811469678765407488 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 4 8 = -446420196184618368598594525740596736 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 4 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 4 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 4 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 4 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value1I5 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 1 5 j:ℝ)*Y^j) = (109594882139269985180101950661526582272:ℝ)*Y^0 + (71728097625938649793234028726171460096:ℝ)*Y^1 + (-67908032022876143982754855230047628288:ℝ)*Y^2 + (-11136401266143701621979744870868139520:ℝ)*Y^3 + (8384001462425256750046237796689259520:ℝ)*Y^4 + (291965330055246568671934150987212288:ℝ)*Y^5 + (-289630198935867746156241046046340096:ℝ)*Y^6 + (-6300242373670910468910188412406272:ℝ)*Y^7 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 5 0 = 109594882139269985180101950661526582272 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 5 1 = 71728097625938649793234028726171460096 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 5 2 = -67908032022876143982754855230047628288 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 5 3 = -11136401266143701621979744870868139520 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 5 4 = 8384001462425256750046237796689259520 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 5 5 = 291965330055246568671934150987212288 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 5 6 = -289630198935867746156241046046340096 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 5 7 = -6300242373670910468910188412406272 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 5 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 5 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 5 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 5 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 5 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value1I6 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 1 6 j:ℝ)*Y^j) = (1394201811196822744067392033943289856:ℝ)*Y^0 + (258491506737642072463523313311422464:ℝ)*Y^1 + (-493097856936194631918291174678620160:ℝ)*Y^2 + (-52532579943593038723082386865541120:ℝ)*Y^3 + (37775438116129387295678595204771840:ℝ)*Y^4 + (1974936854315759656622538684708864:ℝ)*Y^5 + (-281782428457280597362919600031744:ℝ)*Y^6 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 6 0 = 1394201811196822744067392033943289856 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 6 1 = 258491506737642072463523313311422464 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 6 2 = -493097856936194631918291174678620160 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 6 3 = -52532579943593038723082386865541120 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 6 4 = 37775438116129387295678595204771840 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 6 5 = 1974936854315759656622538684708864 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 6 6 = -281782428457280597362919600031744 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 6 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 6 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 6 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 6 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 6 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 6 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value1I7 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 1 7 j:ℝ)*Y^j) = (8583817387212355989996367782248448:ℝ)*Y^0 + (-493696256708168367523626308567040:ℝ)*Y^1 + (-2261448768481679732779449810616320:ℝ)*Y^2 + (-35126502769977004085900139233280:ℝ)*Y^3 + (139853864677317363876243233341440:ℝ)*Y^4 + (8158798759202417442445242826752:ℝ)*Y^5 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 7 0 = 8583817387212355989996367782248448 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 7 1 = -493696256708168367523626308567040 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 7 2 = -2261448768481679732779449810616320 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 7 3 = -35126502769977004085900139233280 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 7 4 = 139853864677317363876243233341440 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 7 5 = 8158798759202417442445242826752 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 7 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 7 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 7 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 7 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 7 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 7 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 7 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value1I8 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 1 8 j:ℝ)*Y^j) = (25245335795868849724419389128704:ℝ)*Y^0 + (-6575101759960899660234552508416:ℝ)*Y^1 + (-5001663760497179961369520766976:ℝ)*Y^2 + (707090882154514190454806544384:ℝ)*Y^3 + (241106743904581864400277602304:ℝ)*Y^4 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 8 0 = 25245335795868849724419389128704 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 8 1 = -6575101759960899660234552508416 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 8 2 = -5001663760497179961369520766976 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 8 3 = 707090882154514190454806544384 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 8 4 = 241106743904581864400277602304 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 8 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 8 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 8 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 8 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 8 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 8 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 8 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 8 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value1I9 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 1 9 j:ℝ)*Y^j) = (28491752791630210298095337472:ℝ)*Y^0 + (-13151947942913488982498082816:ℝ)*Y^1 + (-3113248940507733495889526784:ℝ)*Y^2 + (1439118031323618259268272128:ℝ)*Y^3 := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 9 0 = 28491752791630210298095337472 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 9 1 = -13151947942913488982498082816 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 9 2 = -3113248940507733495889526784 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 9 3 = 1439118031323618259268272128 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 9 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 9 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 9 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 9 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 9 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 9 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 9 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 9 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 9 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value1I10 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 1 10 j:ℝ)*Y^j) = (0:ℝ) := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 10 0 = 0 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 10 1 = 0 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 10 2 = 0 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 10 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 10 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 10 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 10 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 10 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 10 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 10 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 10 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 10 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 10 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

private theorem rowLateC0Value1I11 (Y : ℝ) :
    (∑ j ∈ Finset.range 13, (multiplierC0GridCoefficient 5 multLateC0Coeff 1 11 j:ℝ)*Y^j) = (0:ℝ) := by
  have h0 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 11 0 = 0 := by decide +kernel
  have h1 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 11 1 = 0 := by decide +kernel
  have h2 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 11 2 = 0 := by decide +kernel
  have h3 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 11 3 = 0 := by decide +kernel
  have h4 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 11 4 = 0 := by decide +kernel
  have h5 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 11 5 = 0 := by decide +kernel
  have h6 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 11 6 = 0 := by decide +kernel
  have h7 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 11 7 = 0 := by decide +kernel
  have h8 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 11 8 = 0 := by decide +kernel
  have h9 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 11 9 = 0 := by decide +kernel
  have h10 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 11 10 = 0 := by decide +kernel
  have h11 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 11 11 = 0 := by decide +kernel
  have h12 : multiplierC0GridCoefficient 5 multLateC0Coeff 1 11 12 = 0 := by decide +kernel
  simp only [Finset.sum_range_succ,Finset.sum_range_zero]
  rw [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
  norm_num <;> ring

theorem multiplierLateC0Value1 (X Y : ℝ) :
    let x := X/100
    let u := 29/200+(171/200)*Y
    let lam := (72/17:ℝ)+(1:ℝ)*(373/84+x-72/17)
    (11633655260086272000000000000000000000000:ℝ)*coreMultiplierNumerator x u 0 lam =
    1 * (∑ i ∈ Finset.range 12, ∑ j ∈ Finset.range 13,
      (multiplierC0GridCoefficient 5 multLateC0Coeff 1 i j:ℝ)*X^i*Y^j) := by
  dsimp only
  have reorder (a : ℝ) (i j : ℕ) : a*X^i*Y^j = a*Y^j*X^i := by ring
  simp_rw [reorder, ←Finset.sum_mul]
  let row (i : ℕ) := ∑ j ∈ Finset.range 13,
    (multiplierC0GridCoefficient 5 multLateC0Coeff 1 i j:ℝ)*Y^j
  change _ = 1 * (∑ i ∈ Finset.range 12,row i*X^i)
  simp (config := {zetaDelta := false}) only [Finset.sum_range_succ,Finset.sum_range_zero]
  simp only [row]
  norm_num only [Nat.reduceAdd]
  rw [rowLateC0Value1I0,rowLateC0Value1I1,rowLateC0Value1I2,rowLateC0Value1I3,rowLateC0Value1I4,rowLateC0Value1I5,rowLateC0Value1I6,rowLateC0Value1I7,rowLateC0Value1I8,rowLateC0Value1I9,rowLateC0Value1I10,rowLateC0Value1I11]
  unfold coreMultiplierNumerator coreMultBase coreMultEdge
  dsimp only
  norm_num <;> ring

#print axioms multiplierLateC0Value1
end QuantumFormalizations.HammingBound

import OMAReductions.R_oeis_a332018_R1
namespace Dec02A332018
open OMA.S_oeis_a332018
open Function

private def Descends (f : ℕ → ℕ) (n k : ℕ) : Prop :=
  0 < k ∧ 0 < f^[k] n ∧ f^[k] n < n

private instance (f : ℕ → ℕ) (n k : ℕ) : Decidable (Descends f n k) :=
  inferInstanceAs (Decidable (0 < k ∧ 0 < f^[k] n ∧ f^[k] n < n))

private theorem iter_cycles (f : ℕ → ℕ) (bound : ℕ) (h_one : f 1 = 1)
    (covered : ∀ n : ℕ, 1 < n → n ≤ bound → ∃ k, Descends f n k) :
    ∀ n : ℕ, 0 < n → n ≤ bound → ∃ k m : ℕ, 0 < m ∧ f^[k + m] n = f^[k] n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hb
    by_cases h : n = 1
    · subst n
      exact ⟨0, 1, by decide, by simpa using h_one⟩
    · obtain ⟨j, hj, hpos, hlt⟩ := covered n (by omega) hb
      obtain ⟨k, m, hm, he⟩ := ih (f^[j] n) hlt hpos (hlt.le.trans hb)
      refine ⟨k + j, m, hm, ?_⟩
      rw [show k + j + m = (k + m) + j by omega, Function.iterate_add_apply,
        Function.iterate_add_apply f k j]
      exact he

private def t0 : Array ℕ := #[135652402482880378274515366737781401650522804001466816436037821001645972832974545175719946880033, 68902871267726613593312971391547842118656087072824148292346959321406335421495668141204190561313, 69033177912958762057060182338606198077586845814873236181983937751973546869517352939485526000673]
private def w0 (i : ℕ) : ℕ := t0.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check0 : ∀ i : Fin 192, Descends a (i.val + 2) (w0 i.val) := by
  decide +kernel
private theorem cert0 (n : ℕ) (hl : 2 ≤ n) (hu : n < 194) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 2, by omega⟩
  have he : i.val + 2 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check0 i⟩
private def t1 : Array ℕ := #[135652402482880378332411411356439499312091482622717324339098783840000350963205052278602395092001, 68903316869346199619945584590473954196751519288699756211521330054147668361953229355722002695201, 70402066088994828304150523807961691600562311982980006184058385638340291749669411825618508612641]
private def w1 (i : ℕ) : ℕ := t1.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check1 : ∀ i : Fin 192, Descends a (i.val + 194) (w1 i.val) := by
  decide +kernel
private theorem cert1 (n : ℕ) (hl : 194 ≤ n) (hu : n < 386) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 194, by omega⟩
  have he : i.val + 194 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check1 i⟩
private def t2 : Array ℕ := #[135652402482880378390307455975097597074093789010154724245751662823100871171030201976050253136929, 68903125897223358976325307417798608949204548374844135322075527374104230396440625990932842447905, 69033177913019470459942236371914462824672245000658934354178811463375867039192341356260914922529]
private def w2 (i : ℕ) : ℕ := t2.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check2 : ∀ i : Fin 192, Descends a (i.val + 386) (w2 i.val) := by
  decide +kernel
private theorem cert2 (n : ℕ) (hl : 386 ≤ n) (hu : n < 578) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 386, by omega⟩
  have he : i.val + 386 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check2 i⟩
private def t3 : Array ℕ := #[135652402482880378274515366737781401650522804001466816479593964616563203473139948493298319131681, 68902871267726376451114213367979614645278789279988775592437569967038616469490565370465683014689, 69228733366686872721341953125430684422727687087550592255830700261264604979584212704500124779553]
private def w3 (i : ℕ) : ℕ := t3.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check3 : ∀ i : Fin 192, Descends a (i.val + 578) (w3 i.val) := by
  decide +kernel
private theorem cert3 (n : ℕ) (hl : 578 ≤ n) (hu : n < 770) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 578, by omega⟩
  have he : i.val + 578 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check3 i⟩
private def t4 : Array ℕ := #[135652402482880378332411411356439499312091482622717324469767212737640720933140901532401388291105, 68902934925100636903804409256907377438346322138375988449964732839059697486896069026812672377889, 69033177912898053654178128305087308747164332255691701954421723175576909777727076780927488132129]
private def w4 (i : ℕ) : ℕ := t4.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check4 : ∀ i : Fin 192, Descends a (i.val + 770) (w4 i.val) := by
  decide +kernel
private theorem cert4 (n : ℕ) (hl : 770 ≤ n) (hu : n < 962) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 770, by omega⟩
  have he : i.val + 770 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check4 i⟩
private def t5 : Array ℕ := #[135652402482880378795579768305704281056592236540562401732196609071713206894525064307957201732641, 68903125897223358976325307417798608949204548374843377096738777332917418182019428004235710596129, 69163548215565585972345470929438896211567773943686129487939903812173666580181535664369315120161]
private def w5 (i : ℕ) : ℕ := t5.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check5 : ∀ i : Fin 192, Descends a (i.val + 962) (w5 i.val) := by
  decide +kernel
private theorem cert5 (n : ℕ) (hl : 962 ≤ n) (hu : n < 1154) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 962, by omega⟩
  have he : i.val + 962 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check5 i⟩
private def t6 : Array ℕ := #[135652402482880378274515366737781401650522804001466816479593964008090915363589835774880780518433, 68902871267726495022213592379763728381967438176406640348353852889207608231239279928328475149345, 69033177912958762057060182338500885785918288628175318154300267320011178505430993347436522538017]
private def w6 (i : ℕ) : ℕ := t6.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check6 : ∀ i : Fin 192, Descends a (i.val + 1154) (w6 i.val) := by
  decide +kernel
private theorem cert6 (n : ℕ) (hl : 1154 ≤ n) (hu : n < 1346) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 1154, by omega⟩
  have he : i.val + 1154 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check6 i⟩
private def t7 : Array ℕ := #[135652402482880378332411411356439499312091482622717324339098783840000350963205052278602395092001, 68902998582474897356494605145835140231413854996763245908982126618827588461254113090391027778593, 69619844274082385647023440663507178095049990933114368636130437273469314235159741419189773042721]
private def w7 (i : ℕ) : ℕ := t7.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check7 : ∀ i : Fin 192, Descends a (i.val + 1346) (w7 i.val) := by
  decide +kernel
private theorem cert7 (n : ℕ) (hl : 1346 ≤ n) (hu : n < 1538) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 1346, by omega⟩
  have he : i.val + 1346 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check7 i⟩
private def t8 : Array ℕ := #[135652402482880378448203500593755694785879281514498678172386655155921153190758993980006817956897, 68903125897223358976325307417798608949204548374843510901209968516656267396329063894404813587489, 69033177913019470459942236371914462824672245000658934354178811463375867039192341356260914922529]
private def w8 (i : ℕ) : ℕ := t8.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check8 : ∀ i : Fin 192, Descends a (i.val + 1538) (w8 i.val) := by
  decide +kernel
private theorem cert8 (n : ℕ) (hl : 1538 ≤ n) (hu : n < 1730) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 1538, by omega⟩
  have he : i.val + 1538 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check8 i⟩
private def t9 : Array ℕ := #[135652402482880378274515366737781401650522804001466816436037821001645972832974545175719946880033, 68902871267726435736663902873871671513623113728197462662198527591268555457463905503022003815457, 69554659122900390495144904434786342740981743130302756848304954490848820934556492580675679978529]
private def w9 (i : ℕ) : ℕ := t9.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check9 : ∀ i : Fin 192, Descends a (i.val + 1730) (w9 i.val) := by
  decide +kernel
private theorem cert9 (n : ℕ) (hl : 1730 ≤ n) (hu : n < 1922) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 1730, by omega⟩
  have he : i.val + 1730 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check9 i⟩
private def t10 : Array ℕ := #[135652402482880378332411411356439499312091482622717324382654926805880474286517002029868726158369, 68903444184094839096425355380113593519575233901892002081001375505613065972592545155252191527969, 69033177912898053654178128305139964892998610849040660968263558391736357325427351336554643620897]
private def w10 (i : ℕ) : ℕ := t10.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check10 : ∀ i : Fin 192, Descends a (i.val + 1922) (w10 i.val) := by
  decide +kernel
private theorem cert10 (n : ℕ) (hl : 1922 ≤ n) (hu : n < 2114) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 1922, by omega⟩
  have he : i.val + 1922 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check10 i⟩
private def t11 : Array ℕ := #[135652402482880378911371857543020476480163221549250309585466593737353770933982648315870331372577, 68902998582474838070944915639943083363069482658069040584665494941617031961807392518435540861985, 69098363064262174014702826633943562925825891989256244314199167957755207240784768130858783638561]
private def w11 (i : ℕ) : ℕ := t11.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check11 : ∀ i : Fin 192, Descends a (i.val + 2114) (w11 i.val) := by
  decide +kernel
private theorem cert11 (n : ℕ) (hl : 2114 ≤ n) (hu : n < 2306) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 2114, by omega⟩
  have he : i.val + 2114 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check11 i⟩
private def t12 : Array ℕ := #[135652402482880378274515366737781401650522804001466816479593964048655734570893176622775283090465, 68902871267726791449962039909224012723689060417450610915043405745312700028344704295771317503009, 69033177912958762057060182338658854223421124408222195195825772968053766254703363157519137539105]
private def w12 (i : ℕ) : ℕ := t12.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check12 : ∀ i : Fin 192, Descends a (i.val + 2306) (w12 i.val) := by
  decide +kernel
private theorem cert12 (n : ℕ) (hl : 2306 ≤ n) (hu : n < 2498) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 2306, by omega⟩
  have he : i.val + 2306 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check12 i⟩
private def t13 : Array ℕ := #[135652402482880378332411411356439499312091482622717324382654926805880474286517002029868726158369, 68902934925100636903804409256907377438346322138375943848474335777813414415459523730089593308193, 69163548215383460763699308829145508949471626232886321874462436164335590180911930330123225564193]
private def w13 (i : ℕ) : ℕ := t13.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check13 : ∀ i : Fin 192, Descends a (i.val + 2498) (w13 i.val) := by
  decide +kernel
private theorem cert13 (n : ℕ) (hl : 2498 ≤ n) (hu : n < 2690) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 2498, by omega⟩
  have he : i.val + 2498 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check13 i⟩
private def t14 : Array ℕ := #[135652402482880378390307455975097597074093789010154724245751663107054605622153587911311771141153, 68903062239849098523635111528870846156137015516456119637721342014774658929040391725483773953057, 69033177913019470459942236371914462824672245000658934354178811463375867039192341356260914922529]
private def w14 (i : ℕ) : ℕ := t14.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check14 : ∀ i : Fin 192, Descends a (i.val + 2690) (w14 i.val) := by
  decide +kernel
private theorem cert14 (n : ℕ) (hl : 2690 ≤ n) (hu : n < 2882) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 2690, by omega⟩
  have he : i.val + 2690 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check14 i⟩
private def t15 : Array ℕ := #[135652402482880378274515366737781401650522804001466816523150107014535857894205126374041614189601, 68902871267726376451114213367979614645278789279988686389456775844546050326617546834613697020961, 69228733366686872721341953124588186089379229593967248034361336802911514622665480658483856573473]
private def w15 (i : ℕ) : ℕ := t15.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check15 : ∀ i : Fin 192, Descends a (i.val + 2882) (w15 i.val) := by
  decide +kernel
private theorem cert15 (n : ℕ) (hl : 2882 ≤ n) (hu : n < 3074) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 2882, by omega⟩
  have he : i.val + 2882 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check15 i⟩
private def t16 : Array ℕ := #[135652402482880378332411411356439499312091482622717324469767212737640720933140901532401388291105, 68902998582474956642044294651727197099758179444972155986195069549288942806410215735359427347489, 69033177912898053654178128305139964892998610849040660968263558391736357325427351336554643620897]
private def w16 (i : ℕ) : ℕ := t16.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check16 : ∀ i : Fin 192, Descends a (i.val + 3074) (w16 i.val) := by
  decide +kernel
private theorem cert16 (n : ℕ) (hl : 3074 ≤ n) (hu : n < 3266) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 3074, by omega⟩
  have he : i.val + 3074 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check16 i⟩
private def t17 : Array ℕ := #[135652402482880379258748125254969062750876176575314033145276547774840282259658741187504222864417, 68903571498843182145156678640292948500677278383554491520293603988640714452928787262937240732705, 69228733366990414735752223291866695866486125829781165089121398386670364195186984715705172132897]
private def w17 (i : ℕ) : ℕ := t17.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check17 : ∀ i : Fin 192, Descends a (i.val + 3266) (w17 i.val) := by
  decide +kernel
private theorem cert17 (n : ℕ) (hl : 3266 ≤ n) (hu : n < 3458) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 3266, by omega⟩
  have he : i.val + 3266 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check17 i⟩
private def t18 : Array ℕ := #[135652402482880378274515366737781401650522804001466816436037821001645972832974545175719946880033, 68902871267726732164412350403331955855344735969241700837830462814851345683188601650802917934113, 69033177912958762057060182338606198077586845814873236181983937752330073600831542458725193253921]
private def w18 (i : ℕ) : ℕ := t18.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check18 : ∀ i : Fin 192, Descends a (i.val + 3458) (w18 i.val) := by
  decide +kernel
private theorem cert18 (n : ℕ) (hl : 3458 ≤ n) (hu : n < 3650) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 3458, by omega⟩
  have he : i.val + 3458 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check18 i⟩
private def t19 : Array ℕ := #[135652402482880378332411411356439499312091482622717324426211069771760597609828951781135057224737, 68903507841468980978016172257257242575954117863861662393044951807439400171063166900450108671009, 69163548215383460763699308830093319574488640913167584123615470055205646039516872331412024362017]
private def w19 (i : ℕ) : ℕ := t19.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check19 : ∀ i : Fin 192, Descends a (i.val + 3650) (w19 i.val) := by
  decide +kernel
private theorem cert19 (n : ℕ) (hl : 3650 ≤ n) (hu : n < 3842) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 3650, by omega⟩
  have he : i.val + 3650 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check19 i⟩
private def t20 : Array ℕ := #[135652402482880378506099545212413792497664774018842632099021647407611796795881104288174377632801, 68903253211971879881705699195654134535339614091618025819244839152941785902287136451908787536929, 69033177913019470459942236371914462824672245000658934354178811463375867039192341356260914922529]
private def w20 (i : ℕ) : ℕ := t20.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check20 : ∀ i : Fin 192, Descends a (i.val + 3842) (w20 i.val) := by
  decide +kernel
private theorem cert20 (n : ℕ) (hl : 3842 ≤ n) (hu : n < 4034) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 3842, by omega⟩
  have he : i.val + 3842 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check20 i⟩
private def t21 : Array ℕ := #[135652402482880378274515366737781401650522804001466816479593964048655734570893176622775283123233, 68902871267726435736663902873871671513623113728197462662198527591268555457463941531819022779425, 69228733366686872721341953124746154526882065374014125075886842451191786859480643481381463163937]
private def w21 (i : ℕ) : ℕ := t21.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check21 : ∀ i : Fin 192, Descends a (i.val + 4034) (w21 i.val) := by
  decide +kernel
private theorem cert21 (n : ℕ) (hl : 4034 ≤ n) (hu : n < 4226) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 4034, by omega⟩
  have he : i.val + 4034 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check21 i⟩
private def t22 : Array ℕ := #[135652402482880378332411411356439499312091482622717324469767212737640720933140901532401388291105, 68902934925100636903804409256907377438346322138375988449964774377434565765517097270783306138657, 69033177912898053654178128305087308747164332255691701954421723175576909777727076780927488132129]
private def w22 (i : ℕ) : ℕ := t22.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check22 : ∀ i : Fin 192, Descends a (i.val + 4226) (w22 i.val) := by
  decide +kernel
private theorem cert22 (n : ℕ) (hl : 4226 ≤ n) (hu : n < 4418) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 4226, by omega⟩
  have he : i.val + 4226 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check22 i⟩
private def t23 : Array ℕ := #[135652402482880378679787679068388085633021251531874493878926624446637462062370821147938574664737, 68903571498843182145156678640292948500677278383554759129235986356118412881547986985681173906465, 69228733366808289527106061191467996312721420932283439447960260306553006781773962438967183836193]
private def w23 (i : ℕ) : ℕ := t23.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check23 : ∀ i : Fin 192, Descends a (i.val + 4418) (w23 i.val) := by
  decide +kernel
private theorem cert23 (n : ℕ) (hl : 4418 ≤ n) (hu : n < 4610) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 4418, by omega⟩
  have he : i.val + 4418 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check23 i⟩
private def t24 : Array ℕ := #[135652402482880378274515366737781401650522804001466816479593964008090915363589835774880780518433, 68902871267726554307763281885655785250311762624615505824076398758422679504958837276573862757409, 69033177912958762057060182338500885785918288628175318154300267319615037692859671659434443047969]
private def w24 (i : ℕ) : ℕ := t24.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check24 : ∀ i : Fin 192, Descends a (i.val + 4610) (w24 i.val) := by
  decide +kernel
private theorem cert24 (n : ℕ) (hl : 4610 ≤ n) (hu : n < 4802) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 4610, by omega⟩
  have he : i.val + 4610 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check24 i⟩
private def t25 : Array ℕ := #[135652402482880378332411411356439499312091482622717324295542640874120227639893102527336064025633, 68902998582474897356494605145835140231413854996763245908982126618827588461254113090391027778593, 69228733366626164318459899091385233633962387594879467889850133523352720573305455327229716235297]
private def w25 (i : ℕ) : ℕ := t25.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check25 : ∀ i : Fin 192, Descends a (i.val + 4802) (w25 i.val) := by
  decide +kernel
private theorem cert25 (n : ℕ) (hl : 4802 ≤ n) (hu : n < 4994) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 4802, by omega⟩
  have he : i.val + 4802 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check25 i⟩
private def t26 : Array ℕ := #[135652402482880378390307455975097597074093789010154724245751662863665690378333542823944755708961, 68903253211971879881705699195654134535339614091618204225206427397926918188033389696394873308193, 69033177913019470459942236371914462824672245000658934354178811463375867039192341356260914922529]
private def w26 (i : ℕ) : ℕ := t26.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check26 : ∀ i : Fin 192, Descends a (i.val + 4994) (w26 i.val) := by
  decide +kernel
private theorem cert26 (n : ℕ) (hl : 4994 ≤ n) (hu : n < 5186) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 4994, by omega⟩
  have he : i.val + 4994 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check26 i⟩
private def t27 : Array ℕ := #[135652402482880378274515366737781401650522804001466816436037821001645972832974545175719946880033, 68902871267726376451114213367979614645278789279988686389456775844546050326617438748222640129057, 69098363064201465611820772600845922762077607176866382197371635110911449099396613599032832459809]
private def w27 (i : ℕ) : ℕ := t27.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check27 : ∀ i : Fin 192, Descends a (i.val + 5186) (w27 i.val) := by
  decide +kernel
private theorem cert27 (n : ℕ) (hl : 5186 ≤ n) (hu : n < 5378) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 5186, by omega⟩
  have he : i.val + 5186 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check27 i⟩
private def t28 : Array ℕ := #[135652402482880378332411411356439499312091482622717324426211069771760597609828951781135057224737, 68903062239849217094734490540654959892825712303359368843722315498059760381057883966038674015265, 69033177912898053654178128305139964892998610849040660968263558391736357325427351336554643620897]
private def w28 (i : ℕ) : ℕ := t28.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check28 : ∀ i : Fin 192, Descends a (i.val + 5378) (w28 i.val) := by
  decide +kernel
private theorem cert28 (n : ℕ) (hl : 5378 ≤ n) (hu : n < 5570) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 5378, by omega⟩
  have he : i.val + 5378 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check28 i⟩
private def t29 : Array ℕ := #[135652402482880378506099545212413792497664774018842632099021647407611796795881104288174377632801, 68903189554597619429015503306726371742272081233230679157246609712306460506434973550913740899361, 69163548215504877569463416895972663026979538977853554274219524452134547442377194905456652354593]
private def w29 (i : ℕ) : ℕ := t29.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check29 : ∀ i : Fin 192, Descends a (i.val + 5570) (w29 i.val) := by
  decide +kernel
private theorem cert29 (n : ℕ) (hl : 5570 ≤ n) (hu : n < 5762) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 5570, by omega⟩
  have he : i.val + 5570 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check29 i⟩
private def t30 : Array ℕ := #[135652402482880378274515366737781401650522804001466816479593964210915011400106540014353293378593, 68902871267726850735511729415116069592033384865659342586294760430788922087754625753847669228577, 69033177912958762057060182338922134952592517374966990265034949048890618074461868104692205126689]
private def w30 (i : ℕ) : ℕ := t30.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check30 : ∀ i : Fin 192, Descends a (i.val + 5762) (w30 i.val) := by
  decide +kernel
private theorem cert30 (n : ℕ) (hl : 5762 ≤ n) (hu : n < 5954) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 5762, by omega⟩
  have he : i.val + 5762 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check30 i⟩
private def t31 : Array ℕ := #[135652402482880378332411411356439499312091482622717324426211069771760597609828951781135057224737, 68902934925100636903804409256907377438346322138375943848474335777813414415459523730089593308193, 69424288820354274982741669877261909354086214187275561714543862141852950987281637428514700428321]
private def w31 (i : ℕ) : ℕ := t31.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check31 : ∀ i : Fin 192, Descends a (i.val + 5954) (w31 i.val) := by
  decide +kernel
private theorem cert31 (n : ℕ) (hl : 5954 ≤ n) (hu : n < 6146) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 5954, by omega⟩
  have he : i.val + 5954 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check31 i⟩
private def t32 : Array ℕ := #[135652402482880378448203500593755694785879281514498678172386655237050791605365675675795823100961, 68903062239849098523635111528870846156137015516456119637721342014774658929040427754280725808161, 69033177913019470459942236371914462824672245000658934354178811463375867039192341356260914922529]
private def w32 (i : ℕ) : ℕ := t32.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check32 : ∀ i : Fin 192, Descends a (i.val + 6146) (w32 i.val) := by
  decide +kernel
private theorem cert32 (n : ℕ) (hl : 6146 ≤ n) (hu : n < 6338) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 6146, by omega⟩
  have he : i.val + 6146 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check32 i⟩
private def t33 : Array ℕ := #[135652402482880378274515366737781401650522804001466816523150107095665496308811808069830619366433, 68902871267726435736663902873871671513623113728197462662198527591268555457463977560616041743393, 69554659122900390495144904434733686595147464536953797834463119274649759305599085856767148590113]
private def w33 (i : ℕ) : ℕ := t33.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check33 : ∀ i : Fin 192, Descends a (i.val + 6338) (w33 i.val) := by
  decide +kernel
private theorem cert33 (n : ℕ) (hl : 6338 ≤ n) (hu : n < 6530) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 6338, by omega⟩
  have he : i.val + 6338 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check33 i⟩
private def t34 : Array ℕ := #[135652402482880378332411411356439499312091482622717324339098783840000350963205052278602395092001, 68902998582474956642044294651727197099758179444972111384704672488042659734973670438636415386657, 69033177912898053654178128305192621038832889442389619982105393607895804873127625892181799109665]
private def w34 (i : ℕ) : ℕ := t34.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check34 : ∀ i : Fin 192, Descends a (i.val + 6530) (w34 i.val) := by
  decide +kernel
private theorem cert34 (n : ℕ) (hl : 6530 ≤ n) (hu : n < 6722) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 6530, by omega⟩
  have he : i.val + 6530 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check34 i⟩
private def t35 : Array ℕ := #[135652402482880378506099545212413792497664774018842632099021647934954446490824535310802911069217, 68903125897223358976325307417798608949204548374843733908661953822887682753512006550801852957729, 69685029425750048021958409159536629759149889715794910022984273207364864744138312896802915910689]
private def w35 (i : ℕ) : ℕ := t35.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check35 : ∀ i : Fin 192, Descends a (i.val + 6722) (w35 i.val) := by
  decide +kernel
private theorem cert35 (n : ℕ) (hl : 6722 ≤ n) (hu : n < 6914) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 6722, by omega⟩
  have he : i.val + 6722 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check35 i⟩
private def t36 : Array ℕ := #[135652402482880378274515366737781401650522804001466816436037821001645972832974545175719946880033, 68902871267726613593312971391547842118656087072824148292346959321406335421495668141204190561313, 69033177912958762057060182338553541931752567221524277168142102535774485240559946215061598536737]
private def w36 (i : ℕ) : ℕ := t36.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check36 : ∀ i : Fin 192, Descends a (i.val + 6914) (w36 i.val) := by
  decide +kernel
private theorem cert36 (n : ℕ) (hl : 6914 ≤ n) (hu : n < 7106) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 6914, by omega⟩
  have he : i.val + 6914 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check36 i⟩
private def t37 : Array ℕ := #[135652402482880378332411411356439499312091482622717324382654926805880474286517002029868726158369, 68903316869346199619945584590473954196751519288699756211521413130897404919195285843663270216737, 69293918517868867873220489353256365297613198803429900808344984369253718131797058434946118485025]
private def w37 (i : ℕ) : ℕ := t37.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check37 : ∀ i : Fin 192, Descends a (i.val + 7106) (w37 i.val) := by
  decide +kernel
private theorem cert37 (n : ℕ) (hl : 7106 ≤ n) (hu : n < 7298) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 7106, by omega⟩
  have he : i.val + 7106 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check37 i⟩
private def t38 : Array ℕ := #[135652402482880378390307455975097597074093789010154724245751662782536051963726861128155750564897, 68902998582474838070944915639943083363069482658068862178703906696631899676061211331543526573089, 69033177913019470459942236371914462824672245000658934354178811463375867039192341356260914922529]
private def w38 (i : ℕ) : ℕ := t38.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check38 : ∀ i : Fin 192, Descends a (i.val + 7298) (w38 i.val) := by
  decide +kernel
private theorem cert38 (n : ℕ) (hl : 7298 ≤ n) (hu : n < 7490) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 7298, by omega⟩
  have he : i.val + 7298 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check38 i⟩
private def t39 : Array ℕ := #[135652402482880378274515366737781401650522804001466816479593964373174288229319903405931303699489, 68902871267726376451114213367979614645278789279988686389456775844546050326617474777019659093025, 69359103669172279830863133648751698583355080757859785982085720223791019714965222475018764583969]
private def w39 (i : ℕ) : ℕ := t39.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check39 : ∀ i : Fin 192, Descends a (i.val + 7490) (w39 i.val) := by
  decide +kernel
private theorem cert39 (n : ℕ) (hl : 7490 ≤ n) (hu : n < 7682) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 7490, by omega⟩
  have he : i.val + 7490 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check39 i⟩
private def t40 : Array ℕ := #[135652402482880378332411411356439499312091482622717324469767212737640720933140901532401388291105, 68902934925100636903804409256907377438346322138375988449964774377434565765517097270783272584225, 69033177912898053654178128305087308747164332255691701954421723175576909777727076780927488132129]
private def w40 (i : ℕ) : ℕ := t40.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check40 : ∀ i : Fin 192, Descends a (i.val + 7682) (w40 i.val) := by
  decide +kernel
private theorem cert40 (n : ℕ) (hl : 7682 ≤ n) (hu : n < 7874) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 7682, by omega⟩
  have he : i.val + 7682 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check40 i⟩
private def t41 : Array ℕ := #[135652402482880378911371857543020476480163221549250309585466593818483409348589330011659336516641, 68903062239849098523635111528870846156137015516456075036230944953528375857603882457557680292897, 69424288820536400191387831977555296616182361898075369328021329789691027386551242762760789984289]
private def w41 (i : ℕ) : ℕ := t41.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check41 : ∀ i : Fin 192, Descends a (i.val + 7874) (w41 i.val) := by
  decide +kernel
private theorem cert41 (n : ℕ) (hl : 7874 ≤ n) (hu : n < 8066) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 7874, by omega⟩
  have he : i.val + 7874 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check41 i⟩
private def t42 : Array ℕ := #[135652402482880378274515366737781401650522804001466816479593964008090915363589835774880780518433, 68902871267726495022213592379763728381967438176406372739411470521729909802620008147990403384353, 69033177912958762057060182338500885785918288628175318154300267319694265855373935997131066213409]
private def w42 (i : ℕ) : ℕ := t42.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check42 : ∀ i : Fin 192, Descends a (i.val + 8066) (w42 i.val) := by
  decide +kernel
private theorem cert42 (n : ℕ) (hl : 8066 ≤ n) (hu : n < 8258) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 8066, by omega⟩
  have he : i.val + 8066 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check42 i⟩
private def t43 : Array ℕ := #[135652402482880378332411411356439499312091482622717324339098783840000350963205052278602395092001, 68902998582474897356494605145835140231413854996763245908982126618827588461254113090391027778593, 69098363064140757208938718567800938744163600957825479094385937480029068099423072778678378202145]
private def w43 (i : ℕ) : ℕ := t43.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check43 : ∀ i : Fin 192, Descends a (i.val + 8258) (w43 i.val) := by
  decide +kernel
private theorem cert43 (n : ℕ) (hl : 8258 ≤ n) (hu : n < 8450) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 8258, by omega⟩
  have he : i.val + 8258 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check43 i⟩
private def t44 : Array ℕ := #[135652402482880378506099545212413792497664774018842632099021647732130350454307831071330398209057, 68903571498843182145156678640292948500677278383554536121784001049886997524365296530863334392865, 69033177913019470459942236371914462824672245000658934354178811463375867039192341356260914922529]
private def w44 (i : ℕ) : ℕ := t44.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check44 : ∀ i : Fin 192, Descends a (i.val + 8450) (w44 i.val) := by
  decide +kernel
private theorem cert44 (n : ℕ) (hl : 8450 ≤ n) (hu : n < 8642) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 8450, by omega⟩
  have he : i.val + 8450 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check44 i⟩
private def t45 : Array ℕ := #[135652402482880378274515366737781401650522804001466816436037821001645972832974545175719946880033, 68902871267726554307763281885655785250311762624615104410662825207206131862029929606066755109921, 69163548215444169166581362862664398279894139792067856102024650740692613191445074319918851195937]
private def w45 (i : ℕ) : ℕ := t45.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check45 : ∀ i : Fin 192, Descends a (i.val + 8642) (w45 i.val) := by
  decide +kernel
private theorem cert45 (n : ℕ) (hl : 8642 ≤ n) (hu : n < 8834) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 8642, by omega⟩
  have he : i.val + 8642 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check45 i⟩
private def t46 : Array ℕ := #[135652402482880378332411411356439499312091482622717324382654926805880474286517002029868726158369, 68903189554597797285664571824402542347305102468342793838970004449682028396309046494193284842529, 69033177912898053654178128305139964892998610849040660968263558391736357325427351336554643620897]
private def w46 (i : ℕ) : ℕ := t46.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check46 : ∀ i : Fin 192, Descends a (i.val + 8834) (w46 i.val) := by
  decide +kernel
private theorem cert46 (n : ℕ) (hl : 8834 ≤ n) (hu : n < 9026) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 8834, by omega⟩
  have he : i.val + 8834 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check46 i⟩
private def t47 : Array ℕ := #[135652402482880378911371857543020476480163221549250309585466593737353770933982648315870331372577, 68903062239849098523635111528870846156137015516456164239211739076020942000476828935815561249825, 69163548215504877569463416895972663026979538977853554274219524452134547442377194905456652354593]
private def w47 (i : ℕ) : ℕ := t47.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check47 : ∀ i : Fin 192, Descends a (i.val + 9026) (w47 i.val) := by
  decide +kernel
private theorem cert47 (n : ℕ) (hl : 9026 ≤ n) (hu : n < 9218) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 9026, by omega⟩
  have he : i.val + 9026 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check47 i⟩
private def t48 : Array ℕ := #[135652402482880378274515366737781401650522804001466816479593964008090915363589835774880780518433, 68902871267726850735511729415116069592033384865659342586294760430788922087754625753847669228577, 69033177912958762057060182339027447244261074561664908292718619481249127251119549384502769910817]
private def w48 (i : ℕ) : ℕ := t48.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check48 : ∀ i : Fin 192, Descends a (i.val + 9218) (w48 i.val) := by
  decide +kernel
private theorem cert48 (n : ℕ) (hl : 9218 ≤ n) (hu : n < 9410) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 9218, by omega⟩
  have he : i.val + 9218 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check48 i⟩
private def t49 : Array ℕ := #[135652402482880378332411411356439499312091482622717324426211069771760597609828951781135057224737, 68902934925100636903804409256907377438346322138375943848474335777813414415459523730089593308193, 69293918517868867873220489353203709151778920210080941794503149153094270584096783879318962996257]
private def w49 (i : ℕ) : ℕ := t49.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check49 : ∀ i : Fin 192, Descends a (i.val + 9410) (w49 i.val) := by
  decide +kernel
private theorem cert49 (n : ℕ) (hl : 9410 ≤ n) (hu : n < 9602) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 9410, by omega⟩
  have he : i.val + 9410 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check49 i⟩
private def t50 : Array ℕ := #[135652402482880378390307455975097597074093789010154724245751662782536051963726861128155750564897, 68903062239849098523635111528870846156137015516456119637721342014774658929040319667889601807393, 69033177913019470459942236371914462824672245000658934354178811463375867039192341356260914922529]
private def w50 (i : ℕ) : ℕ := t50.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check50 : ∀ i : Fin 192, Descends a (i.val + 9602) (w50 i.val) := by
  decide +kernel
private theorem cert50 (n : ℕ) (hl : 9602 ≤ n) (hu : n < 9794) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 9602, by omega⟩
  have he : i.val + 9602 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check50 i⟩
private def t51 : Array ℕ := #[135652402482880378274515366737781401650522804001466816523150106973971038686901785526147111715873, 68902871267726376451114213367979614645278789279988730990947172905792333398054056102539690017825, 69163548215444169166581362862559085988225582605369938074340980308334104014787393039867768243233]
private def w51 (i : ℕ) : ℕ := t51.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check51 : ∀ i : Fin 192, Descends a (i.val + 9794) (w51 i.val) := by
  decide +kernel
private theorem cert51 (n : ℕ) (hl : 9794 ≤ n) (hu : n < 9986) : ∃ k, Descends a n k := by
  let i : Fin 192 := ⟨n - 9794, by omega⟩
  have he : i.val + 9794 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check51 i⟩
private def t52 : Array ℕ := #[1218675221385714926625]
private def w52 (i : ℕ) : ℕ := t52.getD (i/64) 0 / 2^(5*(i%64)) % 32
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 22000 in
private theorem check52 : ∀ i : Fin 15, Descends a (i.val + 9986) (w52 i.val) := by
  decide +kernel
private theorem cert52 (n : ℕ) (hl : 9986 ≤ n) (hu : n < 10001) : ∃ k, Descends a n k := by
  let i : Fin 15 := ⟨n - 9986, by omega⟩
  have he : i.val + 9986 = n := by dsimp [i] <;> omega
  exact ⟨_, he ▸ check52 i⟩
private theorem allDesc (n : ℕ) (hl : 1 < n) (hu : n ≤ 10000) : ∃ k, Descends a n k := by
  by_cases cut4994 : n < 4994
  ·
    by_cases cut2498 : n < 2498
    ·
      by_cases cut1154 : n < 1154
      ·
        by_cases cut578 : n < 578
        ·
          by_cases cut194 : n < 194
          ·
            exact cert0 n (by omega) (by omega)
          ·
            by_cases cut386 : n < 386
            ·
              exact cert1 n (by omega) (by omega)
            ·
              exact cert2 n (by omega) (by omega)
        ·
          by_cases cut770 : n < 770
          ·
            exact cert3 n (by omega) (by omega)
          ·
            by_cases cut962 : n < 962
            ·
              exact cert4 n (by omega) (by omega)
            ·
              exact cert5 n (by omega) (by omega)
      ·
        by_cases cut1730 : n < 1730
        ·
          by_cases cut1346 : n < 1346
          ·
            exact cert6 n (by omega) (by omega)
          ·
            by_cases cut1538 : n < 1538
            ·
              exact cert7 n (by omega) (by omega)
            ·
              exact cert8 n (by omega) (by omega)
        ·
          by_cases cut2114 : n < 2114
          ·
            by_cases cut1922 : n < 1922
            ·
              exact cert9 n (by omega) (by omega)
            ·
              exact cert10 n (by omega) (by omega)
          ·
            by_cases cut2306 : n < 2306
            ·
              exact cert11 n (by omega) (by omega)
            ·
              exact cert12 n (by omega) (by omega)
    ·
      by_cases cut3650 : n < 3650
      ·
        by_cases cut3074 : n < 3074
        ·
          by_cases cut2690 : n < 2690
          ·
            exact cert13 n (by omega) (by omega)
          ·
            by_cases cut2882 : n < 2882
            ·
              exact cert14 n (by omega) (by omega)
            ·
              exact cert15 n (by omega) (by omega)
        ·
          by_cases cut3266 : n < 3266
          ·
            exact cert16 n (by omega) (by omega)
          ·
            by_cases cut3458 : n < 3458
            ·
              exact cert17 n (by omega) (by omega)
            ·
              exact cert18 n (by omega) (by omega)
      ·
        by_cases cut4226 : n < 4226
        ·
          by_cases cut3842 : n < 3842
          ·
            exact cert19 n (by omega) (by omega)
          ·
            by_cases cut4034 : n < 4034
            ·
              exact cert20 n (by omega) (by omega)
            ·
              exact cert21 n (by omega) (by omega)
        ·
          by_cases cut4610 : n < 4610
          ·
            by_cases cut4418 : n < 4418
            ·
              exact cert22 n (by omega) (by omega)
            ·
              exact cert23 n (by omega) (by omega)
          ·
            by_cases cut4802 : n < 4802
            ·
              exact cert24 n (by omega) (by omega)
            ·
              exact cert25 n (by omega) (by omega)
  ·
    by_cases cut7490 : n < 7490
    ·
      by_cases cut6146 : n < 6146
      ·
        by_cases cut5570 : n < 5570
        ·
          by_cases cut5186 : n < 5186
          ·
            exact cert26 n (by omega) (by omega)
          ·
            by_cases cut5378 : n < 5378
            ·
              exact cert27 n (by omega) (by omega)
            ·
              exact cert28 n (by omega) (by omega)
        ·
          by_cases cut5762 : n < 5762
          ·
            exact cert29 n (by omega) (by omega)
          ·
            by_cases cut5954 : n < 5954
            ·
              exact cert30 n (by omega) (by omega)
            ·
              exact cert31 n (by omega) (by omega)
      ·
        by_cases cut6722 : n < 6722
        ·
          by_cases cut6338 : n < 6338
          ·
            exact cert32 n (by omega) (by omega)
          ·
            by_cases cut6530 : n < 6530
            ·
              exact cert33 n (by omega) (by omega)
            ·
              exact cert34 n (by omega) (by omega)
        ·
          by_cases cut7106 : n < 7106
          ·
            by_cases cut6914 : n < 6914
            ·
              exact cert35 n (by omega) (by omega)
            ·
              exact cert36 n (by omega) (by omega)
          ·
            by_cases cut7298 : n < 7298
            ·
              exact cert37 n (by omega) (by omega)
            ·
              exact cert38 n (by omega) (by omega)
    ·
      by_cases cut8834 : n < 8834
      ·
        by_cases cut8066 : n < 8066
        ·
          by_cases cut7682 : n < 7682
          ·
            exact cert39 n (by omega) (by omega)
          ·
            by_cases cut7874 : n < 7874
            ·
              exact cert40 n (by omega) (by omega)
            ·
              exact cert41 n (by omega) (by omega)
        ·
          by_cases cut8450 : n < 8450
          ·
            by_cases cut8258 : n < 8258
            ·
              exact cert42 n (by omega) (by omega)
            ·
              exact cert43 n (by omega) (by omega)
          ·
            by_cases cut8642 : n < 8642
            ·
              exact cert44 n (by omega) (by omega)
            ·
              exact cert45 n (by omega) (by omega)
      ·
        by_cases cut9410 : n < 9410
        ·
          by_cases cut9026 : n < 9026
          ·
            exact cert46 n (by omega) (by omega)
          ·
            by_cases cut9218 : n < 9218
            ·
              exact cert47 n (by omega) (by omega)
            ·
              exact cert48 n (by omega) (by omega)
        ·
          by_cases cut9794 : n < 9794
          ·
            by_cases cut9602 : n < 9602
            ·
              exact cert49 n (by omega) (by omega)
            ·
              exact cert50 n (by omega) (by omega)
          ·
            by_cases cut9986 : n < 9986
            ·
              exact cert51 n (by omega) (by omega)
            ·
              exact cert52 n (by omega) (by omega)
theorem solution : OMA.R_oeis_a332018_R1.H1 :=
  iter_cycles a 10000 (by decide +kernel) allDesc
end Dec02A332018
theorem OMA.solution : OMA.R_oeis_a332018_R1.H1 := Dec02A332018.solution

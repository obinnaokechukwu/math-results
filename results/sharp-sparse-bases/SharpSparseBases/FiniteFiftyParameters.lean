module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import SharpSparseBases.CountingLower
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring

/-! # Explicit numerical ledger for the finite constant 50
Section 8. Scalar bounds here do not assume or assert the full moment theorem. -/
@[expose] public section
namespace SharpSparseBases
namespace FiniteFifty
open Real

theorem log250_bounds : (11/2:ℝ)<log 250 ∧ log 250<6 := by
  have he : log (250:ℝ)=log 2+3*log 5 := by
    rw [show (250:ℝ)=2*5^3 by norm_num, log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
  rw [he]
  constructor
  · linarith [log_two_gt_d9,log_five_gt_d9]
  · linarith [log_two_lt_d9,log_five_lt_d9]

theorem log100_bounds : (46/10:ℝ)<log 100 ∧ log 100<47/10 := by
  have he : log (100:ℝ)=2*log 2+2*log 5 := by
    rw [show (100:ℝ)=2^2*5^2 by norm_num,log_mul (by norm_num) (by norm_num),log_pow,log_pow]
    norm_num
  rw [he]
  constructor
  · linarith [log_two_gt_d9,log_five_gt_d9]
  · linarith [log_two_lt_d9,log_five_lt_d9]

/-- Linear lower bounds of the log at endpoints persist on the interval. -/
theorem log_linear_interval {a b x c : ℝ} (ha : 0<a) (hax : a≤x) (hxb : x≤b)
    (h₁ : c*a≤log a) (h₂ : c*b≤log b) : c*x≤log x := by
  by_cases hab : a=b
  · have hx : x=a := le_antisymm (hxb.trans_eq hab.symm) hax
    simpa [hx] using h₁
  have hab' : a<b := lt_of_le_of_ne (hax.trans hxb) hab
  let s := (b-x)/(b-a)
  let t := (x-a)/(b-a)
  have hs : 0≤s := div_nonneg (sub_nonneg.mpr hxb) (sub_pos.mpr hab').le
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hax) (sub_pos.mpr hab').le
  have hst : s+t=1 := by dsimp [s,t]; field_simp [sub_ne_zero.mpr hab'.ne']; ring
  have hx : s*a+t*b=x := by dsimp [s,t];field_simp [sub_ne_zero.mpr hab'.ne'];ring
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 ha (ha.trans_le (hax.trans hxb)) hs ht hst
  simp only [smul_eq_mul] at hlog
  rw [hx] at hlog
  calc
    c*x = s*(c*a)+t*(c*b) := by rw [←hx];ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h₁ hs) (mul_le_mul_of_nonneg_left h₂ ht)
    _ ≤ log x := hlog

private theorem log_log_three_large : (4/50:ℝ)*log 3≤log (log 3) := by
  have hlow : (1098/1000:ℝ)≤log 3 := by linarith [log_three_gt_d9]
  have hhi : log 3≤(11/10:ℝ) := by linarith [log_three_lt_d9]
  have hl := (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<1098/1000)).trans
    (log_le_log (by norm_num) hlow)
  norm_num at hl ⊢
  linarith

private theorem log_log_hundred_large : (4/50:ℝ)*log 100≤log (log 100) := by
  have hl := (one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<46/10)).trans
    (log_le_log (by norm_num) log100_bounds.1.le)
  norm_num at hl ⊢
  linarith [log100_bounds.2]

/-- The manuscript's direct small-order inequality, for all real N in this
range and hence every natural group order 3≤N≤exp 250. -/
theorem small_order_bound {N : ℝ} (hN : 3≤N) (hNmax : N≤exp 250) :
    1+1/sqrt N≤50*log (log N)/log N := by
  have hn : 0<N := by linarith
  have hL : 0<log N := log_pos (by linarith)
  have h3 : 0<log 3 := log_pos (by norm_num)
  by_cases h100 : N≤100
  · have hLlo := log_le_log (by norm_num : (0:ℝ)<3) hN
    have hLhi := log_le_log hn h100
    have hlog := log_linear_interval h3 hLlo hLhi log_log_three_large log_log_hundred_large
    have hs : 1≤sqrt N := by rw [le_sqrt (by norm_num) hn.le];linarith
    have hsinv : 1/sqrt N≤1 := (div_le_one (by positivity)).mpr hs
    have hbig : 4≤50*log (log N)/log N := by
      apply (le_div_iff₀ hL).mpr
      linarith
    linarith
  · have hLlo := log_le_log (by norm_num : (0:ℝ)<100) (le_of_not_ge h100)
    have hLhi : log N≤250 := by
      have h := log_le_log hn hNmax
      rwa [log_exp] at h
    have h1 : (11/500:ℝ)*log 100≤log (log 100) := by
      have hs : 0≤log (100:ℝ) := log_nonneg (by norm_num)
      linarith [log_log_hundred_large]
    have h2 : (11/500:ℝ)*250≤log 250 := by linarith [log250_bounds.1]
    have hlog := log_linear_interval (log_pos (by norm_num)) hLlo hLhi h1 h2
    have hs : 10≤sqrt N := by rw [le_sqrt (by norm_num) hn.le];linarith
    have hsinv : 1/sqrt N≤1/10 := (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs)
    have hbig : 11/10≤50*log (log N)/log N := by
      apply (le_div_iff₀ hL).mpr
      linarith
    linarith

/-- Checked endpoint numerical exponential bound via Mathlib's rational
bounds for e, with no floating-point or oracle estimate. -/
theorem exp_ge_pow27 {n : ℕ} {x : ℝ} (h : (n:ℝ)≤x) :
    (27/10:ℝ)^n≤exp x := by
  have he : (27/10:ℝ)≤exp 1 := by linarith [exp_one_gt_d9]
  calc
    _ ≤ (exp 1)^n := pow_le_pow_left₀ (by norm_num) he _
    _ = exp (n:ℝ) := by rw [←exp_natCast_mul,mul_one]
    _ ≤ _ := exp_le_exp.mpr h

/-- The logarithmic tangent inequality supplies the monotone exponential
comparison at every L≥250. -/
theorem pow_exp_envelope (p : ℕ) {c β L : ℝ} (hc : 0<c) (hL : 250≤L)
    (hβ : (p:ℝ)/250≤β) (hbase : c*250^p≤exp (β*250)) :
    c*L^p≤exp (β*L) := by
  have hLp : 0<L := by linarith
  have ht := log_le_sub_one_of_pos (show 0<L/250 by positivity)
  rw [log_div hLp.ne' (by norm_num : (250:ℝ)≠0)] at ht
  have hl : log L≤log 250+(L-250)/250 := by linarith
  have hb := log_le_log (show 0<c*250^p by positivity) hbase
  rw [log_exp,log_mul hc.ne' (by positivity),log_pow] at hb
  apply (log_le_log_iff (by positivity : 0<c*L^p) (exp_pos _)).mp
  rw [log_exp,log_mul hc.ne' (by positivity),log_pow]
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg p : 0≤(p:ℝ)),
    mul_le_mul_of_nonneg_right hβ (sub_nonneg.mpr hL)]

theorem large_log_bounds {L : ℝ} (hL : 250≤L) :
    11/2≤log L ∧ 36*log L≤L := by
  have hl : 0<L := by linarith
  have h := log_le_sub_one_of_pos (show 0<L/250 by positivity)
  rw [log_div hl.ne' (by norm_num : (250:ℝ)≠0)] at h
  exact ⟨log250_bounds.1.le.trans (log_le_log (by norm_num) hL),by linarith [log250_bounds.2]⟩

theorem large_exponential_comparisons {L : ℝ} (hL : 250≤L) :
    L^6/1000≤exp (L/8) ∧ L^7≤exp (3*L/8) := by
  constructor
  · have hbase : (1/1000:ℝ)*250^6≤exp ((1/8:ℝ)*250) := by
      refine (show (1/1000:ℝ)*250^6≤(27/10:ℝ)^31 by norm_num).trans (exp_ge_pow27 (n:=31) (by norm_num))
    have h := pow_exp_envelope 6 (c:=1/1000) (β:=1/8) (by norm_num) hL (by norm_num) hbase
    rw [show (1/8:ℝ)*L=L/8 by ring] at h
    linarith
  · have hbase : (1:ℝ)*250^7≤exp ((3/8:ℝ)*250) := by
      refine (show (1:ℝ)*250^7≤(27/10:ℝ)^93 by norm_num).trans (exp_ge_pow27 (n:=93) (by norm_num))
    have h := pow_exp_envelope 7 (c:=1) (β:=3/8) (by norm_num) hL (by norm_num) hbase
    rw [show (3/8:ℝ)*L=3*L/8 by ring] at h
    simpa only [one_mul] using h

theorem moment_error_numeric {L : ℝ} (hL : 250≤L) :
    6*L^8/exp (L/2)≤1/1000 ∧ 4*exp (-L/24)≤1/1000 := by
  constructor
  · apply (div_le_iff₀ (exp_pos _)).mpr
    have hbase : (6000:ℝ)*250^8≤exp ((1/2:ℝ)*250) := by
      refine (show (6000:ℝ)*250^8≤(27/10:ℝ)^125 by norm_num).trans (exp_ge_pow27 (n:=125) (by norm_num))
    have hh := pow_exp_envelope 8 (c:=6000) (β:=1/2) (by norm_num) hL (by norm_num) hbase
    rw [show (1/2:ℝ)*L=L/2 by ring] at hh
    linarith
  · have h₁ : (4000:ℝ)≤exp (L/24) :=
      (show (4000:ℝ)≤(27/10:ℝ)^10 by norm_num).trans (exp_ge_pow27 (n:=10) (by linarith))
    rw [show -L/24=-(L/24) by ring,exp_neg]
    have h := (div_le_iff₀ (exp_pos (L/24))).mpr (show (4:ℝ)≤(1/1000)*exp (L/24) by linarith)
    simpa [div_eq_mul_inv] using h

theorem moment_C_numeric {L : ℝ} (hL : 250≤L) :
    exp (1/10)*(1+6*L^8/exp (L/2))+4*exp (-L/24)<6/5 := by
  obtain ⟨h1,h2⟩ := moment_error_numeric hL
  have he : exp (1/10:ℝ)≤10/9 := by
    have h := Real.exp_bound_div_one_sub_of_interval' (x:=1/10) (by norm_num) (by norm_num)
    norm_num at h ⊢
    exact h.le
  calc
    _ ≤ (10/9:ℝ)*(1+1/1000)+1/1000 := by
      apply add_le_add _ h2
      exact mul_le_mul he (by linarith) (by positivity) (by norm_num)
    _ < _ := by norm_num


noncomputable def kParam (L : ℝ) : ℕ := ⌊L/(12*log L)⌋₊
noncomputable def bParam (L : ℝ) (r : ℕ) : ℕ := ⌊(r:ℝ)/L⌋₊
noncomputable def BParam (L : ℝ) (r : ℕ) : ℕ := bParam L r-kParam L+1
noncomputable def HParam (L : ℝ) (r : ℕ) : ℝ := (r:ℝ)/(20*(kParam L:ℝ)^2*L^3)
noncomputable def SParam (L : ℝ) : ℕ := ⌊exp (L/8)⌋₊
noncomputable def sParam (L : ℝ) (r : ℕ) : ℕ := ⌈8*(kParam L:ℝ)*r/HParam L r⌉₊

/-- The actual floor choices from Section 8 satisfy the source inequalities
and the integer witness feasibility conditions. -/
theorem parameters_legal {L : ℝ} (hL : 250≤L) {r : ℕ}
    (hrlo : exp (L/2)/L < (r:ℝ)) (_hrhi : (r:ℝ)≤exp (L/2)) :
    3≤kParam L ∧ L/(16*log L)≤(kParam L:ℝ) ∧ (kParam L:ℝ)≤L/66 ∧
    kParam L≤bParam L r ∧ bParam L r≤r ∧
    (r:ℝ)/(2*L)≤(BParam L r:ℝ) := by
  have hLp : 0<L := by linarith
  have hrp : 0<(r:ℝ) := (div_pos (exp_pos _) hLp).trans hrlo
  have hlog : 0<log L := log_pos (by linarith)
  have ⟨hloglo,hloghi⟩ := large_log_bounds hL
  let t := L/(12*log L)
  let k := kParam L
  let b := bParam L r
  have ht : 3≤t := (le_div_iff₀ (by positivity)).mpr (by linarith)
  have hk3 : 3≤k := (Nat.le_floor_iff (by linarith)).mpr (by exact ht)
  have hklt : t<(k:ℝ)+1 := Nat.lt_floor_add_one t
  have hk3R : (3:ℝ)≤k := by change 3≤(kParam L:ℝ);exact_mod_cast hk3
  have hklo : L/(16*log L)≤(k:ℝ) := by
    have he : L/(16*log L)=(3/4:ℝ)*t := by unfold t;ring
    rw [he];linarith
  have hkhi : (k:ℝ)≤L/66 := (Nat.floor_le (by positivity : 0≤t)).trans
    (div_le_div_of_nonneg_left hLp.le (by norm_num) (by linarith))
  have hNlarge : 2*L^3≤exp (L/2) := by
    have he := (large_exponential_comparisons hL).2.trans (exp_le_exp.mpr (by linarith : 3*L/8≤L/2))
    have hp : (2:ℝ)≤L^4 := by
      exact (show (2:ℝ)≤250^4 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hL _)
    calc
      _ ≤ L^4*L^3 := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = L^7 := by ring
      _ ≤ _ := he
  have hrBig : 2*L^2 < (r:ℝ) := by
    have h := (le_div_iff₀ hLp).mpr (show (2*L^2)*L≤exp (L/2) by simpa [pow_succ,mul_assoc] using hNlarge)
    exact h.trans_lt hrlo
  have hkHalf : (k:ℝ)≤(r:ℝ)/(2*L) := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      (k:ℝ)*(2*L) ≤ L*(2*L) := mul_le_mul_of_nonneg_right (hkhi.trans (by linarith)) (by positivity)
      _ ≤ _ := by nlinarith
  have hbLow : (r:ℝ)/L < (b:ℝ)+1 := Nat.lt_floor_add_one _
  have hfrac : (k:ℝ)≤(r:ℝ)/L-1 := by
    have he : (r:ℝ)/L=2*((r:ℝ)/(2*L)) := by ring
    rw [he]
    linarith
  have hkb : k≤b := by exact_mod_cast (show (k:ℝ)≤b by linarith)
  have hbr : b≤r := by
    exact_mod_cast (Nat.floor_le (div_nonneg hrp.le hLp.le)).trans (div_le_self hrp.le (by linarith))
  have hB : (r:ℝ)/(2*L)≤(BParam L r:ℝ) := by
    unfold BParam
    change (r:ℝ)/(2*L)≤((b-k+1:ℕ):ℝ)
    rw [Nat.cast_add,Nat.cast_sub hkb,Nat.cast_one]
    have he : (r:ℝ)/L=2*((r:ℝ)/(2*L)) := by ring
    linarith [he]
  exact ⟨hk3,hklo,hkhi,hkb,hbr,hB⟩

/-- The prescribed large-overlap branch's integer number of rows is feasible
and both numerical charges are at most 1/(2k). -/
theorem pivot_parameters {L : ℝ} (hL : 250≤L) {r : ℕ}
    (hrlo : exp (L/2)/L < (r:ℝ)) (hrhi : (r:ℝ)≤exp (L/2)) :
    1≤sParam L r ∧ sParam L r≤SParam L ∧
      (sParam L r:ℝ)≤HParam L r/(8*kParam L) ∧
      4*(sParam L r:ℝ)/HParam L r≤1/(2*kParam L) ∧
      4*(r:ℝ)/(HParam L r*(sParam L r:ℝ))≤1/(2*kParam L) := by
  obtain ⟨hk3,_,hkhi,_,_,_⟩ := parameters_legal hL hrlo hrhi
  let k : ℝ := kParam L
  let H := HParam L r
  let s : ℕ := sParam L r
  have hLp : 0<L := by linarith
  have hk : 0<k := by change 0<(kParam L:ℝ);exact_mod_cast (show 0<kParam L by omega)
  have hr : 0<(r:ℝ) := (div_pos (exp_pos _) hLp).trans hrlo
  have hH : 0<H := by unfold H HParam;positivity
  have he : 8*k*r/H=160*k^3*L^3 := by
    unfold H HParam
    change 8*k*r/((r:ℝ)/(20*k^2*L^3))=_
    field_simp [hk.ne',hLp.ne',hr.ne']
    ring
  have hs1 : 1≤s := (Nat.one_le_ceil_iff).mpr (by positivity : 0<8*k*r/H)
  have hslo : 8*k*r/H≤(s:ℝ) := Nat.le_ceil _
  have hsHi : (s:ℝ)<8*k*r/H+1 := Nat.ceil_lt_add_one (by positivity : 0≤8*k*r/H)
  have hk3R : (3:ℝ)≤k := by change 3≤(kParam L:ℝ);exact_mod_cast hk3
  have hkPow : 1≤k^3*L^3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith : 1≤k)) (one_le_pow₀ (by linarith : 1≤L))
  have hs161 : (s:ℝ)≤161*k^3*L^3 := by rw [he] at hsHi;linarith
  have hsmall : 161*k^3*L^3≤L^6/1000 := by
    calc
      _ ≤ 161*(L/66)^3*L^3 := by
        gcongr
      _ ≤ _ := by nlinarith [show 0≤L^6 by positivity]
  obtain ⟨hExp,hExp'⟩ := large_exponential_comparisons hL
  have hsE : (s:ℝ)≤exp (L/8) := hs161.trans (hsmall.trans hExp)
  have hsS : s≤SParam L := (Nat.le_floor_iff (exp_pos _).le).mpr hsE
  have hHlo : exp (L/2)/L^7≤H/(8*k) := by
    have hDen : 160*k^3*L^3≤L^6 := by
      calc
        _ ≤ 160*(L/66)^3*L^3 := by gcongr
        _ ≤ _ := by nlinarith [show 0≤L^6 by positivity]
    have he' : H/(8*k)=(r:ℝ)/(160*k^3*L^3) := by
      unfold H HParam
      change ((r:ℝ)/(20*k^2*L^3))/(8*k)=_
      ring
    rw [he']
    calc
      _ = (exp (L/2)/L)/L^6 := by ring
      _ ≤ (r:ℝ)/L^6 := div_le_div_of_nonneg_right hrlo.le (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left hr.le (by positivity) hDen
  have hExpLo : exp (L/8)≤exp (L/2)/L^7 := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ exp (L/8)*exp (3*L/8) := mul_le_mul_of_nonneg_left hExp' (exp_pos _).le
      _ = _ := by rw [←exp_add];congr 1;ring
  have hsH := hsE.trans (hExpLo.trans hHlo)
  have hsP : 0<(s:ℝ) := by exact_mod_cast (show 0<s by omega)
  have hrow : 4*(s:ℝ)/H≤1/(2*k) := by
    have h := (le_div_iff₀ (by positivity : 0<8*k)).mp hsH
    apply (div_le_div_iff₀ hH (by positivity : 0<2*k)).mpr
    nlinarith
  have hcol : 4*(r:ℝ)/(H*s)≤1/(2*k) := by
    have h := (div_le_iff₀ hH).mp hslo
    apply (div_le_div_iff₀ (by positivity) (by positivity : 0<2*k)).mpr
    nlinarith
  exact ⟨hs1,hsS,hsH,hrow,hcol⟩



noncomputable def tauParam (L : ℝ) (r : ℕ) : ℝ := exp L/BParam L r
noncomputable def thetaParam (L : ℝ) (r : ℕ) : ℝ := ((kParam L-1:ℕ):ℝ)/((r-1:ℕ):ℝ)
noncomputable def MParam (L : ℝ) (r : ℕ) : ℝ :=
  min (exp ((kParam L:ℝ)*r*bParam L r/exp L)) (exp (2*sqrt ((kParam L:ℝ)*r*bParam L r/exp L)))
noncomputable def muParam (L : ℝ) (r : ℕ) : ℝ :=
  exp L*((r-1).choose (kParam L-1):ℝ)*(Nat.descFactorial (bParam L r) (kParam L):ℝ)/(exp L)^kParam L

theorem small_overlap_params {L : ℝ} (hL : 250≤L) {r : ℕ}
    (hrlo : exp (L/2)/L < (r:ℝ)) (hrhi : (r:ℝ)≤exp (L/2)) :
    tauParam L r≤2*exp L*L/r ∧
    thetaParam L r≤(kParam L:ℝ)/r ∧
    tauParam L r*thetaParam L r≤L^4 ∧
    tauParam L r*(thetaParam L r)^2*HParam L r≤1/10 ∧ MParam L r≤2 := by
  obtain ⟨hk3,_,hkhi,hkb,hbr,hB⟩ := parameters_legal hL hrlo hrhi
  let k : ℝ := kParam L
  let b : ℝ := bParam L r
  let B : ℝ := BParam L r
  let H := HParam L r
  let τ := tauParam L r
  let θ := thetaParam L r
  have hp : 0<L := by linarith
  have hN : 0<exp L := exp_pos _
  have hr : 0<(r:ℝ) := (div_pos (exp_pos _) hp).trans hrlo
  have hk : 0<k := by change 0<(kParam L:ℝ); exact_mod_cast (show 0<kParam L by omega)
  have hB' : (r:ℝ)/(2*L)≤B := hB
  have hBp : 0<B := (div_pos hr (by positivity)).trans_le hB'
  have hH : 0<H := by unfold H HParam; positivity
  have hτ0 : 0≤τ := by unfold τ tauParam; positivity
  have hτ : τ≤2*exp L*L/r := by
    calc
      τ = exp L/B := rfl
      _ ≤ exp L/((r:ℝ)/(2*L)) := div_le_div_of_nonneg_left hN.le (by positivity) hB'
      _ = _ := by field_simp [hr.ne',hp.ne']
  have hθ0 : 0≤θ := by unfold θ thetaParam; positivity
  have hkr : kParam L≤r := hkb.trans hbr
  have hθ : θ≤k/r := by
    unfold θ thetaParam
    rw [Nat.cast_sub (by omega : 1≤kParam L),Nat.cast_sub (by omega : 1≤r),Nat.cast_one]
    have hr1 : 0<(r:ℝ)-1 := by
      have hr2 : (2:ℝ)≤r := by exact_mod_cast (show 2≤r by omega)
      linarith
    have hkrR : k≤(r:ℝ) := by change (kParam L:ℝ)≤r;exact_mod_cast hkr
    apply (div_le_div_iff₀ hr1 hr).mpr
    change ((k:ℝ)-1)*r≤k*((r:ℝ)-1)
    linarith
  have hrSq : exp L≤(r:ℝ)^2*L^2 := by
    have hr' := (div_lt_iff₀ hp).mp hrlo
    have hs := pow_le_pow_left₀ (exp_pos _).le hr'.le 2
    rw [←exp_natCast_mul] at hs
    norm_num at hs
    rw [show (2:ℝ)*(L/2)=L by ring] at hs
    convert hs using 1 ; ring
  have hrDiv : exp L/(r:ℝ)^2≤L^2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hprod : τ*θ≤L^4 := by
    calc
      _ ≤ (2*exp L*L/r)*(k/r) := mul_le_mul hτ hθ hθ0 (by positivity)
      _ = 2*k*L*(exp L/(r:ℝ)^2) := by ring
      _ ≤ 2*k*L*L^2 := mul_le_mul_of_nonneg_left hrDiv (by positivity)
      _ ≤ _ := by
        have hK : 2*k≤L := by linarith
        calc
          2*k*L*L^2 ≤ L*L*L^2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK hp.le) (by positivity)
          _ = _ := by ring
  have hquad : τ*θ^2*H≤1/10 := by
    calc
      _ ≤ (2*exp L*L/r)*(k/r)^2*H :=
        mul_le_mul_of_nonneg_right (mul_le_mul hτ (pow_le_pow_left₀ hθ0 hθ _) (by positivity) (by positivity)) hH.le
      _ = exp L/(10*(r:ℝ)^2*L^2) := by
        unfold H HParam
        change (2*exp L*L/r)*(k/r)^2*((r:ℝ)/(20*k^2*L^3))=_
        field_simp [hr.ne',hk.ne',hp.ne']
        ; ring
      _ ≤ _ := by
        apply (div_le_iff₀ (by positivity)).mpr
        linarith [hrSq]
  have hb : b≤(r:ℝ)/L := Nat.floor_le (by positivity)
  have hrr : (r:ℝ)^2≤exp L := by
    have h := pow_le_pow_left₀ hr.le hrhi 2
    rw [←exp_natCast_mul] at h
    norm_num at h
    rwa [show (2:ℝ)*(L/2)=L by ring] at h
  have hM : MParam L r≤2 := by
    unfold MParam
    apply (min_le_left _ _).trans
    have h₁ : k*r*b/exp L≤k/L := by
      apply (div_le_div_iff₀ hN hp).mpr
      calc
        k*r*b*L ≤ k*r*((r:ℝ)/L)*L := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by positivity)) hp.le
        _ = k*(r:ℝ)^2 := by field_simp [hp.ne']
        _ ≤ k*exp L := mul_le_mul_of_nonneg_left hrr hk.le
    have h₂ : k/L≤log 2 := by
      have hK : k≤L/66 := hkhi
      apply (div_le_iff₀ hp).mpr
      have hlog : (1/66:ℝ)≤log 2 := by linarith [log_two_gt_d9]
      linarith [mul_le_mul_of_nonneg_right hlog hp.le]
    rw [←exp_log (by norm_num : (0:ℝ)<2)]
    exact exp_le_exp.mpr (h₁.trans h₂)
  exact ⟨hτ,hθ,hprod,hquad,hM⟩

/-- Exact elementary lower bound on binomial coefficients, as used for μ.
It also follows by reversing the proven sampling-without-replacement bound. -/
theorem choose_ge_ratio_pow {r k : ℕ} (hk : 0<k) (hkr : k≤r) :
    ((r:ℝ)/k)^k≤(r.choose k:ℝ) := by
  have hr : 0<(r:ℝ) := by exact_mod_cast (hk.trans_le hkr)
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  have hc : 0<(r.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkr
  have H := choose_ratio_le_power (t:=k) (N:=r) (m:=k) (hk.trans_le hkr) hkr hkr
  rw [Nat.choose_self,Nat.cast_one,div_pow] at H
  have hmul := (div_le_div_iff₀ hc (pow_pos hr k)).mp H
  rw [one_mul] at hmul
  rw [div_pow]
  exact (div_le_iff₀ (pow_pos hkR k)).mpr (by simpa [mul_comm] using hmul)

theorem marked_choose_lower {r k : ℕ} (hk : 0<k) (hkr : k≤r) :
    (k:ℝ)/r*((r:ℝ)/k)^k≤((r-1).choose (k-1):ℝ) := by
  have h := Nat.add_one_mul_choose_eq (r-1) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1≤r),Nat.sub_add_cancel (by omega : 1≤k)] at h
  have he : (r:ℝ)*((r-1).choose (k-1):ℝ)=(r.choose k:ℝ)*(k:ℝ) := by exact_mod_cast h
  have hr : 0<(r:ℝ) := by exact_mod_cast (hk.trans_le hkr)
  have hkR : 0<(k:ℝ) := by exact_mod_cast hk
  calc
    _ ≤ (k:ℝ)/r*(r.choose k:ℝ) := mul_le_mul_of_nonneg_left (choose_ge_ratio_pow hk hkr) (by positivity)
    _ = _ := by field_simp [hr.ne']; nlinarith



/-- The actual marked mean in the two-factor finite parameter regime
has the stated power of N to spare. -/
theorem mu_parameter_bound {L : ℝ} (hL : 250≤L) {r : ℕ}
    (hrlo : exp (L/2)/L < (r:ℝ)) (hrhi : (r:ℝ)≤exp (L/2)) :
    exp (L/6)≤muParam L r := by
  obtain ⟨hk3,_,hkhi,hkb,hbr,hB⟩ := parameters_legal hL hrlo hrhi
  let k := kParam L
  let b := bParam L r
  let B := BParam L r
  let N := exp L
  have hp : 0<L := by linarith
  have hN : 0<N := exp_pos _
  have hr : 0<(r:ℝ) := (div_pos (exp_pos _) hp).trans hrlo
  have hk : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hkr : k≤r := hkb.trans hbr
  have hB' : (r:ℝ)/(2*L)≤(B:ℝ) := hB
  have hBp : 0<(B:ℝ) := (div_pos hr (by positivity)).trans_le hB'
  have hmean : N*(k:ℝ)/r*((r:ℝ)*B/(k*N))^k≤muParam L r := by
    have hchoose := marked_choose_lower (show 0<k by omega) hkr
    have hfact : (B:ℝ)^k≤(Nat.descFactorial b k:ℝ) := by
      have he : B=b+1-k := by unfold B BParam b k;omega
      rw [he]
      exact_mod_cast Nat.pow_sub_le_descFactorial b k
    calc
      _ = N*(((k:ℝ)/r)*((r:ℝ)/k)^k)*(B:ℝ)^k/N^k := by
        rw [div_pow,mul_pow,div_pow]
        ring
      _ ≤ N*((r-1).choose (k-1):ℝ)*(Nat.descFactorial b k:ℝ)/N^k := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hchoose hN.le) hfact (by positivity) (by positivity)
      _ = _ := rfl
  have hsqrt : exp (L/2)*exp (L/2)=N := by rw [←exp_add];unfold N;congr 1;ring
  have hfront : exp (L/2)≤N*(k:ℝ)/r := by
    apply (le_div_iff₀ hr).mpr
    calc
      _ ≤ exp (L/2)*exp (L/2) := mul_le_mul_of_nonneg_left hrhi (exp_pos _).le
      _ = N := hsqrt
      _ ≤ _ := by
        have hk1 : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hk1 hN.le
  have hrSq : N≤(r:ℝ)^2*L^2 := by
    have h := (div_lt_iff₀ hp).mp hrlo
    have hh := pow_le_pow_left₀ (exp_pos _).le h.le 2
    rw [←exp_natCast_mul] at hh
    norm_num at hh
    rw [show (2:ℝ)*(L/2)=L by ring] at hh
    convert hh using 1 ; ring
  have hratio : 1/(2*(k:ℝ)*L^3)≤(r:ℝ)*B/(k*N) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hNlo : N≤2*(r:ℝ)*B*L^3 := by
      have h' := (div_le_iff₀ (by positivity : 0<2*L)).mp hB'
      calc
        _ ≤ (r:ℝ)^2*L^2 := hrSq
        _ ≤ (B*(2*L))*r*L^2 := by
          rw [pow_two (r:ℝ)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h' hr.le) (by positivity)
        _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_left hNlo hk.le]
  have h2k : 2*(k:ℝ)≤L := by linarith
  have hlog : 0<log L := log_pos (by linarith)
  have hlogbase : log (2*(k:ℝ)*L^3)≤4*log L := by
    have hle : 2*(k:ℝ)*L^3≤L^4 := by
      calc
        _ ≤ L*L^3 := mul_le_mul_of_nonneg_right h2k (by positivity)
        _ = _ := by ring
    have hl := log_le_log (by positivity : 0<2*(k:ℝ)*L^3) hle
    rwa [log_pow] at hl
  have hkExact : (k:ℝ)≤L/(12*log L) := Nat.floor_le (by positivity)
  have hExp : -(k:ℝ)*log (2*(k:ℝ)*L^3) ≥ -L/3 := by
    have h := (le_div_iff₀ (by positivity : 0<12*log L)).mp hkExact
    nlinarith [mul_le_mul_of_nonneg_left hlogbase hk.le]
  have hpw : exp (-L/3)≤(1/(2*(k:ℝ)*L^3))^k := by
    calc
      _ ≤ exp (-(k:ℝ)*log (2*(k:ℝ)*L^3)) := exp_le_exp.mpr hExp
      _ = _ := by
        rw [neg_mul,exp_neg,exp_natCast_mul,exp_log (by positivity)]
        rw [one_div, inv_pow]
  calc
    exp (L/6)=exp (L/2)*exp (-L/3) := by rw [←exp_add];congr 1;ring
    _ ≤ (N*(k:ℝ)/r)*((r:ℝ)*B/(k*N))^k :=
      mul_le_mul hfront (hpw.trans (pow_le_pow_left₀ (by positivity) hratio _)) (exp_pos _).le (by positivity)
    _ ≤ _ := hmean

noncomputable def momentCParam (L : ℝ) (r : ℕ) : ℝ :=
  exp (tauParam L r*(thetaParam L r)^2*HParam L r)*
    (1+(r:ℝ)/exp L*(2*tauParam L r*thetaParam L r+(tauParam L r)^2*(thetaParam L r)^2))+
      ((SParam L:ℝ)+1)*MParam L r/muParam L r

/-- Exact substitution into the manuscript's moment constant (D=1, R=N). -/
theorem momentC_parameter_bound {L : ℝ} (hL : 250≤L) {r : ℕ}
    (hrlo : exp (L/2)/L < (r:ℝ)) (hrhi : (r:ℝ)≤exp (L/2)) :
    momentCParam L r<6/5 := by
  obtain ⟨_,_,ht,hH,hM⟩ := small_overlap_params hL hrlo hrhi
  have hmu := mu_parameter_bound hL hrlo hrhi
  have hp : 0<L := by linarith
  have hτθ : 0≤tauParam L r*thetaParam L r := by unfold tauParam thetaParam; positivity
  have hL4 : 1≤L^4 := one_le_pow₀ (by linarith)
  have hprod : 2*tauParam L r*thetaParam L r+(tauParam L r)^2*(thetaParam L r)^2≤6*L^8 := by
    have hsq := pow_le_pow_left₀ hτθ ht 2
    have hh : (L^4)^2=L^8 := by ring
    have hsq' : L^4≤L^8 := by rw [←hh]; exact le_self_pow₀ hL4 (by decide)
    nlinarith
  have hfrac : (r:ℝ)/exp L≤1/exp (L/2) := by
    apply (div_le_div_iff₀ (exp_pos _) (exp_pos _)).mpr
    calc
      _ ≤ exp (L/2)*exp (L/2) := mul_le_mul_of_nonneg_right hrhi (exp_pos _).le
      _ = _ := by rw [←exp_add];ring_nf
  have hrow : (r:ℝ)/exp L*(2*tauParam L r*thetaParam L r+(tauParam L r)^2*(thetaParam L r)^2)≤6*L^8/exp (L/2) := by
    calc
      _ ≤ (1/exp (L/2))*(6*L^8) := mul_le_mul hfrac hprod (by
        nlinarith [sq_nonneg (tauParam L r*thetaParam L r)]) (by positivity)
      _ = _ := by ring
  have hs : (SParam L:ℝ)+1≤2*exp (L/8) := by
    have h := Nat.floor_le (exp_pos (L/8)).le
    have he : 1≤exp (L/8) := one_le_exp (by positivity)
    unfold SParam
    linarith
  have hmuPos : 0<muParam L r := (exp_pos _).trans_le hmu
  have hM0 : 0≤MParam L r := by unfold MParam;positivity
  have hdiag : ((SParam L:ℝ)+1)*MParam L r/muParam L r≤4*exp (-L/24) := by
    calc
      _ ≤ (2*exp (L/8)*2)/muParam L r := div_le_div_of_nonneg_right (mul_le_mul hs hM hM0 (by positivity)) hmuPos.le
      _ ≤ (2*exp (L/8)*2)/exp (L/6) := div_le_div_of_nonneg_left (by positivity) (exp_pos _) hmu
      _ = _ := by
        have he : exp (L/8)/exp (L/6)=exp (-L/24) := by rw [←exp_sub];congr 1;ring
        calc
          _ = 4*(exp (L/8)/exp (L/6)) := by ring
          _ = _ := by rw [he]
  unfold momentCParam
  refine (add_le_add ?_ hdiag).trans_lt (moment_C_numeric hL)
  exact mul_le_mul (exp_le_exp.mpr hH) (by linarith) (by
    have hh : 0≤(r:ℝ)/exp L := by positivity
    have hh' : 0≤2*tauParam L r*thetaParam L r+(tauParam L r)^2*(thetaParam L r)^2 := by
      nlinarith [sq_nonneg (tauParam L r*thetaParam L r)]
    linarith [mul_nonneg hh hh']) (exp_pos _).le

/-- §8 greedy cost and finishing arithmetic. These scalar conclusions
consume the actual verified branch estimates when assembled separately. -/
theorem cost_ratio_and_finish {L : ℝ} (hL : 250≤L) {r : ℕ}
    (hrlo : exp (L/2)/L < (r:ℝ)) (hrhi : (r:ℝ)≤exp (L/2)) :
    2/(kParam L:ℝ)+5/L≤33*log L/L ∧
    33*exp (L/2)*log L/L+1+exp (L/2)/L<50*exp (L/2)*log L/L := by
  obtain ⟨hk3,hklo,_,_,_,_⟩ := parameters_legal hL hrlo hrhi
  have hk : 0<(kParam L:ℝ) := by exact_mod_cast (show 0<kParam L by omega)
  have hp : 0<L := by linarith
  have hlog : 0<log L := log_pos (by linarith)
  have hloglo := (large_log_bounds hL).1
  have hratio : 2/(kParam L:ℝ)≤32*log L/L := by
    apply (div_le_div_iff₀ hk hp).mpr
    have h := (div_le_iff₀ (by positivity : 0<16*log L)).mp hklo
    nlinarith
  constructor
  · have h5 : 5/L≤log L/L := div_le_div_of_nonneg_right (by linarith) hp.le
    calc
      _ ≤ 32*log L/L + log L/L := add_le_add hratio h5
      _ = _ := by ring
  · have hE : 1≤exp (L/2)/L := by
      apply (le_div_iff₀ hp).mpr
      have he := (large_exponential_comparisons hL).2.trans (exp_le_exp.mpr (by linarith : 3*L/8≤L/2))
      have h := le_self_pow₀ (by linarith : 1≤L) (by decide : 7≠0)
      linarith
    have hh : 2*(exp (L/2)/L)<17*(exp (L/2)/L)*log L := by
      have h : (2:ℝ)<17*log L := by linarith
      nlinarith [mul_lt_mul_of_pos_left h (div_pos (exp_pos (L/2)) hp)]
    calc
      _ = 33*(exp (L/2)/L)*log L + (1+exp (L/2)/L) := by ring
      _ ≤ 33*(exp (L/2)/L)*log L + 2*(exp (L/2)/L) := add_le_add_right (show 1+exp (L/2)/L ≤ 2*(exp (L/2)/L) by nlinarith) _
      _ < 33*(exp (L/2)/L)*log L + 17*(exp (L/2)/L)*log L := add_lt_add_right hh _
      _ = _ := by ring


end FiniteFifty
end SharpSparseBases

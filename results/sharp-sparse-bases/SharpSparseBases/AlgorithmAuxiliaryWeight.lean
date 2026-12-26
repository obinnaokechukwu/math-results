module
public import SharpSparseBases.SparseBoxConsequences
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Integer auxiliary weight and sizes-only cutoff in the source
deterministic construction. -/
@[expose] public section
namespace SharpSparseBases.Algorithm
open Real Filter Topology

/-- Actual integer arithmetic, including the floor of a positive rational
logarithm whenever the quotient is at least one. -/
def auxiliaryWeight (h N m : ℕ) : ℕ :=
  max 1 (Nat.log 2 (N*(Nat.log 2 N)^h/m^h))

theorem auxiliaryWeight_power_comparisons (h N m : ℕ)
    (hm : 0<m) (hq : 1≤N*(Nat.log 2 N)^h/m^h) :
    let a:=N*(Nat.log 2 N)^h
    let b:=m^h
    let q:=Nat.log 2 (a/b)
    2^q*b≤a ∧ a<2^(q+1)*b := by
  intro a b q
  have hb : 0<b:=pow_pos hm _
  change 1≤a/b at hq
  have hdiv : a/b≠0:=by exact Nat.ne_of_gt (show 0<a/b by omega)
  have hl:=Nat.pow_log_le_self 2 hdiv
  have hu:=Nat.lt_pow_succ_log_self (b:=2) (by decide) (a/b)
  exact ⟨(Nat.le_div_iff_mul_le hb).mp hl,(Nat.div_lt_iff_lt_mul hb).mp hu⟩

/-- The sizes-only individual-representative branch eventually does not occur
in the actual sparse source regime. -/
theorem sizes_only_cutoff_eventually_absent {h : ℕ} (hh : 2≤h) (N m : ℕ→ℕ)
    (H : LowerCountingRange h (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    ∀ᶠ n in atTop,N n≤(m n)^(2*h) := by
  have ht:=log_m_div_L h hh (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)
    H.N_atTop H.m_pos H.P_pos H.P_small H.J_small
  have hc : 1/((2*h:ℕ):ℝ)<1/(h:ℝ) := by
    push_cast
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith [show (0:ℝ)<h by positivity])
  filter_upwards [ht.eventually (lt_mem_nhds hc),H.N_atTop.eventually_gt_atTop 1,H.m_pos] with n hlog hn hm
  have hL:=Real.log_pos hn
  have hmul:Real.log (N n:ℝ)<((2*h:ℕ):ℝ)*Real.log (m n:ℝ) := by
    have hquot:= (lt_div_iff₀ hL).mp hlog
    have hpos:0<((2*h:ℕ):ℝ):=by positivity
    have h':=mul_lt_mul_of_pos_left hquot hpos
    rw [←mul_assoc,mul_one_div_cancel hpos.ne'] at h'
    simpa using h'
  have hpow : Real.log (N n:ℝ)<Real.log ((m n:ℝ)^(2*h)) := by rw [Real.log_pow]; exact hmul
  have hp:=Real.log_lt_log_iff (by linarith : 0<(N n:ℝ)) (pow_pos hm (2*h))
  exact_mod_cast (hp.mp hpow).le

/-- Exact elementary bounds for the integer binary logarithm of N. -/
theorem integer_log_bounds {N : ℕ} (hN : 2≤N) :
    let l:=Nat.log 2 N
    0<(l:ℝ) ∧ (l:ℝ)*log 2≤log (N:ℝ) ∧ log (N:ℝ)<((l:ℝ)+1)*log 2 := by
  intro l
  have hl:0<l:=Nat.log_pos (by decide) hN
  have hn:0<N:=by omega
  have hlow:((2:ℝ)^l)≤(N:ℝ):=by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have hu:(N:ℝ)<(2:ℝ)^(l+1):=by exact_mod_cast Nat.lt_pow_succ_log_self (b:=2) (by decide) N
  have hlow' := Real.log_le_log (by positivity) hlow
  have hu' := Real.log_lt_log (by positivity : 0<(N:ℝ)) hu
  rw [Real.log_pow] at hlow' hu'
  push_cast at hu'
  exact ⟨by exact_mod_cast hl,hlow',hu'⟩

/-- The rounding discrepancy between the natural binary logarithm and the
real J with the same integer l is strictly less than one. -/
theorem integer_auxiliary_floor {h N m : ℕ} (hN : 2≤N) (hm : 0<m)
    (hq : 1≤N*(Nat.log 2 N)^h/m^h) :
    let l:=Nat.log 2 N
    let q:=Nat.log 2 (N*l^h/m^h)
    (q:ℝ)*log 2≤log ((N:ℝ)*(l:ℝ)^h/(m:ℝ)^h) ∧
      log ((N:ℝ)*(l:ℝ)^h/(m:ℝ)^h)<((q:ℝ)+1)*log 2 := by
  intro l q
  have hl:= (integer_log_bounds hN).1
  obtain ⟨ha,hb⟩:=auxiliaryWeight_power_comparisons h N m hm hq
  have hm' : 0<(m:ℝ)^h:=by positivity
  have h1 : (2:ℝ)^q≤(N:ℝ)*(l:ℝ)^h/(m:ℝ)^h := by
    apply (le_div_iff₀ hm').mpr
    exact_mod_cast ha
  have h2 : (N:ℝ)*(l:ℝ)^h/(m:ℝ)^h<(2:ℝ)^(q+1) := by
    apply (div_lt_iff₀ hm').mpr
    exact_mod_cast hb
  have hlow:=Real.log_le_log (by positivity) h1
  have hu:=Real.log_lt_log (by positivity : 0<(N:ℝ)*(l:ℝ)^h/(m:ℝ)^h) h2
  rw [Real.log_pow] at hlow hu
  push_cast at hu
  exact ⟨hlow,hu⟩

/-- Uniform bounded error between log l and log log N, with an explicit
absolute constant independent of N. -/
theorem integer_log_log_bound {N : ℕ} (hN : 2≤N) :
    let l:=Nat.log 2 N
    |log (l:ℝ)-log (log (N:ℝ))|≤|log (log 2)|+log 2 := by
  intro l
  obtain ⟨hl,ha,hb⟩:=integer_log_bounds hN
  have h2:0<log 2:=Real.log_pos (by norm_num)
  have hL:0<log (N:ℝ):=Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hl1:1≤(l:ℝ):=by exact_mod_cast (show 1≤l from Nat.log_pos (by decide) hN)
  have hupper:log (N:ℝ)<(l:ℝ)*(2*log 2) := by
    calc
      _ < ((l:ℝ)+1)*log 2 := hb
      _ ≤ _ := by nlinarith
  have hlog1:=Real.log_le_log (mul_pos hl h2) ha
  have hlog2:=Real.log_lt_log hL hupper
  rw [Real.log_mul hl.ne' h2.ne'] at hlog1
  rw [Real.log_mul hl.ne' (by positivity),Real.log_mul (by norm_num : (2:ℝ)≠0) h2.ne'] at hlog2
  apply abs_le.mpr
  constructor <;> linarith [le_abs_self (log (log 2)),neg_abs_le (log (log 2))]

/-- Exact bounded error for the actual prescribed integer weight. -/
theorem auxiliaryWeight_error {h : ℕ} (hh : 2≤h) (N m : ℕ→ℕ)
    (H : LowerCountingRange h (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    let C:ℝ:=(h:ℝ)*(|log (log 2)|+log 2)+log 2
    ∀ᶠ n in atTop,
      |(auxiliaryWeight h (N n) (m n):ℝ)*log 2-lowerJ h (N n) (m n) 1|≤C := by
  intro C
  let E : ℝ := (h:ℝ)*(|log (log 2)|+log 2)
  have h2:0<log 2:=Real.log_pos (by norm_num)
  have hE:0≤E:=by unfold E; positivity
  filter_upwards [H.N_atTop.eventually_ge_atTop 2,H.m_pos,H.J_atTop.eventually_ge_atTop (E+log 2)] with n hN hm hJ
  let l:=Nat.log 2 (N n)
  let A:=N n*l^h
  let B:=(m n)^h
  let J:=lowerJ h (N n) (m n) 1
  let Jl:=log ((N n:ℝ)*(l:ℝ)^h/(m n:ℝ)^h)
  have hNn : 2≤N n:=by exact_mod_cast hN
  have hl : 0<(l:ℝ):=(integer_log_bounds hNn).1
  have hL : 0<log (N n:ℝ):=Real.log_pos (by linarith)
  have hn : 0<(N n:ℝ):=by linarith
  have hB : 0<B:=by unfold B; exact pow_pos (by exact_mod_cast hm) _
  have hdiff:Jl-J=(h:ℝ)*(log (l:ℝ)-log (log (N n:ℝ))) := by
    unfold Jl J
    rw [lowerJ_log_identity h (by linarith) hm (by norm_num),Real.log_one,
      Real.log_div (by positivity) (by positivity),Real.log_mul hn.ne' (by positivity),
      Real.log_pow,Real.log_pow]
    ring
  have herr:|Jl-J|≤E := by
    rw [hdiff,abs_mul,abs_of_nonneg (Nat.cast_nonneg h)]
    exact mul_le_mul_of_nonneg_left (integer_log_log_bound hNn) (Nat.cast_nonneg h)
  have hjl : log 2≤Jl := by
    have he: -E≤Jl-J := (abs_le.mp herr).1
    change E+log 2≤J at hJ
    linarith
  have hraw : (2:ℝ)≤(N n:ℝ)*(l:ℝ)^h/(m n:ℝ)^h :=
    (Real.log_le_log_iff (by norm_num) (by positivity)).mp hjl
  have hdiv : 2≤A/B := by
    apply (Nat.le_div_iff_mul_le hB).mpr
    have hh := (le_div_iff₀ (show 0<(m n:ℝ)^h by positivity)).mp hraw
    exact_mod_cast hh
  let q:=Nat.log 2 (A/B)
  have hq : 1≤q:=Nat.log_pos (by decide) hdiv
  have hq' : 1≤N n*(Nat.log 2 (N n))^h/(m n)^h:=by
    change 1≤A/B
    omega
  obtain ⟨hlo,hhi⟩:=integer_auxiliary_floor hNn (by exact_mod_cast hm) hq'
  change (q:ℝ)*log 2≤Jl at hlo
  change Jl<((q:ℝ)+1)*log 2 at hhi
  have hW:auxiliaryWeight h (N n) (m n)=q:=max_eq_right hq
  rw [hW]
  change |(q:ℝ)*log 2-J|≤E+log 2
  have hbounds:=abs_le.mp herr
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Actual executable weight diverges, and its ratio to the source J
has the exact positive limit 1/log 2. -/
theorem auxiliaryWeight_limits {h : ℕ} (hh : 2≤h) (N m : ℕ→ℕ)
    (H : LowerCountingRange h (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    let J:=fun n=>lowerJ h (N n) (m n) 1
    let W:=fun n=>(auxiliaryWeight h (N n) (m n):ℝ)
    Tendsto W atTop atTop ∧ Tendsto (fun n=>W n/J n) atTop (𝓝 (1/log 2)) ∧
      Tendsto (fun n=>log (W n)/J n) atTop (𝓝 0) := by
  intro J W
  let C:ℝ:=(h:ℝ)*(|log (log 2)|+log 2)+log 2
  have hC:0≤C:=by unfold C; positivity
  have h2:0<log 2:=Real.log_pos (by norm_num)
  have hJ : Tendsto J atTop atTop:=H.J_atTop
  have he:=auxiliaryWeight_error hh N m H
  have hW : Tendsto W atTop atTop := by
    have hlim := (tendsto_atTop_add_const_right _ (-C) hJ).const_mul_atTop (inv_pos.mpr h2)
    have hlim' : Tendsto (fun n=>(J n-C)/log 2) atTop atTop := by
      simpa [sub_eq_add_neg,div_eq_mul_inv,mul_comm] using hlim
    apply tendsto_atTop_mono' _ ?_ hlim'
    filter_upwards [he] with n hn
    have hh:|W n*log 2-J n|≤C:=hn
    have hp: J n-C≤W n*log 2:=by linarith [(abs_le.mp hh).1]
    exact (div_le_iff₀ h2).mpr (by linarith)
  have hzero : Tendsto (fun n=>(W n*log 2-J n)/J n) atTop (𝓝 0) := by
    have hupper:=tendsto_const_nhds (x:=C) |>.div_atTop hJ
    have hlower:=tendsto_const_nhds (x:= -C) |>.div_atTop hJ
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    · filter_upwards [he,hJ.eventually_gt_atTop 0] with n hn hj
      exact div_le_div_of_nonneg_right (abs_le.mp (show |W n*log 2-J n|≤C from hn)).1 hj.le
    · filter_upwards [he,hJ.eventually_gt_atTop 0] with n hn hj
      exact div_le_div_of_nonneg_right (abs_le.mp (show |W n*log 2-J n|≤C from hn)).2 hj.le
  have hratio : Tendsto (fun n=>W n/J n) atTop (𝓝 (1/log 2)) := by
    have ht := ((tendsto_const_nhds (x:=(1:ℝ))).add hzero).div_const (log 2)
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [hJ.eventually_gt_atTop 0] with n hj
    field_simp [hj.ne',h2.ne']
    ring
  have hsmall : Tendsto (fun n=>log (W n)/W n) atTop (𝓝 0) := by
    exact (show Tendsto (fun x:ℝ=>log x/x) atTop (𝓝 0) by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hW
  have hprod := hsmall.mul hratio
  simp only [zero_mul] at hprod
  refine ⟨hW,hratio,?_⟩
  apply hprod.congr'
  filter_upwards [hW.eventually_gt_atTop 0] with n hn
  field_simp [hn.ne']

/-- The same actual integer weight on every nonrow axis lies in the
weighted source regime, and changes the main price by a ratio tending to one. -/
theorem auxiliaryWeight_range {h : ℕ} (hh : 2≤h) (N m : ℕ→ℕ)
    (H : LowerCountingRange h (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    let W:=fun n=>(auxiliaryWeight h (N n) (m n):ℝ)
    let P:=fun n=>W n^(h-1)
    LowerCountingRange h (fun n=>(N n:ℝ)) (fun n=>(m n:ℝ)) P ∧
      Tendsto (fun n=>lowerJ h (N n) (m n) (P n)/lowerJ h (N n) (m n) 1) atTop (𝓝 1) ∧
      Tendsto (fun n=>log (W n)/sparseU h (N n) (m n)) atTop (𝓝 0) := by
  intro W P
  let J:=fun n=>lowerJ h (N n) (m n) 1
  have hJ:Tendsto J atTop atTop:=H.J_atTop
  obtain ⟨hW,_,hsmall⟩:=auxiliaryWeight_limits hh N m H
  have hsmall' : Tendsto (fun n=>log (W n)/J n) atTop (𝓝 0):=hsmall
  have hw : ∀ n,1≤W n:=by
    intro n
    unfold W auxiliaryWeight
    exact_mod_cast le_max_left 1 (Nat.log 2 (N n*(Nat.log 2 (N n))^h/(m n)^h))
  have hp : ∀ n,0<P n:=fun n=>pow_pos (zero_lt_one.trans_le (hw n)) _
  have hPj : Tendsto (fun n=>log (P n)/J n) atTop (𝓝 0) := by
    have ht:=hsmall'.const_mul ((h-1:ℕ):ℝ)
    simp only [mul_zero] at ht
    apply ht.congr
    intro n
    unfold P
    rw [Real.log_pow,mul_div_assoc]
  have hPsmall : Tendsto (fun n=>log (P n)/log (N n:ℝ)) atTop (𝓝 0) := by
    have ht:=hPj.mul H.J_small
    simp only [zero_mul] at ht
    apply ht.congr'
    filter_upwards [hJ.eventually_gt_atTop 0] with n hn
    change log (P n)/J n*(J n/log (N n:ℝ))=_
    field_simp [hn.ne']
  have he : ∀ᶠ n in atTop,lowerJ h (N n) (m n) (P n)=J n+log (P n) := by
    filter_upwards [H.N_atTop.eventually_gt_atTop 1,H.m_pos] with n hn hm
    unfold J
    rw [lowerJ_log_identity h hn hm (hp n),lowerJ_log_identity h hn hm (by norm_num),Real.log_one]
    ring
  have hJtop : Tendsto (fun n=>lowerJ h (N n) (m n) (P n)) atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ hJ
    filter_upwards [he] with n hn
    rw [hn]
    exact le_add_of_nonneg_right (Real.log_nonneg (one_le_pow₀ (hw n)))
  have hJsmall : Tendsto (fun n=>lowerJ h (N n) (m n) (P n)/log (N n:ℝ)) atTop (𝓝 0) := by
    have ht:=H.J_small.add hPsmall
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [he] with n hn
    rw [hn,add_div]
  have hratio : Tendsto (fun n=>lowerJ h (N n) (m n) (P n)/J n) atTop (𝓝 1) := by
    have ht:= (tendsto_const_nhds (x:=(1:ℝ))).add hPj
    simp only [add_zero] at ht
    apply ht.congr'
    filter_upwards [he,hJ.eventually_gt_atTop 0] with n hn hj
    rw [hn,add_div,div_self hj.ne']
  have hu : Tendsto (fun n=>log (W n)/sparseU h (N n) (m n)) atTop (𝓝 0) := by
    have ht:=hsmall'.const_mul (h:ℝ)
    simp only [mul_zero] at ht
    apply ht.congr'
    filter_upwards [H.N_atTop.eventually_gt_atTop 1,H.m_pos,hJ.eventually_gt_atTop 0] with n hn hm hj
    have hj':J n=(h:ℝ)*sparseU h (N n) (m n):=lowerJ_eq_h_sparseU hh hn hm
    rw [hj']
    have hhn:0<(h:ℝ):=by positivity
    have hu':0<sparseU h (N n) (m n):=by rw [hj'] at hj; exact pos_of_mul_pos_right hj hhn.le
    field_simp [hhn.ne',hu'.ne']
  exact ⟨⟨H.N_atTop,H.m_pos,Eventually.of_forall hp,hPsmall,hJtop,hJsmall⟩,hratio,hu⟩

end SharpSparseBases.Algorithm




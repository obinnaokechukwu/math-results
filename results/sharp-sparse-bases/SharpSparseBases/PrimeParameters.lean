module
public import SharpSparseBases.ThinBases
public import SharpSparseBases.CountingAsymptotics
public import SharpSparseBases.PrimeCounts

/-! Exact upper-regime parameters for the integer consumers.
All limits concern the manuscript's actual m,u,N and the prime cutoff. -/
@[expose] public section
open Filter Topology Real
namespace SharpSparseBases

noncomputable def primeSparseU (h N m : ℕ) : ℝ :=
  log (rootScale h N*log N/(m:ℝ))

noncomputable def sparseScale (h N m : ℕ) : ℝ :=
  ((h:ℝ)^2/(h-1:ℕ))*(m:ℝ)*primeSparseU h N m/log N

/-- The thin-envelope padding uses the literal ceiling of the maximum. -/
noncomputable def thinPadding (h : ℕ) (f : ℕ→ℝ) (N : ℕ) : ℕ :=
  ⌈max (f N) (rootScale h N)⌉₊

theorem thinPadding_lower (h : ℕ) (f : ℕ→ℝ) (N : ℕ) :
    f N≤(thinPadding h f N:ℝ) ∧ rootScale h N≤(thinPadding h f N:ℝ) :=
  ⟨(le_max_left _ _).trans (Nat.le_ceil _),(le_max_right _ _).trans (Nat.le_ceil _)⟩

theorem thinPadding_ratio_zero {h : ℕ} (hh : 0<h) (f : ℕ→ℝ)
    (hf : EnvelopeLittleO f (fun N ↦ rootScale h N*log N)) :
    Tendsto (fun N : ℕ ↦ (thinPadding h f N:ℝ)/(rootScale h N*log N)) atTop (𝓝 0) := by
  have hR := rootScale_tendsto hh
  have hL : Tendsto (fun N : ℕ ↦ log (N:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hR.eventually_ge_atTop 1,hL.eventually_ge_atTop 1] with N hRN hLN
    exact ha.trans_le (div_nonneg (Nat.cast_nonneg _) (by positivity))
  · intro ε hε
    let δ := ε/4
    have hδ : 0<δ := by positivity
    filter_upwards [hf δ hδ,hR.eventually_ge_atTop (max 1 (1/δ)),
      hL.eventually_ge_atTop (max 1 (1/δ))] with N hfN hr hl
    have hr1 : 1≤rootScale h N := (le_max_left _ _).trans hr
    have hl1 : 1≤log (N:ℝ) := (le_max_left _ _).trans hl
    have hr' : 1≤δ*rootScale h N := by
      have hh := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hr)
      nlinarith
    have hl' : 1≤δ*log (N:ℝ) := by
      have hh := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans hl)
      nlinarith
    have h2 : rootScale h N≤δ*(rootScale h N*log N) := by
      nlinarith [mul_le_mul_of_nonneg_left hl' (show 0≤rootScale h N by linarith)]
    have h3 : 1≤δ*(rootScale h N*log N) := by
      have hh := mul_le_mul_of_nonneg_left hl1 (show 0≤δ*rootScale h N by positivity)
      nlinarith
    have hmax : max (f N) (rootScale h N)≤δ*(rootScale h N*log N) := max_le hfN h2
    have hc := Nat.ceil_lt_add_one (show 0≤max (f N) (rootScale h N) from
      hr1.trans' zero_le_one |>.trans (le_max_right _ _))
    have hprod : 0<rootScale h N*log N := by positivity
    apply (div_lt_iff₀ hprod).mpr
    unfold thinPadding
    have hstrict : 2*δ*(rootScale h N*log N)<ε*(rootScale h N*log N) := by
      dsimp [δ]
      exact mul_lt_mul_of_pos_right (by linarith) hprod
    linarith

theorem thinPadding_half {h : ℕ} (hh : 2≤h) (f : ℕ→ℝ)
    (hf : EnvelopeLittleO f (fun N ↦ rootScale h N*log N)) :
    ∀ᶠ N : ℕ in atTop, (thinPadding h f N:ℝ)≤(N:ℝ)/2 := by
  have hh0 : 0<h := by omega
  have hr := thinPadding_ratio_zero hh0 f hf
  have he : (h:ℝ)⁻¹<1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (show 1<h by omega))
  have hsmall := (isLittleO_log_rpow_atTop (sub_pos.mpr he)).comp_tendsto tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun N : ℕ ↦ log (N:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsmall.def (by norm_num : (0:ℝ)<1/2),hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),
    hl.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with N hn hratio hlog hN
  have hN0 : 0<(N:ℝ) := by positivity
  have hR0 : 0<rootScale h N := by unfold rootScale; positivity
  have hLog0 : 0<log (N:ℝ) := by linarith
  change ‖log (N:ℝ)‖≤(1/2:ℝ)*‖(N:ℝ)^(1-(h:ℝ)⁻¹)‖ at hn
  simp only [Real.norm_of_nonneg hLog0.le,Real.norm_of_nonneg (rpow_nonneg hN0.le _)] at hn
  have hbound : rootScale h N*log N≤(N:ℝ)/2 := calc
    _ ≤ rootScale h N*((1/2:ℝ)*(N:ℝ)^(1-(h:ℝ)⁻¹)) := mul_le_mul_of_nonneg_left hn hR0.le
    _ = _ := by
      unfold rootScale
      rw [← mul_assoc,mul_comm ((N:ℝ)^((h:ℝ)⁻¹)) (1/2:ℝ),mul_assoc,← rpow_add hN0]
      ring_nf; simp
  exact ((div_lt_iff₀ (mul_pos hR0 hLog0)).mp hratio).le.trans (by simpa using hbound)

theorem thinPadding_regime {h : ℕ} (hh : 2≤h) (f : ℕ→ℝ)
    (hf : EnvelopeLittleO f (fun N ↦ rootScale h N*log N)) :
    Tendsto (fun N ↦ primeSparseU h N (thinPadding h f N)) atTop atTop ∧
    Tendsto (fun N ↦ primeSparseU h N (thinPadding h f N)/log N) atTop (𝓝 0) := by
  have hh0 : 0<h := by omega
  have hR := rootScale_tendsto hh0
  have hL : Tendsto (fun N : ℕ ↦ log (N:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr := thinPadding_ratio_zero hh0 f hf
  have hU : Tendsto (fun N ↦ primeSparseU h N (thinPadding h f N)) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [hr.eventually (gt_mem_nhds (exp_pos (-a))),
      hR.eventually_ge_atTop 1,hL.eventually_ge_atTop 1] with N hp hRN hLN
    have hm : 0<(thinPadding h f N:ℝ) := lt_of_lt_of_le (by linarith) (thinPadding_lower h f N).2
    have hD : 0<rootScale h N*log N := by positivity
    have hp' := (div_lt_iff₀ hD).mp hp
    have he : exp a≤rootScale h N*log N/(thinPadding h f N:ℝ) := by
      apply (le_div_iff₀ hm).mpr
      rw [exp_neg] at hp'
      have ht := mul_le_mul_of_nonneg_left hp'.le (exp_pos a).le
      rw [←mul_assoc, mul_inv_cancel₀ (exp_pos a).ne',one_mul] at ht
      exact ht
    exact le_of_lt_or_eq (Or.inr rfl) |>.trans (by
      unfold primeSparseU
      have hh := log_le_log (exp_pos a) he
      simpa using hh)
  refine ⟨hU,?_⟩
  have hlogL : Tendsto (fun N : ℕ ↦ log (log (N:ℝ))/log N) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ ↦ log x/x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hh.comp hL
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlogL
  · filter_upwards [hU.eventually_ge_atTop 0,hL.eventually_ge_atTop 1] with N hu hl
    exact div_nonneg hu (by linarith)
  · filter_upwards [hR.eventually_ge_atTop 1,hL.eventually_ge_atTop 1] with N hr hl
    have hm : 0<(thinPadding h f N:ℝ) := lt_of_lt_of_le (by linarith) (thinPadding_lower h f N).2
    have hD : 0<rootScale h N*log N := by positivity
    apply div_le_div_of_nonneg_right _ (by linarith)
    unfold primeSparseU
    apply log_le_log (div_pos hD hm)
    apply (div_le_iff₀ hm).mpr
    simpa [mul_comm] using mul_le_mul_of_nonneg_right (thinPadding_lower h f N).2 (show 0≤log (N:ℝ) by linarith)

theorem sparseScale_ratio_zero {h : ℕ} (_hh : 2≤h) (N m : ℕ→ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hm : ∀ᶠ n in atTop,0<m n)
    (hu : Tendsto (fun n ↦ primeSparseU h (N n) (m n)) atTop atTop) :
    Tendsto (fun n ↦ sparseScale h (N n) (m n)/rootScale h (N n)) atTop (𝓝 0) := by
  let U (n : ℕ) := primeSparseU h (N n) (m n)
  have H : Tendsto (fun n ↦ U n*exp (-U n)) atTop (𝓝 0) := by
    simpa [U,Function.comp_def] using (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu
  apply (by simpa using H.const_mul ((h:ℝ)^2/(h-1:ℕ)) : Tendsto
    (fun n ↦ ((h:ℝ)^2/(h-1:ℕ))*(U n*exp (-U n))) atTop (𝓝 0)).congr'
  filter_upwards [hN.eventually_gt_atTop 1,hm] with n hn hm
  have hR : 0<rootScale h (N n) := by unfold rootScale; positivity
  have hL : 0<log (N n:ℝ) := log_pos hn
  have hm' : 0<(m n:ℝ) := by exact_mod_cast hm
  have he : exp (-(U n))=(m n:ℝ)/(rootScale h (N n)*log (N n:ℝ)) := by
    unfold U primeSparseU
    rw [exp_neg,exp_log (by positivity),inv_div]
  rw [he]
  unfold sparseScale
  change _ = ((h:ℝ)^2/(h-1:ℕ))*m n*U n/log (N n:ℝ)/rootScale h (N n)
  ring


/-- Exact logarithmic cardinality exponent for any cN/logN lower bound
and the trivial upper N. -/
theorem log_card_from_linear_log {N r : ℕ→ℝ} {c : ℝ} (hc : 0<c)
    (hN : Tendsto N atTop atTop)
    (hr : ∀ᶠ n in atTop,c*N n/log (N n)≤r n ∧ r n≤N n) :
    Tendsto (fun n ↦ log (r n)/log (N n)) atTop (𝓝 1) := by
  let L (n : ℕ) := log (N n)
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp hN
  have hlog : Tendsto (fun n ↦ log (L n)/L n) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ ↦ log x/x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hh.comp hL
  have hconst : Tendsto (fun n ↦ log c/L n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
  have hlo : Tendsto (fun n ↦ log c/L n+1-log (L n)/L n) atTop (𝓝 1) := by
    simpa using (hconst.add tendsto_const_nhds).sub hlog
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds
  · filter_upwards [hr,hN.eventually_gt_atTop 1] with n h hn
    have hl : 0<L n := log_pos hn
    have hcn : 0<c*N n := by positivity
    have hpos : 0<c*N n/L n := div_pos hcn hl
    have hh := log_le_log hpos h.1
    rw [log_div hcn.ne' hl.ne',log_mul hc.ne' (by linarith : N n≠0)] at hh
    apply (le_div_iff₀ hl).mpr
    change _≤log (r n)
    field_simp [hl.ne']
    nlinarith [mul_le_mul_of_nonneg_right hh hl.le]
  · filter_upwards [hr,hN.eventually_gt_atTop 1] with n h hn
    have hL0 : 0<log (N n) := log_pos hn
    have hr0 : 0<r n := lt_of_lt_of_le (by positivity) h.1
    exact (div_le_one hL0).mpr (log_le_log hr0 h.2)

/-- Actual prime cutoff for the large-target representations. -/
noncomputable def rawPrimeCutoff (h N m : ℕ) : ℝ :=
  (N:ℝ)*exp (-2*(h:ℝ)*primeSparseU h N m)*(log N)^(-(3:ℝ)*h)

noncomputable def primeCutoff (h N m : ℕ) : ℕ :=
  ⌊rawPrimeCutoff h N m⌋₊

set_option maxHeartbeats 400000 in
theorem primeCutoff_log_scale {h : ℕ} (hh : 2≤h) (N m : ℕ→ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hu : Tendsto (fun n ↦ primeSparseU h (N n) (m n)) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU h (N n) (m n)/log (N n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (primeCutoff h (N n) (m n):ℝ)) atTop atTop ∧
      Tendsto (fun n ↦ log (primeCutoff h (N n) (m n):ℝ)/log (N n:ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun n ↦ (primeCutoff h (N n) (m n):ℝ)/(N n:ℝ)) atTop (𝓝 0) := by
  let L (n : ℕ) := log (N n:ℝ)
  let U (n : ℕ) := primeSparseU h (N n) (m n)
  let R (n : ℕ) := rawPrimeCutoff h (N n) (m n)
  let T (n : ℕ) : ℝ := primeCutoff h (N n) (m n)
  have hhR : 0<(h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp hN
  have hlogL : Tendsto (fun n ↦ log (L n)/L n) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ ↦ log x/x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact hh.comp hL
  have hid : ∀ᶠ n in atTop, log (R n)=L n-2*(h:ℝ)*U n-3*(h:ℝ)*log (L n) := by
    filter_upwards [hN.eventually_gt_atTop 1] with n hn
    have hl : 0<L n := log_pos hn
    unfold R rawPrimeCutoff
    change log ((N n:ℝ)*exp (-2*(h:ℝ)*U n)*(L n)^(-(3:ℝ)*h))=_
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (exp_pos _).ne',
      log_exp,log_rpow hl]
    ring
  have hRlog : Tendsto (fun n ↦ log (R n)/L n) atTop (𝓝 1) := by
    have he := ((tendsto_const_nhds (x:=(1:ℝ))).sub (hus.const_mul (2*(h:ℝ)))).sub
      (hlogL.const_mul (3*(h:ℝ)))
    apply (by simpa using he : Tendsto (fun n ↦ 1-2*(h:ℝ)*(U n/L n)-3*(h:ℝ)*(log (L n)/L n)) atTop (𝓝 1)).congr'
    filter_upwards [hid,hL.eventually_gt_atTop 0] with n hi hl
    rw [hi]
    field_simp [hl.ne']
  have hRat : Tendsto R atTop atTop := by
    have H := hRlog.pos_mul_atTop (by norm_num : (0:ℝ)<1) hL
    have H' : Tendsto (fun n ↦ log (R n)) atTop atTop := by
      apply H.congr'
      filter_upwards [hL.eventually_gt_atTop 0] with n hn
      field_simp [hn.ne']
    apply (tendsto_exp_atTop.comp H').congr'
    filter_upwards [hN.eventually_gt_atTop 1] with n hn
    have hl : 0<L n := log_pos hn
    have hr : 0<R n := by unfold R rawPrimeCutoff; positivity
    exact exp_log hr
  have hT : Tendsto T atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_nat_floor_atTop (α:=ℝ)).comp hRat)
  have hf : Tendsto (fun n ↦ T n/R n) atTop (𝓝 1) := tendsto_nat_floor_div_atTop.comp hRat
  have hlogf : Tendsto (fun n ↦ log (T n/R n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hf)
  have hTlog : Tendsto (fun n ↦ log (T n)/L n) atTop (𝓝 1) := by
    apply (by simpa using (hlogf.div_atTop hL).add hRlog : Tendsto
      (fun n ↦ log (T n/R n)/L n+log (R n)/L n) atTop (𝓝 1)).congr'
    filter_upwards [hT.eventually_gt_atTop 0,hRat.eventually_gt_atTop 0,hL.eventually_gt_atTop 0] with n ht hr hl
    rw [log_div ht.ne' hr.ne']
    field_simp [hl.ne']
    ring
  refine ⟨hT,hTlog,?_⟩
  have he : Tendsto (fun n ↦ exp (-2*(h:ℝ)*U n)) atTop (𝓝 0) := by
    apply (tendsto_exp_atBot.comp (hu.const_mul_atTop_of_neg (by linarith : -2*(h:ℝ)<0))).congr
    intro n
    simp [U]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
  · filter_upwards [hN.eventually_gt_atTop 0] with n hn
    exact div_nonneg (Nat.cast_nonneg _) hn.le
  · filter_upwards [hL.eventually_ge_atTop 1,hN.eventually_gt_atTop 1] with n hl hn
    have hl0 : 0<L n := by linarith
    have hR : 0<R n := by unfold R rawPrimeCutoff; positivity
    have ht : T n≤R n := Nat.floor_le hR.le
    have hz : (L n)^(-(3:ℝ)*h)≤1 := by
      exact (rpow_le_rpow_of_exponent_le hl (by linarith : -(3:ℝ)*h≤0)).trans_eq (rpow_zero _)
    apply (div_le_iff₀ (by linarith : 0<(N n:ℝ))).mpr
    apply ht.trans
    change (N n:ℝ)*exp (-2*(h:ℝ)*U n)*(L n)^(-(3:ℝ)*h)≤_
    have hh := mul_le_mul_of_nonneg_left hz (show 0≤(N n:ℝ)*exp (-2*(h:ℝ)*U n) by positivity)
    nlinarith


theorem sparseScale_eq_exponential {h N m : ℕ} (hN : 1<N) (hm : 0<m) :
    sparseScale h N m=((h:ℝ)^2/(h-1:ℕ))*rootScale h N*
      exp (-primeSparseU h N m)*primeSparseU h N m := by
  have hR : 0<rootScale h N := by unfold rootScale; positivity
  have hl : 0<log (N:ℝ) := log_pos (by exact_mod_cast hN)
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have he : exp (-primeSparseU h N m)=(m:ℝ)/(rootScale h N*log N) := by
    unfold primeSparseU
    rw [exp_neg,exp_log (by positivity),inv_div]
  rw [he]
  unfold sparseScale
  field_simp [hR.ne',hl.ne']

/-- The entire small initial interval cost is negligible at the chosen
prime cutoff. This is the exact e^{-2hu}L^{-3h} choice in the source. -/
theorem primeCutoff_cost_ratio_zero {h : ℕ} (hh : 2≤h) (N m : ℕ→ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hm : ∀ᶠ n in atTop,0<m n)
    (hu : Tendsto (fun n ↦ primeSparseU h (N n) (m n)) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU h (N n) (m n)/log (N n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ rootScale h (primeCutoff h (N n) (m n))*
        log (primeCutoff h (N n) (m n):ℝ)/sparseScale h (N n) (m n)) atTop (𝓝 0) := by
  let U (n : ℕ) := primeSparseU h (N n) (m n)
  let L (n : ℕ) := log (N n:ℝ)
  let T (n : ℕ) := primeCutoff h (N n) (m n)
  let C : ℝ := (h:ℝ)^2/(h-1:ℕ)
  have hhR : 0<(h:ℝ) := by exact_mod_cast (show 0<h by omega)
  have hC : 0<C := by unfold C; exact div_pos (sq_pos_of_pos hhR) (by exact_mod_cast (show 0<h-1 by omega))
  have he : 0<(h:ℝ)⁻¹ := by positivity
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp hN
  obtain ⟨hT,_,hTN⟩ := primeCutoff_log_scale hh N m hN hu hus
  have hExp : Tendsto (fun n ↦ exp (-U n)/C) atTop (𝓝 0) := by
    simpa [U,Function.comp_def] using (tendsto_exp_neg_atTop_nhds_zero.comp hu).div_const C
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hExp
  · filter_upwards [hT.eventually_ge_atTop 1,hu.eventually_ge_atTop 1,
      hN.eventually_gt_atTop 1,hm] with n ht uu hn hm
    have hN' : 1<N n := by exact_mod_cast hn
    rw [sparseScale_eq_exponential hN' hm]
    change 1≤U n at uu
    have hR : 0≤rootScale h (N n) := by unfold rootScale; positivity
    exact div_nonneg (mul_nonneg (by unfold rootScale; positivity) (log_nonneg ht))
      (show 0≤C*rootScale h (N n)*exp (-U n)*U n by positivity)
  · filter_upwards [hT.eventually_ge_atTop 1,hu.eventually_ge_atTop 1,
      hL.eventually_ge_atTop 1,hN.eventually_gt_atTop 1,hm,
      hTN.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with n ht uu hl hn hm hTN'
    change 1≤(T n:ℝ) at ht
    change 1≤U n at uu
    have hN0 : 0<(N n:ℝ) := by linarith
    have hN' : 1<N n := by exact_mod_cast hn
    have hL0 : 0<L n := by linarith
    have hU0 : 0<U n := by linarith
    have hR : 0<rootScale h (N n) := by unfold rootScale; positivity
    have hraw : 0<rawPrimeCutoff h (N n) (m n) := by unfold rawPrimeCutoff; positivity
    have hTr : (T n:ℝ)≤rawPrimeCutoff h (N n) (m n) := Nat.floor_le hraw.le
    have hTNle : (T n:ℝ)≤(N n:ℝ) := by simpa only [one_mul] using ((div_lt_iff₀ hN0).mp hTN').le
    have hTlog : log (T n:ℝ)≤L n := log_le_log (by linarith) hTNle
    have hpow : rootScale h (T n)≤rootScale h (N n)*exp (-2*U n)/(L n)^3 := by
      apply (rpow_le_rpow (Nat.cast_nonneg (T n)) hTr he.le).trans_eq
      unfold rawPrimeCutoff rootScale
      change (((N n:ℝ)*exp (-2*(h:ℝ)*U n)*(L n)^(-(3:ℝ)*h))^((h:ℝ)⁻¹))=_
      rw [mul_rpow (by positivity) (by positivity),mul_rpow hN0.le (by positivity)]
      have he₁ : (exp (-2*(h:ℝ)*U n))^((h:ℝ)⁻¹)=exp (-2*U n) := by
        rw [rpow_def_of_pos (exp_pos _),log_exp]
        congr 1
        field_simp
      have he₂ : ((L n)^(-(3:ℝ)*h))^((h:ℝ)⁻¹)=1/(L n)^3 := by
        rw [← rpow_mul hL0.le,show -(3:ℝ)*h*(h:ℝ)⁻¹=-(3:ℝ) by field_simp,
          rpow_neg hL0.le,rpow_ofNat,one_div]
      rw [he₁,he₂]
      ring
    rw [sparseScale_eq_exponential hN' hm]
    change rootScale h (T n)*log (T n:ℝ)/(C*rootScale h (N n)*exp (-U n)*U n)≤exp (-U n)/C
    have hden : 0<C*rootScale h (N n)*exp (-U n)*U n := by positivity
    calc
      _ ≤ (rootScale h (N n)*exp (-2*U n)/(L n)^3*L n)/
          (C*rootScale h (N n)*exp (-U n)*U n) :=
        div_le_div_of_nonneg_right (mul_le_mul hpow hTlog (log_nonneg ht) (by positivity)) hden.le
      _ = (exp (-U n)/C)/(U n*(L n)^2) := by
        rw [show -2*U n= -U n + -U n by ring,exp_add]
        field_simp [hC.ne',hR.ne',hU0.ne',hL0.ne',(exp_pos (-U n)).ne']
      _ ≤ _ := div_le_self (by positivity) (by nlinarith)

theorem primeInterval_card_le_endpoint {a x : ℝ} (_hx : 0≤x) :
    (primeInterval a x).card≤⌊x⌋₊ := by
  unfold primeInterval
  apply (Finset.card_le_card Finset.sdiff_subset).trans
  have he : Nat.primesLE ⌊x⌋₊⊆Finset.Icc 1 ⌊x⌋₊ := by
    intro p hp
    exact Finset.mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.one_le,(Nat.mem_primesLE.mp hp).1⟩
  exact (Finset.card_le_card he).trans_eq (by simp)

/-- Fixed-fraction prime intervals have exponent one along any x→∞.
No number-theoretic hypothesis remains beyond proved elementary bounds. -/
theorem primeInterval_log_scale :
    ∃ c : ℝ,0<c ∧ c<1 ∧ ∀ x : ℕ→ℝ, Tendsto x atTop atTop →
      Tendsto (fun n ↦ log ((primeInterval (c*x n) (x n)).card:ℝ)/log (x n)) atTop (𝓝 1) := by
  obtain ⟨c,C,hc,hc1,hC,hp⟩ := primeCounting_proportional_interval
  refine ⟨c,hc,hc1,?_⟩
  intro x hx
  apply log_card_from_linear_log hC hx
  filter_upwards [hx.eventually_ge_atTop 0,hx.eventually hp] with n hn hp'
  exact ⟨hp', (show ((primeInterval (c*x n) (x n)).card:ℝ)≤(⌊x n⌋₊:ℕ) by
    exact_mod_cast primeInterval_card_le_endpoint hn).trans (Nat.floor_le hn)⟩


theorem sparseU_lowerJ {h N m : ℕ} (hh : 0<h) (hN : 1<N) (hm : 0<m) :
    lowerJ h N m 1=(h:ℝ)*primeSparseU h N m := by
  have hn : 1<(N:ℝ) := by exact_mod_cast hN
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hR : 0<rootScale h N := by unfold rootScale; positivity
  have hL : 0<log (N:ℝ) := log_pos hn
  have hhR : 0<(h:ℝ) := by exact_mod_cast hh
  rw [lowerJ_log_identity h hn hmR one_pos]
  unfold primeSparseU
  rw [log_div (by positivity) hmR.ne',log_mul hR.ne' hL.ne']
  unfold rootScale
  rw [log_rpow (by linarith : 0<(N:ℝ))]
  simp only [log_one,add_zero]
  field_simp [hhR.ne']

theorem sparse_range_lower {h : ℕ} (hh : 2≤h) (N m : ℕ→ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hm : ∀ᶠ n in atTop,0<m n)
    (hu : Tendsto (fun n ↦ primeSparseU h (N n) (m n)) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU h (N n) (m n)/log (N n:ℝ)) atTop (𝓝 0)) :
    LowerCountingRange h (fun n ↦ (N n:ℝ)) (fun n ↦ (m n:ℝ)) (fun _ ↦ 1) := by
  have hhR : 0<(h:ℝ) := by positivity
  have hj : ∀ᶠ n in atTop, lowerJ h (N n) (m n) 1=(h:ℝ)*primeSparseU h (N n) (m n) := by
    filter_upwards [hm,hN.eventually_gt_atTop 1] with n hm hn
    exact sparseU_lowerJ (by omega) (by exact_mod_cast hn) hm
  refine ⟨hN,?_,Eventually.of_forall (fun _ ↦ one_pos),by simp,?_,?_⟩
  · filter_upwards [hm] with n h; exact_mod_cast h
  · apply (hu.const_mul_atTop hhR).congr'
    exact hj.mono fun n h ↦ h.symm
  · apply (by simpa using hus.const_mul (h:ℝ) : Tendsto
      (fun n ↦ (h:ℝ)*(primeSparseU h (N n) (m n)/log (N n:ℝ))) atTop (𝓝 0)).congr'
    filter_upwards [hj] with n hn
    rw [hn]; ring

theorem sparse_m_ratio_zero {h : ℕ} (hh : 2≤h) (N m : ℕ→ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hm : ∀ᶠ n in atTop,0<m n)
    (hu : Tendsto (fun n ↦ primeSparseU h (N n) (m n)) atTop atTop)
    (hus : Tendsto (fun n ↦ primeSparseU h (N n) (m n)/log (N n:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (m n:ℝ)/N n) atTop (𝓝 0) := by
  have H := sparse_range_lower hh N m hN hm hu hus
  have hml := log_m_div_L h hh (fun n ↦ (N n:ℝ)) (fun n ↦ (m n:ℝ)) (fun _ ↦ 1)
    H.N_atTop H.m_pos H.P_pos H.P_small H.J_small
  have hL : Tendsto (fun n ↦ log (N n:ℝ)) atTop atTop := tendsto_log_atTop.comp hN
  have hc : (1:ℝ)/(h:ℝ)-1<0 := by
    have hhR : (2:ℝ)≤h := by exact_mod_cast hh
    have he := (div_lt_one (by linarith : 0<(h:ℝ))).mpr (by linarith : (1:ℝ)<h)
    linarith
  have hl : Tendsto (fun n ↦ (log (m n:ℝ)/log (N n:ℝ)-1)*log (N n:ℝ)) atTop atBot :=
    (hml.sub_const 1).neg_mul_atTop hc hL
  apply (tendsto_exp_atBot.comp hl).congr'
  filter_upwards [H.m_pos,hN.eventually_gt_atTop 1] with n hm hn
  change exp ((log (m n:ℝ)/log (N n:ℝ)-1)*log (N n:ℝ))=(m n:ℝ)/N n
  have heq : (log (m n:ℝ)/log (N n:ℝ)-1)*log (N n:ℝ)=log (m n:ℝ)-log (N n:ℝ) := by
    field_simp [(log_pos hn).ne']
  rw [heq,exp_sub,exp_log hm,exp_log (by linarith : 0<(N n:ℝ))]

/-- Fixed cost proportional reduction of an endpoint preserves its exponent. -/
theorem scaled_endpoint_log {T N : ℕ→ℕ} {c : ℝ} (hc : 0<c)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hT : Tendsto (fun n ↦ (T n:ℝ)) atTop atTop)
    (hlog : Tendsto (fun n ↦ log (T n:ℝ)/log (N n:ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n ↦ (T n:ℝ)/c) atTop atTop ∧
      Tendsto (fun n ↦ log ((T n:ℝ)/c)/log (N n:ℝ)) atTop (𝓝 1) := by
  refine ⟨hT.atTop_div_const hc,?_⟩
  have hL : Tendsto (fun n ↦ log (N n:ℝ)) atTop atTop := tendsto_log_atTop.comp hN
  have hconst : Tendsto (fun n ↦ log c/log (N n:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hL
  apply (by simpa using hlog.sub hconst : Tendsto (fun n ↦ log (T n:ℝ)/log (N n:ℝ)-
    log c/log (N n:ℝ)) atTop (𝓝 1)).congr'
  filter_upwards [hT.eventually_gt_atTop 0] with n hn
  rw [log_div hn.ne' hc.ne',sub_div]

end SharpSparseBases

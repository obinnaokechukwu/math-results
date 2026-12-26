module
public import SharpSparseBases.SparseBalanced
/-! # Source scale after partitioning into h nearly equal target classes. -/
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
universe u

noncomputable def balancedCount (h m : ℕ) : ℕ := ⌈(m:ℝ)/(h:ℝ)⌉₊

theorem balancedCount_card {h m : ℕ} (hh : 0<h) :
    m≤h*balancedCount h m := by
  have hceil := Nat.le_ceil ((m:ℝ)/(h:ℝ))
  have h' := (div_le_iff₀ (by exact_mod_cast hh : 0<(h:ℝ))).mp hceil
  unfold balancedCount
  rw [Nat.mul_comm]
  exact_mod_cast h'

/-- Each padded class has target count asymptotic to m/h, hence same source
range and leading scale 1/h of the original. -/
theorem balanced_count_range {h : ℕ} (hh : 2≤h) (N : ℕ→ℝ) (m : ℕ→ℕ)
    (H : LowerCountingRange h N (fun n=>(m n:ℝ)) (fun _=>1)) :
    LowerCountingRange h N (fun n=>(balancedCount h (m n):ℝ)) (fun _=>1) ∧
    Tendsto (fun n=>sparseValue h (N n) (balancedCount h (m n))/sparseValue h (N n) (m n))
      atTop (𝓝 (1/(h:ℝ))) := by
  let M : ℕ→ℝ := fun n=>m n
  let p : ℕ→ℝ := fun n=>balancedCount h (m n)
  let L : ℕ→ℝ := fun n=>log (N n)
  let J : ℕ→ℝ := fun n=>lowerJ h (N n) (M n) 1
  let K : ℕ→ℝ := fun n=>lowerJ h (N n) (p n) 1
  have hhR : 0<(h:ℝ) := by positivity
  have hL : Tendsto L atTop atTop := tendsto_log_atTop.comp H.N_atTop
  have hML := m_div_L_atTop h hh N M H.N_atTop H.m_pos
    (log_m_div_L h hh N M (fun _=>1) H.N_atTop H.m_pos H.P_pos H.P_small H.J_small)
  have hM : Tendsto M atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ hML
    filter_upwards [H.m_pos,hL.eventually_ge_atTop 1] with n hm hl
    exact div_le_self hm.le hl
  have hratio : Tendsto (fun n=>p n/M n) atTop (𝓝 (1/(h:ℝ))) := by
    have hi : Tendsto (fun n=>1/(h:ℝ)+(M n)⁻¹) atTop (𝓝 (1/(h:ℝ))) := by
      simpa using (tendsto_const_nhds (x:=1/(h:ℝ))).add hM.inv_tendsto_atTop
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
    · filter_upwards [H.m_pos] with n hn
      apply (le_div_iff₀ hn).mpr
      have hceil := Nat.le_ceil (M n/(h:ℝ))
      change M n/(h:ℝ)≤p n at hceil
      simpa [div_eq_mul_inv,mul_comm] using hceil
    · filter_upwards [H.m_pos] with n hn
      apply (div_le_iff₀ hn).mpr
      have ht := Nat.ceil_lt_add_one (by positivity : 0≤M n/(h:ℝ))
      change p n<M n/(h:ℝ)+1 at ht
      have he : (1/(h:ℝ)+(M n)⁻¹)*M n=M n/(h:ℝ)+1 := by
        have hm : M n≠0 := by exact hn.ne'
        rw [add_mul,inv_mul_cancel₀ hm]
        ring
      exact ht.le.trans_eq he.symm
  have hp : ∀ᶠ n in atTop,0<p n := by
    filter_upwards [H.m_pos] with n hn
    exact (div_pos hn hhR).trans_le (Nat.le_ceil _)
  have hlogRatio : Tendsto (fun n=>log (p n/M n)) atTop (𝓝 (log (1/(h:ℝ)))) := by
    exact (Real.continuousAt_log (by positivity : (1/(h:ℝ))≠0)).tendsto.comp hratio
  have hE : ∀ᶠ n in atTop,K n=J n-(h:ℝ)*log (p n/M n) := by
    filter_upwards [H.N_atTop.eventually_gt_atTop 1,H.m_pos,hp] with n hn hm hp
    unfold K J
    rw [lowerJ_log_identity h hn hp one_pos,lowerJ_log_identity h hn hm one_pos,log_div hp.ne' hm.ne']
    ring
  have hJat : Tendsto K atTop atTop := by
    have hh' : Tendsto (fun n=>J n+ (-(h:ℝ)*(log (1/(h:ℝ))+1))) atTop atTop :=
      tendsto_atTop_add_const_right _ _ H.J_atTop
    apply tendsto_atTop_mono' _ ?_ hh'
    filter_upwards [hE,hlogRatio.eventually (gt_mem_nhds (by linarith : log (1/(h:ℝ))<log (1/(h:ℝ))+1))] with n hn hl
    rw [hn]
    have := mul_le_mul_of_nonneg_left hl.le hhR.le
    linarith
  have hsmall : Tendsto (fun n=>K n/L n) atTop (𝓝 0) := by
    have ht := H.J_small.sub ((hlogRatio.div_atTop hL).const_mul (h:ℝ))
    rw [mul_zero,sub_zero] at ht
    apply ht.congr'
    filter_upwards [hE] with n he
    rw [he,sub_div,mul_div_assoc]
  have hKJ : Tendsto (fun n=>K n/J n) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x:=(1:ℝ))).sub ((hlogRatio.div_atTop H.J_atTop).const_mul (h:ℝ))
    rw [mul_zero,sub_zero] at ht
    apply ht.congr'
    filter_upwards [hE,H.J_atTop.eventually_gt_atTop 0] with n he hj
    rw [he,sub_div,div_self hj.ne',mul_div_assoc]
  refine ⟨⟨H.N_atTop,hp,H.P_pos,H.P_small,hJat,hsmall⟩,?_⟩
  have ht := hratio.mul hKJ
  rw [mul_one] at ht
  apply ht.congr'
  filter_upwards [H.N_atTop.eventually_gt_atTop 1,H.m_pos,hp,H.J_atTop.eventually_gt_atTop 0] with n hn hm hp hj
  have hLpos : 0<log (N n) := log_pos hn
  have hhd : ((h-1:ℕ):ℝ)≠0 := by exact_mod_cast (show h-1≠0 by omega)
  change p n/M n*(K n/J n)=sparseValue h (N n) (p n)/sparseValue h (N n) (M n)
  rw [sparseValue_eq_lowerRawBudget hh hn hp,sparseValue_eq_lowerRawBudget hh hn hm]
  unfold lowerRawBudget lowerCoeff
  change _=((1-0)*(h:ℝ)/(h-1:ℕ)*p n*K n/log (N n))/((1-0)*(h:ℝ)/(h-1:ℕ)*M n*J n/log (N n))
  field_simp [hm.ne',hj.ne',hLpos.ne',hhd,hhR.ne']

/-- Actual balanced-box upper, using sparse upper only at the padded class
count p=ceil(m/h). Lower bound is inherited from the actual lower count. -/
theorem balanced_upper_of_class_upper {h : ℕ} (hh : 2≤h)
    (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (m : ℕ→ℕ) (T : ∀ n,(Fin h→G n)→G n)
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange h (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1))
    (hup : FullSparseUpper h G (fun n=>balancedCount h (m n)) T) :
    ∀ ε : ℝ,0<ε→∀ᶠ n in atTop,∀ S : Finset (G n),S.card=m n→
      ∃ B : Box (fun _ : Fin h=>G n),Covers (T n) B S ∧
        ∀ i,((B i).card:ℝ)≤(1+ε)*sparseValue h (Fintype.card (G n)) (m n)/h := by
  classical
  intro ε hε
  let δ := min (ε/(4*(h:ℝ))) (1/(4*(h:ℝ)))
  have hd : 0<δ := by unfold δ;positivity
  have hhR : 0<(h:ℝ) := by positivity
  have hδ : δ≤ε/(4*(h:ℝ)) := min_le_left _ _
  have hδ1 : δ≤1/(4*(h:ℝ)) := min_le_right _ _
  let V (n : ℕ) := sparseValue h (Fintype.card (G n)) (m n)
  let p (n : ℕ) := balancedCount h (m n)
  let U (n : ℕ) := sparseValue h (Fintype.card (G n)) (p n)
  have hR := (balanced_count_range hh (fun n=>(Fintype.card (G n):ℝ)) m H).2
  have hV := sparseValue_atTop hh _ _ H
  have hC : ∀ᶠ n in atTop,∀ i,∀ S : Finset (G n),S.card=p n→
      ∃ B : Box (fun _ : Fin h=>G n),Covers (T n) B S ∧
        (unitCost B:ℝ)≤(1+δ)*U n ∧ (otherCost i B:ℝ)≤δ*U n := by
    rw [Filter.eventually_all]
    exact fun i=>hup i δ hd
  have hP (n : ℕ) : p n≤m n := by
    apply Nat.ceil_le.mpr
    exact div_le_self (by positivity) (by exact_mod_cast (show 1≤h by omega))
  filter_upwards [hC,hm,hV.eventually_gt_atTop 0,hR.eventually (gt_mem_nhds (show 1/(h:ℝ)<(1+δ)/(h:ℝ) by
    exact div_lt_div_of_pos_right (by linarith) hhR))] with n hc hmn hv hratio
  intro S hs
  have hp : p n≤Fintype.card (G n) := (hP n).trans hmn
  obtain ⟨A,hA,hsub⟩ := partition_atMost h (p n) S (by rw [hs];exact balancedCount_card (by omega))
  choose C hCsub hCc using fun i=>pad_to_card (A i) (p n) (hA i) hp
  choose B hB hcost hother using fun i=>hc i (C i) (hCc i)
  have hsub' : S⊆Finset.univ.biUnion C := by
    intro a ha
    obtain ⟨i,hi,ha'⟩ := Finset.mem_biUnion.mp (hsub ha)
    exact Finset.mem_biUnion.mpr ⟨i,hi,hCsub i ha'⟩
  have hU : 0≤U n := by
    obtain ⟨i⟩ : Nonempty (Fin h) := ⟨⟨0,by omega⟩⟩
    have ht := hcost i
    have h0 : 0≤(unitCost (B i):ℝ) := by positivity
    exact nonneg_of_mul_nonneg_right (h0.trans ht) (by positivity : 0<1+δ)
  obtain ⟨D,hD,hDc⟩ := balance_from_class_boxes (T n) S C hsub' B hB (U n) δ hd.le hU hcost hother
  refine ⟨D,hD,fun i=>?_⟩
  have hUle : U n≤(1+δ)/h*V n := (div_le_iff₀ hv).mp hratio.le
  calc
    _ ≤ (1+δ*(h:ℝ))*U n := hDc i
    _ ≤ (1+δ*(h:ℝ))*((1+δ)/h*V n) := mul_le_mul_of_nonneg_left hUle (by positivity)
    _ = ((1+δ*(h:ℝ))*(1+δ))*V n/h := by ring
    _ ≤ _ := by
      have ha := (le_div_iff₀ (by positivity : 0<4*(h:ℝ))).mp hδ
      have hb := (le_div_iff₀ (by positivity : 0<4*(h:ℝ))).mp hδ1
      have hh1 : 1≤(h:ℝ) := by exact_mod_cast (show 1≤h by omega)
      have hc : δ≤1/4 := by nlinarith [mul_nonneg hd.le (show 0≤(h:ℝ)-1 by linarith)]
      have hd' : δ≤ε/4 := by nlinarith [mul_nonneg hd.le (show 0≤(h:ℝ)-1 by linarith)]
      have he : (1+δ*(h:ℝ))*(1+δ)≤1+ε := by nlinarith [mul_nonneg (show 0≤δ*(h:ℝ) by positivity) (show 0≤1/4-δ by linarith)]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he hv.le) hhR.le

end SharpSparseBases

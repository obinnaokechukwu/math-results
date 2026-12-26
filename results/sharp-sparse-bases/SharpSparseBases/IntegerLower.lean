module
public import SharpSparseBases.PrimeBases
public import SharpSparseBases.CountingAsymptotics
public import Mathlib.Data.ZMod.Basic

/-! Lower bounds for arbitrary signed integer bases, using the exact
injective reduction of the target interval modulo N. -/
@[expose] public section
open scoped BigOperators
open Filter Topology
namespace SharpSparseBases

def windowResidue (N base w : ℕ) (i : Fin w) : ZMod N :=
  (base:ZMod N)+(i.val:ZMod N)

theorem windowResidue_injective {N base w : ℕ} (hw : w≤N) :
    Function.Injective (windowResidue N base w) := by
  intro i j h
  unfold windowResidue at h
  have hh : (i.val:ZMod N)=(j.val:ZMod N) := add_left_cancel h
  have hval := congrArg ZMod.val hh
  rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hw),ZMod.val_natCast_of_lt (j.isLt.trans_le hw)] at hval
  exact Fin.ext hval

def windowIntegers (base w : ℕ) (S : Finset (Fin w)) : Finset ℤ :=
  S.image (fun i ↦ (base:ℤ)+i.val)

theorem windowIntegers_card (base w : ℕ) (S : Finset (Fin w)) :
    (windowIntegers base w S).card=S.card := by
  apply Finset.card_image_of_injective
  intro i j h
  change (base:ℤ)+i.val=(base:ℤ)+j.val at h
  exact Fin.ext (by omega)

def intResidueList (N : ℕ) (B : Finset ℤ) : Finset (ZMod N) :=
  B.image (fun b : ℤ ↦ (b:ZMod N))

theorem intResidueList_card (N : ℕ) (B : Finset ℤ) :
    (intResidueList N B).card≤B.card := Finset.card_image_le

noncomputable def residueWindowOutputs (h N base w : ℕ) (B : Finset (ZMod N)) :
    Finset (Fin w) := by
  classical
  exact Finset.univ.filter (fun i ↦ windowResidue N base w i∈
    outputs (fun t : Fin h→ZMod N ↦ ∑ j,t j) (commonBox B))

theorem residueWindowOutputs_card {h N base w : ℕ} (hw : w≤N) (B : Finset (ZMod N)) :
    (residueWindowOutputs h N base w B).card≤B.card^h := by
  classical
  apply (Finset.card_le_card_of_injOn (windowResidue N base w)
    (s:=residueWindowOutputs h N base w B)
    (t:=outputs (fun t : Fin h→ZMod N ↦ ∑ j,t j) (commonBox B))
    (fun i hi ↦ (Finset.mem_filter.mp hi).2) (windowResidue_injective hw).injOn).trans
  exact outputs_common_bound _ _

theorem integerBasis_reduces {h N base w : ℕ} (B : Finset ℤ) (S : Finset (Fin w))
    (hc : IntBasisCovers h (↑(windowIntegers base w S)) (↑B)) :
    S⊆residueWindowOutputs h N base w (intResidueList N B) := by
  classical
  intro i hi
  obtain ⟨t,ht,hs⟩ := hc ((base:ℤ)+i.val) (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  unfold residueWindowOutputs
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  apply (mem_outputs _ _ _).mpr
  refine ⟨fun j ↦ (t j:ZMod N),fun j ↦ Finset.mem_image.mpr ⟨t j,ht j,rfl⟩,?_⟩
  rw [← Int.cast_sum,hs,Int.cast_add,Int.cast_natCast,Int.cast_natCast]
  rfl

theorem subsetProbability_mono {A : Type*} [Fintype A] {m : ℕ} {E F : Finset A→Prop}
    (h : ∀ S,E S→F S) : uniformProbability A m E≤uniformProbability A m F := by
  classical
  unfold uniformProbability
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Finset.card_le_card (fun S hs ↦
    (@Finset.mem_filter _ F (fun _ ↦ Classical.propDecidable _) _ _).mpr
    ⟨(@Finset.mem_filter _ E (fun _ ↦ Classical.propDecidable _) _ _).mp hs |>.1,
    h S ((@Finset.mem_filter _ E (fun _ ↦ Classical.propDecidable _) _ _).mp hs |>.2)⟩)

theorem integer_window_probability_bound {h N base w m q : ℕ}
    (hN : 0<N) (hw0 : 0<w) (hw : w≤N) (hm : m≤w) (hq : q≤N) :
    uniformProbability (Fin w) m (fun S ↦ ∃ B : Finset ℤ,
      B.card≤q ∧ IntBasisCovers h (↑(windowIntegers base w S)) (↑B)) ≤
      (Real.exp 1*(N:ℝ)/q)^q*((q:ℝ)^h/w)^m := by
  classical
  let _ : NeZero N := ⟨hN.ne'⟩
  let _ : Nonempty (Fin w) := ⟨⟨0,hw0⟩⟩
  let C := smallLists (ZMod N) q
  have hmono : uniformProbability (Fin w) m (fun S ↦ ∃ B : Finset ℤ,
      B.card≤q ∧ IntBasisCovers h (↑(windowIntegers base w S)) (↑B)) ≤
      uniformProbability (Fin w) m (fun S ↦ ∃ B∈C,S⊆residueWindowOutputs h N base w B) := by
    apply subsetProbability_mono
    rintro S ⟨B,hB,hcov⟩
    exact ⟨intResidueList N B,mem_smallLists.mpr ((intResidueList_card N B).trans hB),
      integerBasis_reduces B S hcov⟩
  have hb := uniformProbability_union_le C (residueWindowOutputs h N base w)
    (by simpa using hm : m≤Fintype.card (Fin w)) (by positivity : 0≤(q:ℝ)^h)
    (by
      intro B hB
      have hh := (residueWindowOutputs_card (h:=h) (base:=base) hw B).trans
        (Nat.pow_le_pow_left (mem_smallLists.mp hB) h)
      exact_mod_cast hh)
  have hC := card_smallLists_le_exp (ZMod N) (by simpa [ZMod.card] using hq)
  refine hmono.trans (hb.trans ?_)
  simpa [C,ZMod.card,Fintype.card_fin] using mul_le_mul_of_nonneg_right hC
    (show 0≤(((q:ℝ)^h)/w)^m by positivity)


set_option maxHeartbeats 600000 in
/-- The probability estimate remains sharp for a fixed-width loss of
integer target positions, including the interval [2d,N]. The additional
logarithm m log 2 is negligible on the actual mJ scale. -/
theorem integer_window_probability_tendsto_zero {h base : ℕ} (hh : 2≤h) (hb : 1≤base)
    {ε : ℝ} (he0 : 0<ε) (he1 : ε<1) (N m : ℕ→ℕ)
    (H : LowerCountingRange h (fun n ↦ (N n:ℝ)) (fun n ↦ (m n:ℝ)) (fun _ ↦ 1)) :
    Tendsto (fun n ↦ uniformProbability (Fin (N n-base+1)) (m n)
      (fun S ↦ ∃ B : Finset ℤ,
        B.card≤lowerBudget h ε (N n) (m n) 1 ∧
        IntBasisCovers h (↑(windowIntegers base (N n-base+1) S)) (↑B)))
      atTop (𝓝 0) := by
  let Nr (n : ℕ) : ℝ := N n
  let mr (n : ℕ) : ℝ := m n
  let J (n : ℕ) : ℝ := lowerJ h (Nr n) (mr n) 1
  let q (n : ℕ) := lowerBudget h ε (Nr n) (mr n) 1
  let E (n : ℕ) : ℝ := lowerLogExpression h (Nr n) (mr n) 1 (q n)+mr n*Real.log 2
  have hL : Tendsto (fun n ↦ Real.log (Nr n)) atTop atTop := Real.tendsto_log_atTop.comp H.N_atTop
  have hml := log_m_div_L h hh Nr mr (fun _ ↦ 1) H.N_atTop H.m_pos H.P_pos H.P_small H.J_small
  have hmL := m_div_L_atTop h hh Nr mr H.N_atTop H.m_pos hml
  have hmat : Tendsto mr atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ hmL
    filter_upwards [H.m_pos,hL.eventually_ge_atTop 1] with n hm hn
    exact div_le_self hm.le hn
  have hmJ : Tendsto (fun n ↦ mr n*J n) atTop atTop := by
    apply tendsto_atTop_mono' _ ?_ hmat
    filter_upwards [H.m_pos,H.J_atTop.eventually_ge_atTop 1] with n hm hj
    exact le_mul_of_one_le_right hm.le hj
  have hlog := lower_count_log_limit hh he1 Nr mr (fun _ ↦ 1) H
  have hExtra : Tendsto (fun n ↦ Real.log 2/J n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop H.J_atTop
  have hElog : Tendsto (fun n ↦ E n/(mr n*J n)) atTop (𝓝 (-ε)) := by
    apply (by simpa using hlog.add hExtra : Tendsto
      (fun n ↦ lowerLogExpression h (Nr n) (mr n) 1 (q n)/(mr n*J n)+Real.log 2/J n)
      atTop (𝓝 (-ε))).congr'
    filter_upwards [H.m_pos,H.J_atTop.eventually_gt_atTop 0] with n hm hj
    change 0<mr n at hm
    change 0<J n at hj
    dsimp [E]
    field_simp [hm.ne',hj.ne']
  have hE : Tendsto E atTop atBot := by
    apply (hElog.neg_mul_atTop (neg_lt_zero.mpr he0) hmJ).congr'
    filter_upwards [H.m_pos,H.J_atTop.eventually_gt_atTop 0] with n hm hj
    change 0<mr n at hm
    change 0<J n at hj
    field_simp [hm.ne',hj.ne']
  have hmrNr : Tendsto (fun n ↦ mr n/Nr n) atTop (𝓝 0) := by
    have hc : (1:ℝ)/(h:ℝ)-1<0 := by
      have hhR : (2:ℝ)≤h := by exact_mod_cast hh
      have he := (div_lt_one (by linarith : 0<(h:ℝ))).mpr (by linarith : (1:ℝ)<h)
      linarith
    have hl : Tendsto (fun n ↦ (Real.log (mr n)/Real.log (Nr n)-1)*
      Real.log (Nr n)) atTop atBot := (hml.sub_const 1).neg_mul_atTop hc hL
    apply (Real.tendsto_exp_atBot.comp hl).congr'
    filter_upwards [H.m_pos,H.N_atTop.eventually_gt_atTop 1] with n hm hn
    change Real.exp ((Real.log (mr n)/Real.log (Nr n)-1)*Real.log (Nr n))=mr n/Nr n
    change 1<Nr n at hn
    have heq : (Real.log (mr n)/Real.log (Nr n)-1)*Real.log (Nr n)=
        Real.log (mr n)-Real.log (Nr n) := by
      field_simp [(Real.log_pos hn).ne']
    rw [heq,Real.exp_sub,Real.exp_log hm,Real.exp_log (by linarith : 0<Nr n)]
  have hqpos : Tendsto (fun n ↦ (q n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((tendsto_nat_floor_atTop (α:=ℝ)).comp
      (lowerRawBudget_atTop hh he1 Nr mr (fun _ ↦ 1) H.N_atTop H.m_pos H.P_pos
        H.P_small H.J_atTop H.J_small))
  have hqN := lowerBudget_le_N_eventually hh he1 Nr mr (fun _ ↦ 1) H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Real.tendsto_exp_atBot.comp hE)
  · filter_upwards [] with n
    unfold uniformProbability
    positivity
  · filter_upwards [H.N_atTop.eventually_ge_atTop (max 2 (2*(base:ℝ))),
      H.m_pos,hqpos.eventually_gt_atTop 0,hqN,
      hmrNr.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with n hn hm hqp hqn hmr
    let w := N n-base+1
    have hN : 0<N n := by have := (le_max_left (2:ℝ) (2*base)).trans hn; exact_mod_cast (show 0<(N n:ℝ) by linarith)
    have hbase : 2*base≤N n := by exact_mod_cast ((le_max_right _ _).trans hn)
    have hw : w≤N n := by dsimp [w]; omega
    have hw0 : 0<w := by dsimp [w];omega
    have hwR : (Nr n)/2≤(w:ℝ) := by
      have hh : N n≤2*w := by dsimp [w];omega
      exact (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by change (N n:ℝ)≤(w:ℝ)*2;exact_mod_cast (show N n≤w*2 by omega))
    have hmN : mr n≤Nr n/2 := by
      have hh := (div_lt_iff₀ (show 0<Nr n by change 0<(N n:ℝ);exact_mod_cast hN)).mp hmr
      linarith
    have hmw : m n≤w := by
      have he : (m n:ℝ)≤(w:ℝ) := hmN.trans hwR
      exact_mod_cast he
    change (q n:ℝ)≤(N n:ℝ) at hqn
    have hp := integer_window_probability_bound (h:=h) (base:=base) hN hw0 hw hmw (by exact_mod_cast hqn : q n≤N n)
    change _ ≤ Real.exp (E n)
    apply hp.trans
    have hNreal : 0<Nr n := by change 0<(N n:ℝ);exact_mod_cast hN
    have hqreal : 0<(q n:ℝ) := hqp
    have hwreal : 0<(w:ℝ) := by exact_mod_cast hw0
    have hfirst : Real.exp 1*Nr n/q n≤Real.exp 1*(h:ℝ)*Nr n/q n := by
      apply div_le_div_of_nonneg_right _ hqreal.le
      have hhR : (1:ℝ)≤h := by exact_mod_cast (show 1≤h by omega)
      nlinarith [mul_le_mul_of_nonneg_right hhR (show 0≤Real.exp 1*Nr n by positivity)]
    have hout : (q n:ℝ)^h/w≤2*((q n:ℝ)^h/Nr n) := by
      calc
        _ ≤ (q n:ℝ)^h/(Nr n/2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hwR
        _ = _ := by ring
    calc
      _ ≤ (Real.exp 1*(h:ℝ)*Nr n/q n)^q n*(2*((q n:ℝ)^h/Nr n))^m n :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hfirst _) (pow_le_pow_left₀ (by positivity) hout _) (by positivity) (by positivity)
      _ ≤ ((q n:ℝ)+1)*(Real.exp 1*(h:ℝ)*Nr n/q n)^q n*
        ((q n:ℝ)^h/Nr n)^m n*(2:ℝ)^m n := by
        rw [mul_pow]
        have he : (1:ℝ)≤(q n:ℝ)+1 := by linarith
        nlinarith [mul_le_mul_of_nonneg_right he
          (show 0≤(Real.exp 1*(h:ℝ)*Nr n/q n)^q n*(2:ℝ)^m n*((q n:ℝ)^h/Nr n)^m n by positivity)]
      _ = _ := by
        have hbase' : 0<Real.exp 1*(h:ℝ)*Nr n/q n := by positivity
        have hout' : 0<((q n:ℝ)^h/(Nr n*1)) := by positivity
        unfold E lowerLogExpression
        change _ = Real.exp (Real.log ((q n:ℝ)+1)+(q n:ℝ)*Real.log (Real.exp 1*h*Nr n/q n)+
          (m n:ℝ)*Real.log ((q n:ℝ)^h/(Nr n*1))+(m n:ℝ)*Real.log 2)
        rw [Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log (by positivity),
          Real.exp_natCast_mul,Real.exp_log hbase',Real.exp_natCast_mul,Real.exp_log hout',
          Real.exp_natCast_mul,Real.exp_log (by norm_num : (0:ℝ)<2),mul_one]

end SharpSparseBases

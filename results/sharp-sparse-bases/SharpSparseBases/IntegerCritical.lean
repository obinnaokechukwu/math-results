module
public import SharpSparseBases.IntegerUpper

/-! The literal worst-case critical two-summand constant in [1,N].
The upper direction consumes the actual generic sparse box theorem. -/
@[expose] public section
open Filter Topology Real
namespace SharpSparseBases

/-- Critical target cardinality and actual normalized sqrt/log scale. -/
noncomputable def criticalIntegerScale (N : ℕ) : ℝ :=
  (N:ℝ)^((1:ℝ)/2)*log (log (N:ℝ))/log (N:ℝ)

theorem critical_integer_upper_seq (hupper : SolvedBoxUpper 0)
    (N : ℕ→ℕ) (A : ℕ→Finset ℕ)
    (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop)
    (hA : ∀ᶠ n in atTop,∀ a∈A n,1≤a ∧ a≤N n)
    (hm : ∀ᶠ n in atTop,(A n).card=criticalTargets 2 (N n)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ B : Finset ℤ,
      IntBasisCovers 2 (↑((A n).image Int.ofNat)) (↑B) ∧
      (B.card:ℝ)≤(4+δ)*criticalIntegerScale (N n) := by
  obtain ⟨hp,hu,hus⟩ := critical_sparse_regime (h:=2) (by decide) N hN
  have hp' : ∀ᶠ n in atTop,0<(A n).card := by
    filter_upwards [hm,hp] with n hn hg; rwa [hn]
  have hu' : Tendsto (fun n ↦ primeSparseU 2 (N n) (A n).card) atTop atTop :=
    hu.congr' (hm.mono fun n hn ↦ by simp [hn])
  have hus' : Tendsto (fun n ↦ primeSparseU 2 (N n) (A n).card/log (N n:ℝ)) atTop (𝓝 0) :=
    hus.congr' (hm.mono fun n hn ↦ by simp [hn])
  have H := integer_two_upper_consumer hupper N A hN hA hp' hu' hus'
  have hs : Tendsto (fun n ↦ sparseScale 2 (N n) (criticalTargets 2 (N n))/criticalIntegerScale (N n)) atTop (𝓝 4) := by
    have hh := critical_sparse_constant (h:=2) (by decide) N hN
    norm_num at hh
    exact hh
  intro δ hδ
  let η := min (δ/10) 1
  have hη : 0<η := lt_min (by positivity) one_pos
  filter_upwards [H η hη,hm,hs.eventually (gt_mem_nhds (show (4:ℝ)<4+η by linarith)),
    hN.eventually_gt_atTop 0,(tendsto_log_atTop.comp hN).eventually_gt_atTop 1] with n hn hm' hs' hNn hL
  obtain ⟨B,hcov,hcost⟩ := hn
  have hl : 1<log (N n:ℝ) := hL
  have hR : 0<criticalIntegerScale (N n) := by unfold criticalIntegerScale; exact div_pos (mul_pos (rpow_pos_of_pos hNn _) (log_pos hl)) (by linarith)
  have hscale := (div_lt_iff₀ hR).mp hs'
  rw [hm'] at hcost
  refine ⟨B,hcov,hcost.trans ?_⟩
  have hh : (1+η)*(4+η)≤4+δ := by
    have hη1 : η≤1 := min_le_right _ _
    have hηδ : η≤δ/10 := min_le_left _ _
    nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη1)]
  exact (mul_le_mul_of_nonneg_left hscale.le (by positivity)).trans (by
    rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hh hR.le)

/-- The sequential statement implies uniform worst-case upper at every
sufficiently large integer N. The choice sequence of putative bad inputs
would contradict the sequential theorem. -/
theorem critical_integer_upper_uniform (hupper : SolvedBoxUpper 0) :
    ∀ δ : ℝ,0<δ → ∀ᶠ N : ℕ in atTop,∀ A : Finset ℕ,
      (∀ a∈A,1≤a ∧ a≤N) → A.card=criticalTargets 2 N →
      ∃ B : Finset ℤ,IntBasisCovers 2 (↑(A.image Int.ofNat)) (↑B) ∧
        (B.card:ℝ)≤(4+δ)*criticalIntegerScale N := by
  classical
  intro δ hδ
  by_contra! hbad
  have hex : ∀ n : ℕ, ∃ N : ℕ, n≤N ∧ ∃ A : Finset ℕ,
      (∀ a∈A,1≤a ∧ a≤N) ∧ A.card=criticalTargets 2 N ∧
      ¬ ∃ B : Finset ℤ,IntBasisCovers 2 (↑(A.image Int.ofNat)) (↑B) ∧
        (B.card:ℝ)≤(4+δ)*criticalIntegerScale N := by
    intro n
    by_contra! H
    apply hbad
    filter_upwards [eventually_ge_atTop n] with N hN hn
    obtain ⟨A,hA,hm,hall⟩ := hn
    obtain ⟨B,hB,hc⟩ := H N hN A hA hm
    exact (not_lt_of_ge hc) (hall B hB)
  choose N hN A hA hm hb using hex
  have hNat : Tendsto N atTop atTop := tendsto_atTop_mono hN tendsto_id
  have hNreal : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hNat
  have H := critical_integer_upper_seq hupper N A hNreal (Eventually.of_forall hA) (Eventually.of_forall hm) δ hδ
  obtain ⟨n,hn⟩ := H.exists
  exact hb n hn

/-- Genuine hard targets in the actual integer window, using arbitrary signed
integer summands; no upper premise. -/
theorem integer_critical_hard {ε : ℝ} (he0 : 0<ε) (he1 : ε<1)
    (N : ℕ→ℕ) (hN : Tendsto (fun n ↦ (N n:ℝ)) atTop atTop) :
    ∀ᶠ n in atTop,∃ A : Finset ℤ,A.card=criticalTargets 2 (N n) ∧
      (∀ a∈A,1≤a ∧ a≤(N n:ℤ)) ∧
      ∀ B : Finset ℤ,IntBasisCovers 2 (↑A) (↑B) →
        lowerBudget 2 ε (N n) (criticalTargets 2 (N n)) 1<B.card := by
  let m (n : ℕ) := criticalTargets 2 (N n)
  have H := criticalTargets_range (h:=2) (by decide) (fun n ↦ (N n:ℝ)) hN
  have Hp := integer_window_probability_tendsto_zero (h:=2) (base:=1) (by decide) (by decide) he0 he1 N m H
  have hm := criticalTargets_eventually_le (h:=2) (by decide) (fun n ↦ (N n:ℝ)) hN
  filter_upwards [Hp.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),hm,hN.eventually_ge_atTop 1] with n hp hm' hn
  have hNn : 1≤N n := by exact_mod_cast hn
  have hw : N n-1+1=N n := Nat.sub_add_cancel hNn
  have hcard : m n≤Fintype.card (Fin (N n-1+1)) := by simp [hw]; exact_mod_cast hm'
  obtain ⟨S,hS,hbad⟩ := exists_target_not_event hcard _ hp
  refine ⟨windowIntegers 1 (N n-1+1) S, (windowIntegers_card _ _ _).trans hS,?_,?_⟩
  · intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    constructor
    · change (1:ℤ)≤1+i.val; omega
    · have hi : i.val<N n := calc
        i.val<N n-1+1 := i.isLt
        _ = _ := hw
      change (1:ℤ)+i.val≤(N n:ℤ)
      omega
  · intro B hB
    by_contra! hc
    exact hbad ⟨B,hc,hB⟩

/-- For every positive tolerance there are hard critical targets at
every sufficiently large N, with the actual lower (4−δ) scale. -/
theorem critical_integer_lower_uniform :
    ∀ δ : ℝ,0<δ → ∀ᶠ N : ℕ in atTop,∃ A : Finset ℤ,
      A.card=criticalTargets 2 N ∧ (∀ a∈A,1≤a ∧ a≤(N:ℤ)) ∧
      ∀ B : Finset ℤ,IntBasisCovers 2 (↑A) (↑B) →
        (4-δ)*criticalIntegerScale N<(B.card:ℝ) := by
  intro δ hδ
  let ε := min (δ/8) (1/2)
  have hε : 0<ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hN : Tendsto (fun N : ℕ ↦ (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have H := integer_critical_hard hε hε1 id hN
  have hl := critical_two_lower_constant hε1 (fun N : ℕ ↦ (N:ℝ)) hN
  have htarget : 4-δ<4*(1-ε) := by
    have hh : ε≤δ/8 := min_le_left _ _
    linarith
  filter_upwards [H,hl.eventually (lt_mem_nhds htarget),hN.eventually_gt_atTop 0,
    (tendsto_log_atTop.comp hN).eventually_gt_atTop 1] with N hA hl hNn hL
  obtain ⟨A,hcard,hA,hhard⟩ := hA
  have hL' : 1<log (N:ℝ) := hL
  have hr : 0<criticalIntegerScale N := by
    unfold criticalIntegerScale
    exact div_pos (mul_pos (rpow_pos_of_pos hNn _) (log_pos hL')) (by linarith)
  have hq : (4-δ)*criticalIntegerScale N<(lowerBudget 2 ε N (criticalTargets 2 N) 1:ℝ) :=
    (lt_div_iff₀ hr).mp hl
  exact ⟨A,hcard,hA,fun B hB ↦ hq.trans (by exact_mod_cast hhard B hB)⟩

end SharpSparseBases

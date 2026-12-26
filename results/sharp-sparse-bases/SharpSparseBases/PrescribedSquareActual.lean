module
public import SharpSparseBases.PrescribedSquareExample
public import SharpSparseBases.IntegerCritical
public import SharpSparseBases.SparseFullUpperBridge

/-! Actual full Latin square prescribed-column example. -/
@[expose] public section
open Filter Topology Real
open scoped BigOperators
namespace SharpSparseBases
open WeightedAsymptotic

/-- Actual critical target list in any full Latin square: with at most
floor(sqrt N/(log N)^a) columns, the row cost has source constant
2(1+a). -/
theorem prescribed_square_upper_seq (a : ℝ) (ha : 1≤a) (N : ℕ→ℕ)
    (hNp : ∀ n,0<N n)
    (T : ∀ n,LatinTable (fun _ : Fin 2=>Fin (N n)) (Fin (N n)))
    (S : ∀ n,Finset (Fin (N n)))
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    (hS : ∀ᶠ n in atTop,(S n).card=criticalTargets 2 (N n)) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∃ B : Box (fun _ : Fin 2=>Fin (N n)),
      Covers (T n).map B (S n) ∧ (B 1).card≤squareColumnCap a (N n) ∧
      ((B 0).card:ℝ)≤(2*(1+a)+δ)*criticalIntegerScale (N n) := by
  classical
  let _ : ∀ n,Nonempty (Fin (N n)) := fun n=>⟨⟨0,hNp n⟩⟩
  let X (n : ℕ) := Fin (N n)
  let Z (n : ℕ) (_ : Fin 0) := Fin (N n)
  let C (n : ℕ) := ↥(S n)
  let m (n : ℕ) : ℝ := Fintype.card (C n)
  let t (_ : Fin 1) (n : ℕ) : ℝ := squareColumnCap a (N n)
  let T' (n : ℕ) : SolvedTable (X n) (C n) (Z n) (Fin (N n)) :=
    latinRestrictedTable (T n) (Function.Embedding.refl _) (fun _=>Function.Embedding.refl _) ⟨Subtype.val,Subtype.val_injective⟩
  let E (n : ℕ) (c : C n) := solvedGrid (T' n) c
  let μ (n : ℕ) (c : C n) := Classical.choose (solvedGrid_uniform_collision (T' n) c)
  have hμ (n : ℕ) (c : C n) : RequestMass (E n c) (μ n c) :=
    (Classical.choose_spec (solvedGrid_uniform_collision (T' n) c)).1
  have hcoll : ∀ᶠ n in atTop,∀ c i,collisionProbability
    (fun j=>gridDelete (X:=X n) (Y:=Fin (N n)) (Z:=Z n) j) (E n c) (μ n c) i≤
      1/((Fintype.card (X n):ℝ)*Fintype.card (GridTuple (Z n))) := by
    filter_upwards [] with n c i
    have hh := (Classical.choose_spec (solvedGrid_uniform_collision (T' n) c)).2 i
    change collisionProbability _ _ _ _≤_
    rw [hh]
    simp [GridTuple]
  have hm : ∀ᶠ n in atTop,m n=(criticalTargets 2 (N n):ℝ) := by
    filter_upwards [hS] with n hn; simp [m,C,hn]
  have H0 := (square_budget_range a ha (fun n=>(N n:ℝ)) hN).1
  have H : BudgetRange (d:=0) (fun n=>(N n:ℝ)) m t := by
    obtain ⟨hN',hLog,ht,hl,hs,hcap⟩ := H0
    have hLog' : LogScale (fun n=>(N n:ℝ)) m (1/(0+2:ℕ)) :=
      ⟨by filter_upwards [hm,hLog.1] with n hn hp; rwa [hn],
       hLog.2.congr' (hm.mono fun n hn=>by simp [hn])⟩
    refine ⟨hN',hLog',ht,hl.congr' (hm.mono fun n hn=>by simp [hn,t]),
      hs.congr' (hm.mono fun n hn=>by simp [hn,t]),?_⟩
    exact hcap.congr' (hm.mono fun n hn=>by simp [hn,t])
  have hR : LogScale (fun n=>(N n:ℝ)) (fun n=>(N n:ℝ)) 1 := LogScale.self hN
  have hQ : LogScale (fun n=>(N n:ℝ)) (fun _=>1) 0 := LogScale.const hN one_pos
  have hΔsmall : Tendsto (fun n=>log 1/budgetLambda (d:=0) (N n) (m n) (fun i=>t i n)) atTop (𝓝 0) := by simp
  have hcov := prescribed_budget_upper (d:=0) (fun n=>(N n:ℝ)) m (fun n=>(N n:ℝ)) (fun _=>1) (fun _=>1) t H
    (Eventually.of_forall fun _=>le_rfl) hΔsmall hR hQ N X C Z E μ (fun _=>rfl) (fun _=>rfl)
    (fun n=>by simp [X]) (Eventually.of_forall fun n=>by simp [X])
    (Eventually.of_forall fun n i=>Fin.elim0 i) hμ hcoll
  have hscale := square_budget_row_constant a ha (fun n=>(N n:ℝ)) hN
  intro δ hδ
  let K := 2*(1+a)
  let η := min 1 (δ/(4*(K+1)))
  have hK : 0<K := by unfold K; linarith
  have hη : 0<η := lt_min one_pos (by positivity)
  filter_upwards [hcov η hη,hm,hscale.eventually (gt_mem_nhds (show 2*(1+a)<2*(1+a)+η by linarith)),
    hN.eventually_gt_atTop 0,(tendsto_log_atTop.comp hN).eventually_gt_atTop 1] with n hB hm' hs hNn hL
  obtain ⟨B,hB,hrow,_,hcol⟩ := hB
  let B' : Box (fun _ : Fin 2=>Fin (N n)) := assembledBox B.rows B.middle B.last
  refine ⟨B',?_,?_,?_⟩
  · apply assembledBox_covers (T n) (S n) B.rows B.middle B.last
    intro c
    obtain ⟨⟨x,z,y⟩,hp,hmeet⟩ := hB c (Finset.mem_univ _)
    exact ⟨x,hmeet.1,z,hmeet.2.1,(mem_solvedGrid _ _ _ _ _).mp hp ▸ hmeet.2.2⟩
  · change B.last.card≤squareColumnCap a (N n)
    change (B.last.card:ℝ)≤(squareColumnCap a (N n):ℝ) at hcol
    exact_mod_cast hcol
  · change (B.rows.card:ℝ)≤(K+δ)*criticalIntegerScale (N n)
    have hl : 1<log (N n:ℝ) := hL
    have hr : 0<criticalIntegerScale (N n) := by
      unfold criticalIntegerScale
      exact div_pos (mul_pos (rpow_pos_of_pos hNn _) (log_pos hl)) (by linarith)
    have hh := (div_lt_iff₀ hr).mp hs
    have hrow' : (B.rows.card:ℝ)≤(1+η)*(2*(criticalTargets 2 (N n):ℝ)*
      budgetLambda (d:=0) (N n) (criticalTargets 2 (N n)) (fun _=>squareColumnCap a (N n))/log (N n:ℝ)) := by
      rw [hm'] at hrow
      unfold t at hrow
      norm_num at hrow
      convert hrow using 1
      ring
    have hcoef : (1+η)*(K+η)≤K+δ := by
      have hη1 : η≤1 := min_le_left _ _
      have hηδ : η≤δ/(4*(K+1)) := min_le_right _ _
      have hh := (le_div_iff₀ (show 0<4*(K+1) by positivity)).mp hηδ
      nlinarith [mul_nonneg hη.le (sub_nonneg.mpr hη1)]
    refine hrow'.trans ((mul_le_mul_of_nonneg_left hh.le (by positivity)).trans ?_)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoef hr.le

/-- Uniform upper for every critical target set, not merely a fixed
sequence. A bad-target sequence would contradict the literal sequential
upper. -/
theorem prescribed_square_upper_uniform (a : ℝ) (ha : 1≤a) (N : ℕ→ℕ)
    (hNp : ∀ n,0<N n)
    (T : ∀ n,LatinTable (fun _ : Fin 2=>Fin (N n)) (Fin (N n)))
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop) :
    ∀ δ : ℝ,0<δ → ∀ᶠ n in atTop,∀ S : Finset (Fin (N n)),
      S.card=criticalTargets 2 (N n) →
      ∃ B : Box (fun _ : Fin 2=>Fin (N n)),Covers (T n).map B S ∧
        (B 1).card≤squareColumnCap a (N n) ∧
        ((B 0).card:ℝ)≤(2*(1+a)+δ)*criticalIntegerScale (N n) := by
  classical
  intro δ hδ
  let good (n : ℕ) (S : Finset (Fin (N n))) : Prop :=
    ∃ B : Box (fun _ : Fin 2=>Fin (N n)),Covers (T n).map B S ∧
        (B 1).card≤squareColumnCap a (N n) ∧
        ((B 0).card:ℝ)≤(2*(1+a)+δ)*criticalIntegerScale (N n)
  let bad (n : ℕ) := ∃ S : Finset (Fin (N n)),S.card=criticalTargets 2 (N n) ∧ ¬good n S
  have hchoose (n : ℕ) :
      ∃ S : Finset (Fin (N n)),
        ((∃ S : Finset (Fin (N n)),S.card=criticalTargets 2 (N n))→S.card=criticalTargets 2 (N n)) ∧
        (bad n→¬good n S) := by
    by_cases hb : bad n
    · obtain ⟨S,hS,hbad⟩ := hb
      exact ⟨S,fun _=>hS,fun _=>hbad⟩
    · by_cases hs : ∃ S : Finset (Fin (N n)),S.card=criticalTargets 2 (N n)
      · obtain ⟨S,hS⟩ := hs
        exact ⟨S,fun _=>hS,fun h=>False.elim (hb h)⟩
      · exact ⟨∅,fun h=>False.elim (hs h),fun h=>False.elim (hb h)⟩
  let S (n : ℕ) := Classical.choose (hchoose n)
  have hS : ∀ᶠ n in atTop,(S n).card=criticalTargets 2 (N n) := by
    filter_upwards [criticalTargets_eventually_le (h:=2) (by decide) (fun n=>(N n:ℝ)) hN] with n hn
    have hcard : criticalTargets 2 (N n)≤(Finset.univ : Finset (Fin (N n))).card := by
      simp; exact_mod_cast hn
    obtain ⟨U,_,_,hU⟩ := Finset.exists_subsuperset_card_eq (s:=∅) (t:=Finset.univ)
      (Finset.empty_subset _) (by simp : (∅ : Finset (Fin (N n))).card≤criticalTargets 2 (N n)) hcard
    exact (Classical.choose_spec (hchoose n)).1 ⟨U,hU⟩
  filter_upwards [prescribed_square_upper_seq a ha N hNp T S hN hS δ hδ] with n hn
  intro A hA
  by_contra hbad
  exact ((Classical.choose_spec (hchoose n)).2 ⟨A,hA,hbad⟩) hn

end SharpSparseBases

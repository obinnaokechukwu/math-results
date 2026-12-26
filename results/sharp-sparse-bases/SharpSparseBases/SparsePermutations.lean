module
public import SharpSparseBases.SparseFullActual
public import SharpSparseBases.WeightedRobustApplications
public import SharpSparseBases.FiniteFiftyConclusions

/-! # Actual permutation requests: overlap between requests is allowed. -/
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
universe u
abbrev NoMiddle := fun _ : Fin 0=>PUnit

/-- Each actual permutation graph has exactly N cells. -/
def permutationCells {N : ℕ} (perm : Equiv.Perm (Fin N)) :
    Finset (GridCell (Fin N) (Fin N) NoMiddle) :=
  Finset.univ.image (fun x=>(x,fun i=>Fin.elim0 i,perm x))

theorem permutationCells_card {N : ℕ} (perm : Equiv.Perm (Fin N)) :
    (permutationCells perm).card=N := by
  rw [permutationCells,Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.fst h)]
  simp

theorem permutationCells_projection_injective {N : ℕ} (perm : Equiv.Perm (Fin N))
    (i : Fin 2) :
    Set.InjOn (gridDelete (X:=Fin N) (Y:=Fin N) (Z:=NoMiddle) i) (permutationCells perm) := by
  classical
  intro p hp q hq h
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hq
  have he : x=y := by
    fin_cases i
    · apply perm.injective
      have ht := congrFun h ⟨1,by decide⟩
      change gridCellTuple (X:=Fin N) (Y:=Fin N) (Z:=NoMiddle) (x,fun i=>Fin.elim0 i,perm x) (Fin.last 1)=
        gridCellTuple (y,fun i=>Fin.elim0 i,perm y) (Fin.last 1) at ht
      simpa only [gridCellTuple_last,Sum.inr.injEq,Sum.inl.injEq] using ht
    · have ht := congrFun h ⟨0,by decide⟩
      simpa [gridDelete,deleteCoordinate,gridCellTuple] using ht
  subst y
  rfl

theorem permutations_critical_upper (N : ℕ→ℕ) (hNpos : ∀ n,0<N n)
    (hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop)
    (perm : ∀ n,Fin (criticalTargets 2 (N n))→Equiv.Perm (Fin (N n))) :
    ∀ ε : ℝ,0<ε→∀ᶠ n in atTop,∃ R C : Finset (Fin (N n)),
      (∀ a,∃ x∈R,perm n a x∈C) ∧
      ((R.card:ℝ)+C.card)≤(4+ε)*criticalScale 2 (N n) := by
  classical
  let m (n : ℕ) := criticalTargets 2 (N n)
  let E (n : ℕ) (a : Fin (m n)) := permutationCells (perm n a)
  let μ (n : ℕ) (a : Fin (m n)) := uniformRequestMass (E n a)
  let _ : ∀ n,Nonempty (Fin (N n)) := fun n=>⟨⟨0,hNpos n⟩⟩
  have H := criticalTargets_range (by decide : 2≤2) (fun n=>(N n:ℝ)) hN
  have hlog : Tendsto (fun n=>log (Fintype.card (Fin (N n)):ℝ)/log (N n:ℝ)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hN.eventually_gt_atTop 1] with n hn
    simp [div_self (log_pos hn).ne']
  have hp : ∀ᶠ n in atTop,0<Fintype.card (Fin (m n)) := by
    filter_upwards [H.m_pos] with n hn
    simp only [Fintype.card_fin];exact_mod_cast hn
  have heq : ∀ᶠ n in atTop,lowerJ 2 (N n) (m n) 1=2*primeSparseU 2 (N n) (m n) := by
    filter_upwards [hN.eventually_gt_atTop 1,H.m_pos] with n hn hm
    rw [lowerJ_eq_h_sparseU (by decide) hn hm]
    rfl
  have hu : Tendsto (fun n=>primeSparseU 2 (N n) (m n)) atTop atTop := by
    apply (H.J_atTop.const_mul_atTop (by norm_num : 0<(1/2:ℝ))).congr'
    filter_upwards [heq] with n hn
    change (1/2:ℝ)*lowerJ 2 (N n) (m n) 1=_
    rw [hn];ring
  have hus : Tendsto (fun n=>primeSparseU 2 (N n) (m n)/log (N n:ℝ)) atTop (𝓝 0) := by
    have ht := H.J_small.const_mul (1/2:ℝ)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [heq] with n hn
    change (1/2:ℝ)*(lowerJ 2 (N n) (m n) 1/log (N n:ℝ))=_
    rw [hn];ring
  have hμ : ∀ n a,RequestMass (E n a) (μ n a) := by
    intro n a
    apply uniformRequestMass_valid
    apply Finset.card_pos.mp
    rw [permutationCells_card]
    exact hNpos n
  have hcoll : ∀ᶠ n in atTop,∀ a i,collisionProbability
      (fun j=>gridDelete (X:=Fin (N n)) (Y:=Fin (N n)) (Z:=NoMiddle) j) (E n a) (μ n a) i≤
      1/((Fintype.card (Fin (N n)):ℝ)*Fintype.card (GridTuple NoMiddle)) := by
    filter_upwards [] with n
    intro a i
    have hE : (E n a).Nonempty := Finset.card_pos.mp (by unfold E;rw [permutationCells_card];exact hNpos n)
    have hb := uniformRequest_bounded_collision
      (fun j=>gridDelete (X:=Fin (N n)) (Y:=Fin (N n)) (Z:=NoMiddle) j)
      (E n a) hE 1 (by
        intro j p
        apply Finset.card_le_one.mpr
        intro x hx y hy
        obtain ⟨hx,hxp⟩ := Finset.mem_filter.mp hx
        obtain ⟨hy,hyp⟩ := Finset.mem_filter.mp hy
        exact permutationCells_projection_injective (perm n a) j hx hy (hxp.trans hyp.symm)) i
    simpa [μ,E,permutationCells_card,GridTuple] using hb
  intro ε he
  let δ := min (ε/16) (1/4)
  have hd : 0<δ := by unfold δ;positivity
  have hδ : δ≤ε/16 := min_le_left _ _
  have hδ1 : δ≤1/4 := min_le_right _ _
  have hup := robust_relation_upper (d:=0) N (fun n=>Fin (N n)) (fun n=>Fin (m n))
    (fun _=>NoMiddle) E μ hNpos (by intro n; exact ⟨by simp,fun i=>Fin.elim0 i⟩)
    hN hlog (fun i=>Fin.elim0 i) hp (by simpa using hu) (by simpa using hus)
    1 le_rfl hμ hcoll δ hd
  have hratio := critical_sparseValue_ratio (by decide : 2≤2) (fun n=>(N n:ℝ)) hN
  have hR : Tendsto (fun n=>sparseValue 2 (N n) (m n)/criticalScale 2 (N n)) atTop (𝓝 (4:ℝ)) := by norm_num [m] at hratio ⊢; exact hratio
  filter_upwards [hup,hR.eventually (gt_mem_nhds (show (4:ℝ)<4+ε/4 by linarith)),
    hN.eventually_gt_atTop (exp 1)] with n hn hratio hnN
  obtain ⟨B,hB,hcost⟩ := hn
  have hscale : 0<criticalScale 2 (N n) := by
    have hNp : 0<(N n:ℝ) := by exact_mod_cast hNpos n
    have hL : 1<log (N n:ℝ) := (lt_log_iff_exp_lt hNp).mpr hnN
    have hll : 0<log (log (N n:ℝ)) := log_pos hL
    unfold criticalScale
    exact div_pos (mul_pos (rpow_pos_of_pos hNp _) hll) (by linarith)
  have hV : sparseValue 2 (N n) (m n)≤(4+ε/4)*criticalScale 2 (N n) := (div_le_iff₀ hscale).mp hratio.le
  have hscalar : (1+δ)*(4+ε/4)≤4+ε := by
    nlinarith [mul_nonneg (show 0≤ε by linarith) (show 0≤1/4-δ by linarith)]
  refine ⟨B.rows,B.last,?_,?_⟩
  · intro a
    obtain ⟨p,hp,hm⟩ := hB a (Finset.mem_univ _)
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨x,hm.1,hm.2.2⟩
  · have hcost' : ((B.rows.card:ℝ)+B.last.card)≤(1+δ)*sparseValue 2 (N n) (m n) := by
      simpa [GridBox.cost,sparseScale,sparseValue,primeSparseU,sparseU,rootScale,m] using hcost
    exact hcost'.trans ((mul_le_mul_of_nonneg_left hV (by positivity)).trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right hscalar hscale.le))

/-- The permutations x↦x⁻¹a express literal multiplication-table
requests. Hard Latin target sets yield hard families of permutations. -/
def groupRequestPermutation {G : Type u} [Group G] (a : G) : Equiv.Perm G where
  toFun x := x⁻¹*a
  invFun y := a*y⁻¹
  left_inv x := by simp
  right_inv y := by simp

theorem permutations_critical_lower_of_groups {ε : ℝ} (he0 : 0<ε) (he1 : ε<1)
    (G : ℕ→Type u) [∀ n,Group (G n)] [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)]
    (hN : Tendsto (fun n=>(Fintype.card (G n):ℝ)) atTop atTop) :
    ∀ᶠ n in atTop,∃ perms : Fin (criticalTargets 2 (Fintype.card (G n)))→Equiv.Perm (G n),
      ∀ R C : Finset (G n),(∀ a,∃ x∈R,perms a x∈C)→
        lowerBudget 2 ε (Fintype.card (G n)) (criticalTargets 2 (Fintype.card (G n))) 1<R.card+C.card := by
  classical
  let N : ℕ→ℝ := fun n=>Fintype.card (G n)
  let m : ℕ→ℕ := fun n=>criticalTargets 2 (N n)
  have H := criticalTargets_range (by decide : 2≤2) N hN
  have hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n) := by
    filter_upwards [criticalTargets_eventually_le (by decide : 2≤2) N hN] with n hn
    unfold m N at *;exact_mod_cast hn
  have hl := generic_box_lower_probability (by decide : 2≤2) he0 he1 G m
    (fun n=>(groupLatinTable (G n) 2).map) hm H
  filter_upwards [hl.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1)),hm] with n hn hmn
  obtain ⟨S,hS,hbad⟩ := exists_target_not_event hmn _ hn
  let f : ↥S≃Fin (m n) := (Fintype.equivFin _).trans (finCongr (by rw [Fintype.card_coe,hS]))
  let perms (a : Fin (m n)) := groupRequestPermutation ((f.symm a).val)
  refine ⟨perms,?_⟩
  intro R C hcover
  by_contra! hcost
  apply hbad
  refine ⟨FiniteFifty.pairBox R C,?_,?_⟩
  · rw [FiniteFifty.pairBox_cost]
    exact hcost
  · intro a ha
    let j := f ⟨a,ha⟩
    obtain ⟨x,hx,hy⟩ := hcover j
    have hya : x⁻¹*a∈C := by simpa [perms,j,groupRequestPermutation] using hy
    let t : Fin 2→G n := Fin.cons x (fun _=>x⁻¹*a)
    refine (mem_outputs (groupLatinTable (G n) 2).map (FiniteFifty.pairBox R C) a).mpr ⟨t,?_,?_⟩
    · intro i;fin_cases i
      · simpa [t,FiniteFifty.pairBox] using hx
      · simpa [t,FiniteFifty.pairBox] using hya
    · change groupProduct t=a
      rw [groupProduct_cons,groupProduct_cons]
      simp [t,groupProduct]

end SharpSparseBases

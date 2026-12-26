module
public import SharpSparseBases.SparseFullTableConclusions
public import SharpSparseBases.PrimeConsumers

/-! # Transfer actual restricted solved-table upper to full Latin tables. -/
@[expose] public section
namespace SharpSparseBases
open Real Filter Topology
universe u v

/-- Relabel both symbols and axes, with actual literal coordinate bijectivity. -/
def latinRelabel {h : ℕ} {G : Type u} {A : Type v}
    (T : LatinTable (fun _ : Fin h=>G) G) (f : G≃A) (σ : Equiv.Perm (Fin h)) :
    LatinTable (fun _ : Fin h=>A) A where
  map t := f (T.map (fun i=>f.symm (t (σ i))))
  coordinate_bijective i t := by
    classical
    let j := σ.symm i
    let q : Fin h→G := fun i=>f.symm (t (σ i))
    have he : (fun x : A=>f (T.map (fun l=>f.symm ((Function.update t i x) (σ l))))) =
        fun x=>f (T.map (Function.update q j (f.symm x))) := by
      funext x
      congr 2
      ext l
      by_cases hl : l=j
      · subst l
        simp [j]
      · have hne : σ l≠i := fun h=>hl (by unfold j;exact σ.injective (h.trans (σ.apply_symm_apply i).symm))
        simp [Function.update_of_ne hne,Function.update_of_ne hl,q]
    rw [he]
    exact f.bijective.comp ((T.coordinate_bijective j q).comp f.symm.bijective)

/-- Actual selected row, intermediate and last lists arranged on h=e+2 axes. -/
def assembledBox {e : ℕ} {G : Type u} (R : Finset G) (B : Box (fun _ : Fin e=>G)) (Y : Finset G) :
    Box (fun _ : Fin (e+2)=>G) :=
  Fin.cons R (Fin.snoc B Y)

theorem assembledBox_cost {e : ℕ} {G : Type u} (R : Finset G) (B : Box (fun _ : Fin e=>G)) (Y : Finset G) :
    (unitCost (assembledBox R B Y):ℝ)=(R.card:ℝ)+(∑ i,(B i).card)+Y.card := by
  unfold unitCost
  rw [Fin.sum_univ_succ]
  simp only [assembledBox,Fin.cons_zero,Fin.cons_succ]
  rw [Fin.sum_univ_castSucc]
  simp
  ring

theorem assembledBox_other {e : ℕ} {G : Type u} (R : Finset G) (B : Box (fun _ : Fin e=>G)) (Y : Finset G) :
    (otherCost 0 (assembledBox R B Y):ℝ)=(∑ i,((B i).card:ℝ))+Y.card := by
  have h := (weighted_side_split 0 1 (assembledBox R B Y)).2
  have hh := assembledBox_cost R B Y
  rw [h,Nat.cast_add] at hh
  change (R.card:ℝ)+(otherCost 0 (assembledBox R B Y):ℝ)=_ at hh
  push_cast at hh
  linarith

/-- The selected lists really cover the original symbols, by the exact
solve-last specification, not by a synthetic output relation. -/
theorem assembledBox_covers {e : ℕ} {G : Type u} [Nonempty G] [DecidableEq G]
    (T : LatinTable (fun _ : Fin (e+2)=>G) G) (S : Finset G)
    (R : Finset G) (B : Box (fun _ : Fin e=>G)) (Y : Finset G)
    (hcov : ∀ a : ↥S,∃ x∈R,∃ z : Tuple (fun _ : Fin e=>G),
      (∀ i,z i∈B i) ∧
      (latinRestrictedTable T (Function.Embedding.refl G)
        (fun _=>Function.Embedding.refl G) ⟨Subtype.val,Subtype.val_injective⟩).F x a z∈Y) :
    Covers T.map (assembledBox R B Y) S := by
  classical
  intro a ha
  obtain ⟨x,hx,z,hz,hy⟩ := hcov ⟨a,ha⟩
  let y := (latinRestrictedTable T (Function.Embedding.refl G)
    (fun _=>Function.Embedding.refl G) ⟨Subtype.val,Subtype.val_injective⟩).F x ⟨a,ha⟩ z
  let t := Function.update (latinBaseTuple (Function.Embedding.refl G)
    (fun _=>Function.Embedding.refl G) x z) (Fin.last (e+1)) y
  refine (mem_outputs T.map (assembledBox R B Y) a).mpr ⟨t,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simpa [t,latinBaseTuple,assembledBox] using hx
    · refine Fin.lastCases ?_ (fun l=>?_) j
      · simpa [t,assembledBox,y] using hy
      · have hn : l.castSucc.succ≠Fin.last (e+1) := by intro he;have hh:=congrArg Fin.val he;simp at hh;omega
        simpa [t,Function.update_of_ne hn,assembledBox,latinBaseTuple] using hz l
  · exact latinRestrictedTable_spec T (Function.Embedding.refl G)
      (fun _=>Function.Embedding.refl G) ⟨Subtype.val,Subtype.val_injective⟩ x ⟨a,ha⟩ z

/-- A uniform statement follows from arbitrary varying actual target sets.
A violating sequence would be selected at every violating index. -/
theorem uniform_targets_from_sequences (G : ℕ→Type u) [∀ n,Fintype (G n)]
    (m : ℕ→ℕ) (Good : ∀ n,Finset (G n)→Prop)
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (hseq : ∀ S : ∀ n,Finset (G n), (∀ᶠ n in atTop,(S n).card=m n)→
      ∀ᶠ n in atTop,Good n (S n)) :
    ∀ᶠ n in atTop,∀ S : Finset (G n),S.card=m n→Good n S := by
  classical
  let Bad (n : ℕ) := ∃ S : Finset (G n),S.card=m n ∧ ¬Good n S
  let S (n : ℕ) : Finset (G n) := if h : Bad n then Classical.choose h else
    if hn : m n≤Fintype.card (G n) then Classical.choose (Finset.exists_subset_card_eq
      (s:=Finset.univ) (by simpa using hn)) else ∅
  have hS : ∀ᶠ n in atTop,(S n).card=m n := by
    filter_upwards [hm] with n hn
    unfold S
    split
    · rename_i h
      exact (Classical.choose_spec h).1
    · exact (Classical.choose_spec (Finset.exists_subset_card_eq (s:=Finset.univ) (by simpa using hn))).2
  filter_upwards [hseq S hS] with n hn
  intro U hU
  by_contra hbad
  have h : Bad n := ⟨U,hU,hbad⟩
  unfold S at hn
  rw [dite_eq_left h] at hn
  exact (Classical.choose_spec h).2 hn

/-- Undo relabeling and axis permutation, preserving paid costs and coverage. -/
theorem undo_latin_relabel {h : ℕ} {G : Type u} {A : Type v}
    [DecidableEq G] [DecidableEq A]
    (T : LatinTable (fun _ : Fin h=>G) G) (f : G≃A) (σ : Equiv.Perm (Fin h))
    (row : Fin h) (S : Finset G) (B : Box (fun _ : Fin h=>A))
    (hcov : Covers (latinRelabel T f σ).map B (S.map f.toEmbedding)) :
    ∃ C : Box (fun _ : Fin h=>G),Covers T.map C S ∧
      unitCost C=unitCost B ∧ otherCost row C=otherCost (σ row) B := by
  classical
  let C (i : Fin h) := (B (σ i)).map f.symm.toEmbedding
  refine ⟨C,?_,?_,?_⟩
  · intro a ha
    obtain ⟨t,ht,he⟩ := (mem_outputs (latinRelabel T f σ).map B (f a)).mp
      (hcov (Finset.mem_map.mpr ⟨a,ha,rfl⟩))
    refine (mem_outputs T.map C a).mpr ⟨fun i=>f.symm (t (σ i)),?_,?_⟩
    · intro i
      exact Finset.mem_map.mpr ⟨t (σ i),ht _,rfl⟩
    · exact f.injective he
  · unfold unitCost C
    simp only [Finset.card_map]
    exact Equiv.sum_comp σ (fun i=>(B i).card)
  · have he : unitCost C=unitCost B := by
      unfold unitCost C
      simp only [Finset.card_map]
      exact Equiv.sum_comp σ (fun i=>(B i).card)
    have hC := (weighted_side_split row 1 C).2
    have hB := (weighted_side_split (σ row) 1 B).2
    have hcard : (C row).card=(B (σ row)).card := Finset.card_map _
    omega

/-- Literal source solved-table theorem on each arbitrary target sequence;
full alphabet is relabeled to Fin(card), so no universe restriction remains. -/
theorem fullLatins_of_solved_upper {e : ℕ} (hupper : SolvedBoxUpper e)
    (G : ℕ→Type u) [∀ n,Fintype (G n)] [∀ n,DecidableEq (G n)] [∀ n,Nonempty (G n)]
    (m : ℕ→ℕ) (T : ∀ n,LatinTable (fun _ : Fin (e+2)=>G n) (G n))
    (hm : ∀ᶠ n in atTop,m n≤Fintype.card (G n))
    (H : LowerCountingRange (e+2) (fun n=>(Fintype.card (G n):ℝ)) (fun n=>(m n:ℝ)) (fun _=>1)) :
    FullSparseUpper (e+2) G m (fun n=>(T n).map) := by
  classical
  intro row ε he
  apply uniform_targets_from_sequences G m _
    hm
  intro S hS
  let N (n : ℕ) := Fintype.card (G n)
  let f (n : ℕ) : G n≃Fin (N n) := Fintype.equivFin _
  let σ : Equiv.Perm (Fin (e+2)) := Equiv.swap row 0
  let T' (n : ℕ) := latinRelabel (T n) (f n) σ
  let A (n : ℕ) := (S n).map (f n).toEmbedding
  let _ : ∀ n,Nonempty (Fin (N n)) := fun n=>⟨⟨0,Fintype.card_pos⟩⟩
  let Rtable (n : ℕ) : SolvedTable (Fin (N n)) (↥(A n))
      (fun _ : Fin e=>Fin (N n)) (Fin (N n)) :=
    latinRestrictedTable (T' n) (Function.Embedding.refl _) (fun _=>Function.Embedding.refl _)
      ⟨Subtype.val,Subtype.val_injective⟩
  have hN : Tendsto (fun n=>(N n:ℝ)) atTop atTop := H.N_atTop
  have hc : ∀ᶠ n in atTop,Fintype.card (↥(A n))=m n := by
    filter_upwards [hS] with n hn
    rw [Fintype.card_coe,show A n=(S n).map (f n).toEmbedding by rfl,Finset.card_map,hn]
  have hlog : Tendsto (fun n=>log (N n:ℝ)/log (N n:ℝ)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hN.eventually_gt_atTop 1] with n hn
    rw [div_self (log_pos hn).ne']
  have huJ : ∀ᶠ n in atTop,lowerJ (e+2) (N n) (m n) 1 =
      ((e+2:ℕ):ℝ)*primeSparseU (e+2) (N n) (Fintype.card (↥(A n))) := by
    filter_upwards [H.N_atTop.eventually_gt_atTop 1,H.m_pos,hc] with n hn hmn hcn
    rw [hcn,lowerJ_eq_h_sparseU (by omega) hn hmn]
    rfl
  have hU : Tendsto (fun n=>primeSparseU (e+2) (N n) (Fintype.card (↥(A n)))) atTop atTop := by
    have ht := H.J_atTop.const_mul_atTop (show 0<((e+2:ℕ):ℝ)⁻¹ by positivity)
    apply ht.congr'
    filter_upwards [huJ] with n hn
    change ((e+2:ℕ):ℝ)⁻¹*lowerJ (e+2) (N n) (m n) 1=_
    rw [hn,←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  have hUs : Tendsto (fun n=>primeSparseU (e+2) (N n) (Fintype.card (↥(A n)))/log (N n:ℝ)) atTop (𝓝 0) := by
    have ht := H.J_small.const_mul (((e+2:ℕ):ℝ)⁻¹)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards [huJ] with n hn
    change ((e+2:ℕ):ℝ)⁻¹*(lowerJ (e+2) (N n) (m n) 1/log (N n:ℝ))=_
    rw [hn,←mul_div_assoc,←mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  have hpos : ∀ᶠ n in atTop,0<Fintype.card (↥(A n)) := by
    filter_upwards [H.m_pos,hc] with n hn hcn
    rw [hcn];exact_mod_cast hn
  have hAperture : ∀ᶠ n in atTop,Fintype.card (Fin (N n))≤N n ∧
      ∀ i : Fin e,Fintype.card (Fin (N n))≤N n := Filter.Eventually.of_forall (by simp)
  have hx : Tendsto (fun n=>log (Fintype.card (Fin (N n)):ℝ)/log (N n:ℝ)) atTop (𝓝 1) := by simpa using hlog
  have hf := hupper N (fun n=>Fin (N n)) (fun n=>↥(A n)) (fun n _=>Fin (N n))
    Rtable hN hAperture hx (fun _=>hx) hpos hU hUs ε he
  filter_upwards [hf,hc] with n hn hcn
  obtain ⟨R,B,Y,hcov,htotal,hother⟩ := hn
  let D := assembledBox R B Y
  have hD : Covers (T' n).map D (A n) := assembledBox_covers _ _ _ _ _ hcov
  obtain ⟨C,hC,hCcost,hCother⟩ := undo_latin_relabel (T n) (f n) σ row (S n) D hD
  have heq : sparseScale (e+2) (N n) (Fintype.card (↥(A n)))=
      sparseValue (e+2) (Fintype.card (G n)) (m n) := by rw [hcn];rfl
  refine ⟨C,hC,?_,?_⟩
  · rw [hCcost,assembledBox_cost,←heq]
    push_cast
    exact htotal
  · rw [hCother,show σ row=0 by simp [σ],assembledBox_other,←heq]
    exact hother

end SharpSparseBases

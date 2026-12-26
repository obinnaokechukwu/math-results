module
public import SharpSparseBases.WeightedGridMoments
import Mathlib.Tactic

/-! # Greedy lower count for disjoint ordered collision lists -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u
section General
variable {A : Type u} [Fintype A] [DecidableEq A]
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def collisionPrefixes (S : Finset A) (bad : A→A→Prop) (n : ℕ) :
    Finset (Fin n→A) :=
  Finset.univ.filter (fun p=>(∀ t,p t∈S) ∧ ∀ t t',t<t'→¬bad (p t) (p t'))

noncomputable def collisionAvailable (S : Finset A) (bad : A→A→Prop) {n : ℕ}
    (p : Fin n→A) : Finset A :=
  S.filter (fun x=>∀ t,¬bad (p t) x)

omit [Fintype A] in
theorem collisionAvailable_card (S : Finset A) (bad : A→A→Prop) {n B : ℕ}
    (hbad : ∀ x∈S,(S.filter (bad x)).card≤B) (p : Fin n→A)
    (hp : ∀ t,p t∈S) :
    S.card ≤ (collisionAvailable S bad p).card+n*B := by
  classical
  let U := Finset.univ.biUnion (fun t : Fin n=>S.filter (bad (p t)))
  have hu : U.card≤n*B := by
    calc
      _ ≤ ∑ t : Fin n,(S.filter (bad (p t))).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : Fin n,B := Finset.sum_le_sum (fun t _=>hbad (p t) (hp t))
      _ = _ := by simp
  have hsub : S⊆collisionAvailable S bad p∪U := by
    intro x hx
    by_cases h : ∀ t,¬bad (p t) x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx,h⟩)
    · push Not at h
      obtain ⟨t,ht⟩ := h
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hx,ht⟩⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hu _))

theorem collisionPrefixes_step (S : Finset A) (bad : A→A→Prop) {n : ℕ} :
    (∑ p∈collisionPrefixes S bad n,(collisionAvailable S bad p).card) ≤
      (collisionPrefixes S bad (n+1)).card := by
  classical
  let U := (collisionPrefixes S bad n).sigma (collisionAvailable S bad)
  let V := collisionPrefixes S bad (n+1)
  let f : {p // p∈U}→{p // p∈V} := fun q=>
    ⟨Fin.snoc q.val.1 q.val.2,by
      obtain ⟨hq,hx⟩ := Finset.mem_sigma.mp q.property
      obtain ⟨hm,hpair⟩ := (Finset.mem_filter.mp hq).2
      obtain ⟨hxs,hxb⟩ := Finset.mem_filter.mp hx
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_⟩
      · intro t
        refine Fin.lastCases ?_ (fun t=>?_) t
        · simpa using hxs
        · simpa using hm t
      · intro t t' hlt
        refine Fin.lastCases ?_ (fun s=>?_) t hlt
        · intro h
          exact ((not_lt_of_ge (Fin.le_last _)) h).elim
        · intro h
          refine Fin.lastCases ?_ (fun s'=>?_) t' h
          · intro _
            simpa using hxb s
          · intro hh
            simpa using hpair s s' (Fin.castSucc_lt_castSucc_iff.mp hh)⟩
  have hi : Function.Injective f := by
    intro p q h
    have he := congrArg Subtype.val h
    change (Fin.snoc (α:=fun _ : Fin (n+1)=>A) p.val.1 p.val.2) = Fin.snoc (α:=fun _ : Fin (n+1)=>A) q.val.1 q.val.2 at he
    have h1 := congrArg Fin.init he
    have h2 := congrArg (fun p : Fin (n+1)→A=>p (Fin.last n)) he
    rw [Fin.init_snoc,Fin.init_snoc] at h1
    change Fin.snoc (α:=fun _ : Fin (n+1)=>A) p.val.1 p.val.2 (Fin.last n)=Fin.snoc (α:=fun _ : Fin (n+1)=>A) q.val.1 q.val.2 (Fin.last n) at h2
    rw [Fin.snoc_last,Fin.snoc_last] at h2
    exact Subtype.ext (Sigma.ext h1 (heq_of_eq h2))
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  change ((collisionPrefixes S bad n).sigma _).card ≤ _ at hc
  rw [Finset.card_sigma] at hc
  exact hc

/-- If a previous collision excludes at most B choices, at every
prefix of length <a there are at least k genuine continuations. -/
theorem collisionPrefixes_many (S : Finset A) (bad : A→A→Prop) (a k B : ℕ)
    (hbad : ∀ x∈S,(S.filter (bad x)).card≤B)
    (hsize : k+a*B≤S.card) :
    k^a≤(collisionPrefixes S bad a).card := by
  classical
  induction a with
  | zero => simp [collisionPrefixes]
  | succ a ih =>
    rw [Nat.add_mul] at hsize
    have hsmall : k+a*B≤S.card := by omega
    have hold := ih hsmall
    have hnext (p : Fin a→A) (hp : p∈collisionPrefixes S bad a) :
        k≤(collisionAvailable S bad p).card := by
      have h := collisionAvailable_card S bad hbad p (Finset.mem_filter.mp hp).2.1
      omega
    calc
      k^(a+1) = k^a*k := pow_succ _ _
      _ ≤ (collisionPrefixes S bad a).card*k := Nat.mul_le_mul_right _ hold
      _ = ∑ _p∈collisionPrefixes S bad a,k := by simp
      _ ≤ _ := (Finset.sum_le_sum hnext).trans (collisionPrefixes_step S bad)

end General
section Grid
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}
  [Fintype Y] [DecidableEq Y] [DecidableEq X] [Fintype C]
  [∀ i,DecidableEq (Z i)] {b : Fin d→ℕ}
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev AxisRest (b : Fin d→ℕ) (i : Fin d) := ∀ j : {j : Fin d // j≠i}, Fin (b j.val)

def axisDegree (b : Fin d→ℕ) (C : Type u) [Fintype C] (i : Fin d) : ℕ :=
  Fintype.card C * Fintype.card (AxisRest b i)

theorem axisDegree_mul (i : Fin d) :
    b i*axisDegree b C i=Fintype.card C*Fintype.card (GridIndex b) := by
  unfold axisDegree
  rw [Fintype.card_congr (Equiv.piSplitAt i (fun j=>Fin (b j))),Fintype.card_prod,Fintype.card_fin]
  ring

/-- Exact index-fibre cap: each marked row at one fixed value of an
axis slot can occupy at most one site per tuple of the other indices. -/
theorem axisSites_card_le {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) {F : Finset (GridCell X Y Z)} (hF : F⊆MarkedCells E)
    {g : GridDraw Z b} (G : RetainedGrid F g) (x : X) (i : Fin d) (k : Fin (b i)) :
    ((G.sites x).filter (fun p=>p.1 i=k)).card≤axisDegree b C i := by
  classical
  let S := (G.sites x).filter (fun p=>p.1 i=k)
  have hc (p : S) : ∃ c,(x,gridValue g p.val.1,p.val.2)∈E c := by
    have h := hF (Finset.mem_filter.mp (G.sub_raw x (Finset.mem_filter.mp p.property).1)).2
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp h
    exact ⟨c,hc⟩
  let f : S→(C×AxisRest b i) := fun p=>((hc p).choose,fun j=>p.val.1 j.val)
  have hi : Function.Injective f := by
    intro p q he
    have hm := congrArg Prod.fst he
    have hu : p.val.1=q.val.1 := by
      funext j
      by_cases hj : j=i
      · subst j
        exact (Finset.mem_filter.mp p.property).2.trans (Finset.mem_filter.mp q.property).2.symm
      · exact congrArg (fun a : C×AxisRest b i=>a.2 ⟨j,hj⟩) he
    have hq := (hc q).choose_spec
    change (hc p).choose=(hc q).choose at hm
    rw [←hm,←hu] at hq
    exact Subtype.ext (Prod.ext hu (hL.last_unique _ _ _ _ _ (hc p).choose_spec hq))
  have h := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_prod] at h
  exact h

noncomputable def retainedCross {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x x' : X) (i : Fin d) : Finset (CrossIndex b Y) :=
  Finset.univ.filter (fun p=>(p.1,p.2.2)∈G.sites x ∧
    (p.2.1,p.2.2)∈G.sites x' ∧ p.1 i≠p.2.1 i)

def crossConflict (i : Fin d) (p q : CrossIndex b Y) : Prop :=
  p.1 i=q.1 i ∨ p.1 i=q.2.1 i ∨ p.2.1 i=q.1 i ∨ p.2.1 i=q.2.1 i

theorem retainedCross_single_fibre_le {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) {F : Finset (GridCell X Y Z)} (hF : F⊆MarkedCells E)
    {g : GridDraw Z b} (G : RetainedGrid F g) (x x' : X) (i : Fin d)
    (k : Fin (b i)) (left : Bool) :
    ((retainedCross G x x' i).filter (fun p=>(if left then p.1 i else p.2.1 i)=k)).card≤
      axisDegree b C i := by
  classical
  let S := (retainedCross G x x' i).filter (fun p=>(if left then p.1 i else p.2.1 i)=k)
  let A := (G.sites (if left then x else x')).filter (fun p=>p.1 i=k)
  let f : S→A := fun p=>⟨(if left then p.val.1 else p.val.2.1,p.val.2.2),by
    have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).2
    have hk := (Finset.mem_filter.mp p.property).2
    cases left <;> simp_all [A]⟩
  have hi : Function.Injective f := by
    intro p q h
    have hp := (Finset.mem_filter.mp (Finset.mem_filter.mp p.property).1).2
    have hq := (Finset.mem_filter.mp (Finset.mem_filter.mp q.property).1).2
    have he := congrArg Subtype.val h
    have hy := congrArg Prod.snd he
    change p.val.2.2=q.val.2.2 at hy
    cases left
    · have he' := G.unique_column x hp.1 hq.1 hy
      exact Subtype.ext (Prod.ext (congrArg (fun a : GridIndex b×Y=>a.1) he') (Prod.ext (congrArg (fun a : GridIndex b×Y=>a.1) he) hy))
    · have he' := G.unique_column x' hp.2.1 hq.2.1 hy
      exact Subtype.ext (Prod.ext (congrArg (fun a : GridIndex b×Y=>a.1) he) (Prod.ext (congrArg (fun a : GridIndex b×Y=>a.1) he') hy))
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  exact hc.trans (axisSites_card_le hL hF G _ i k)

theorem retainedCross_conflict_le {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) {F : Finset (GridCell X Y Z)} (hF : F⊆MarkedCells E)
    {g : GridDraw Z b} (G : RetainedGrid F g) (x x' : X) (i : Fin d)
    (p : CrossIndex b Y) :
    ((retainedCross G x x' i).filter (crossConflict i p)).card≤4*axisDegree b C i := by
  classical
  let S := retainedCross G x x' i
  let A := S.filter (fun q=>q.1 i=p.1 i)
  let B := S.filter (fun q=>q.2.1 i=p.1 i)
  let D := S.filter (fun q=>q.1 i=p.2.1 i)
  let E' := S.filter (fun q=>q.2.1 i=p.2.1 i)
  have h1 : A.card≤axisDegree b C i := retainedCross_single_fibre_le hL hF G x x' i (p.1 i) true
  have h2 : B.card≤axisDegree b C i := retainedCross_single_fibre_le hL hF G x x' i (p.1 i) false
  have h3 : D.card≤axisDegree b C i := retainedCross_single_fibre_le hL hF G x x' i (p.2.1 i) true
  have h4 : E'.card≤axisDegree b C i := retainedCross_single_fibre_le hL hF G x x' i (p.2.1 i) false
  have hsub : S.filter (crossConflict i p)⊆((A∪B)∪D)∪E' := by
    intro q hq
    obtain ⟨hm,hbad⟩ := Finset.mem_filter.mp hq
    rcases hbad with h|h|h|h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm,h.symm⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,h.symm⟩)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,h.symm⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm,h.symm⟩)
  have h := Finset.card_le_card hsub
  have hAB := Finset.card_union_le A B
  have hABD := Finset.card_union_le (A∪B) D
  have hABDE := Finset.card_union_le ((A∪B)∪D) E'
  exact h.trans (by omega)

/-- Greedy ordered lists from retained bad columns are a subset of
the original raw cross-collision lists used in the moment bound. -/
theorem retainedCross_many {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) {F : Finset (GridCell X Y Z)} (hF : F⊆MarkedCells E)
    {g : GridDraw Z b} (G : RetainedGrid F g) (x x' : X) (i : Fin d)
    (a k : ℕ) (hsize : k+a*(4*axisDegree b C i)≤(retainedCross G x x' i).card) :
    k^a≤(crossLists F g x x' i a).card := by
  classical
  have h := collisionPrefixes_many (retainedCross G x x' i) (crossConflict i) a k
    (4*axisDegree b C i) (fun p _=>retainedCross_conflict_le hL hF G x x' i p) hsize
  apply h.trans
  apply Finset.card_le_card
  intro p hp
  obtain ⟨hm,hpair⟩ := (Finset.mem_filter.mp hp).2
  have hmem t := (Finset.mem_filter.mp (hm t)).2
  have hLinj : Function.Injective (fun t=>(p t).1 i) := by
    intro t t' he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · exact hpair t t' hlt (Or.inl he)
    · exact hpair t' t hgt (Or.inl he.symm)
  have hRinj : Function.Injective (fun t=>(p t).2.1 i) := by
    intro t t' he
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt|hgt
    · exact hpair t t' hlt (Or.inr (Or.inr (Or.inr he)))
    · exact hpair t' t hgt (Or.inr (Or.inr (Or.inr he.symm)))
  have hLR : ∀ t t', (p t).1 i≠(p t').2.1 i := by
    intro t t' he
    rcases lt_trichotomy t t' with hlt|rfl|hgt
    · exact hpair t t' hlt (Or.inr (Or.inl he))
    · exact (hmem t).2.2 he
    · exact hpair t' t hgt (Or.inr (Or.inr (Or.inl he.symm)))
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,⟨hLinj,hRinj,hLR⟩,fun t=>?_⟩
  exact ⟨(Finset.mem_filter.mp (G.sub_raw x (hmem t).1)).2,
    (Finset.mem_filter.mp (G.sub_raw x' (hmem t).2.1)).2⟩

/-- A bad column is represented by exactly one actual collision,
since the retained row stores a unique index at every column. -/
noncomputable def gridBadColumns {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x x' : X) (i : Fin d) : Finset Y :=
  (retainedCross G x x' i).image (fun p=>p.2.2)

theorem gridBadColumns_card {F : Finset (GridCell X Y Z)} {g : GridDraw Z b}
    (G : RetainedGrid F g) (x x' : X) (i : Fin d) :
    (gridBadColumns G x x' i).card=(retainedCross G x x' i).card := by
  classical
  unfold gridBadColumns
  apply Finset.card_image_of_injOn
  intro p hp q hq he
  obtain ⟨hp1,hp2,_⟩ := (Finset.mem_filter.mp hp).2
  obtain ⟨hq1,hq2,_⟩ := (Finset.mem_filter.mp hq).2
  have h1 := G.unique_column x hp1 hq1 he
  have h2 := G.unique_column x' hp2 hq2 he
  exact Prod.ext (congrArg (fun a : GridIndex b×Y=>a.1) h1) (Prod.ext (congrArg (fun a : GridIndex b×Y=>a.1) h2) he)

/-- Strict moment threshold forces at most k+4a times the actual
axis-fibre degree bad columns. -/
theorem gridBadColumns_bound {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) {F : Finset (GridCell X Y Z)} (hF : F⊆MarkedCells E)
    {g : GridDraw Z b} (G : RetainedGrid F g) (x x' : X) (i : Fin d)
    (a k U : ℕ) (hsmall : k+a*(4*axisDegree b C i)≤U+1)
    (hD : (crossLists F g x x' i a).card<k^a) :
    (gridBadColumns G x x' i).card≤U := by
  rw [gridBadColumns_card]
  by_contra! h
  exact (not_lt_of_ge (retainedCross_many hL hF G x x' i a k (hsmall.trans h))) hD

end Grid
end SharpSparseBases

module
public import SharpSparseBases.WeightedGrid
import all SharpSparseBases.WitnessProbability
import Mathlib.Tactic

/-! # Actual first moment of the intermediate grid -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u
variable {d : ℕ} {X Y : Type u} {Z : Fin d→Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀ i,Fintype (Z i)] [∀ i,DecidableEq (Z i)] [∀ i,Nonempty (Z i)] {b : Fin d→ℕ}

/-- Uniform first moment counts every actual cell at every grid index. -/
theorem totalRawSites_mean (F : Finset (GridCell X Y Z)) :
    uniformMean (fun g : GridDraw Z b => (totalRawSites F g:ℝ)) =
      (Fintype.card (GridIndex b):ℝ)*F.card/Fintype.card (GridTuple Z) := by
  classical
  have hc (g : GridDraw Z b) : (totalRawSites F g:ℝ)=
      ∑ x : X,∑ k : GridIndex b,∑ y : Y,
        if (x,gridValue g k,y)∈F then (1:ℝ) else 0 := by
    unfold totalRawSites rawRowSites
    simp only [Finset.card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
    apply Finset.sum_congr rfl
    intro x _
    rw [←Finset.univ_product_univ,Finset.sum_product]
  simp_rw [hc,uniformMean_sum]
  have hm (x : X) (k : GridIndex b) (y : Y) :
      uniformMean (fun g : GridDraw Z b => if (x,gridValue g k,y)∈F then (1:ℝ) else 0) =
        (∑ z : GridTuple Z, if (x,z,y)∈F then (1:ℝ) else 0)/Fintype.card (GridTuple Z) := by
    calc
      _ = uniformProb (fun g : GridDraw Z b=>(x,gridValue g k,y)∈F) := by unfold uniformProb; congr 1; funext g; split <;> simp_all
      _ = uniformProb (fun z : GridTuple Z=>(x,z,y)∈F) := gridValue_uniform (Z:=Z) k (fun z=>(x,z,y)∈F)
      _ = _ := by unfold uniformProb uniformMean; congr 1; apply Finset.sum_congr rfl; intro z _; split <;> simp_all
  simp_rw [hm]
  have hf : (∑ x : X,∑ y : Y,∑ z : GridTuple Z,
      if (x,z,y)∈F then (1:ℝ) else 0)=F.card := by
    rw [←Finset.sum_comm]
    rw [Finset.sum_comm]
    -- reorder last two coordinates
    calc
      _ = ∑ x : X,∑ z : GridTuple Z,∑ y : Y, if (x,z,y)∈F then (1:ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_comm
      _ = ∑ p : GridCell X Y Z, if p∈F then (1:ℝ) else 0 := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro x _
        rw [Fintype.sum_prod_type]
      _ = _ := by rw [←Finset.sum_filter]; simp
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_div]
  rw [hf]
  simp [mul_div_assoc]

section Within
noncomputable local instance (p : Prop) : Decidable p := Classical.propDecidable p
variable {C : Type u} [Fintype C]

omit [Fintype X] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
/-- Every actual ordered within-row collision determines an ordered pair
of distinct indices and two actual carried marks. -/
theorem withinCollision_card_le {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) (F : Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E)
    (g : GridDraw Z b) (x : X) :
    (rowCollisions (rawRowSites F g x)).card≤
      (Finset.univ.filter (fun p : GridIndex b×GridIndex b×C×C=>
        p.1≠p.2.1 ∧ markedPairCollision E x x p.1 p.2.1 p.2.2.1 p.2.2.2 g)).card := by
  classical
  let S := rowCollisions (rawRowSites F g x)
  let U := (Finset.univ : Finset (GridIndex b×GridIndex b×C×C)).filter
    (fun p=>p.1≠p.2.1 ∧ markedPairCollision E x x p.1 p.2.1 p.2.2.1 p.2.2.2 g)
  have hl (p : {p // p∈S}) : ∃ c,(x,gridValue g p.val.1.1,p.val.1.2)∈E c := by
    have hp := (Finset.mem_product.mp (Finset.mem_filter.mp p.property).1).1
    have hm := hF (Finset.mem_filter.mp hp).2
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hm
    exact ⟨c,hc⟩
  have hr (p : {p // p∈S}) : ∃ c,(x,gridValue g p.val.2.1,p.val.1.2)∈E c := by
    have hp := (Finset.mem_product.mp (Finset.mem_filter.mp p.property).1).2
    have hm := hF (Finset.mem_filter.mp hp).2
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hm
    rw [(Finset.mem_filter.mp p.property).2.1]
    exact ⟨c,hc⟩
  let f : {p // p∈S}→{p // p∈U} := fun p=>
    ⟨(p.val.1.1,p.val.2.1,(hl p).choose,(hr p).choose),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp p.property).2.2,
        p.val.1.2,(hl p).choose_spec,(hr p).choose_spec⟩⟩
  have hi : Function.Injective f := by
    intro p q h
    have hp := congrArg Subtype.val h
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg (fun r : GridIndex b×GridIndex b×C×C=>r.2.1) hp
    have hc := congrArg (fun r : GridIndex b×GridIndex b×C×C=>r.2.2.1) hp
    change p.val.1.1=q.val.1.1 at h1
    change p.val.2.1=q.val.2.1 at h2
    change (hl p).choose=(hl q).choose at hc
    have hm := (hl q).choose_spec
    rw [←hc,←h1] at hm
    have hy := hL.last_unique (hl p).choose x (gridValue g p.val.1.1) _ _ (hl p).choose_spec hm
    have hy' : p.val.2.2=q.val.2.2 :=
      (Finset.mem_filter.mp p.property).2.1.symm.trans (hy.trans (Finset.mem_filter.mp q.property).2.1)
    exact Subtype.ext (Prod.ext (Prod.ext h1 hy) (Prod.ext h2 hy'))
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

theorem withinCollision_mean_le {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) (F : Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E)
    (q : ℝ) (hq : 0≤q) (hZ : ∀ i,1/(Fintype.card (Z i):ℝ)≤q) :
    uniformMean (fun g : GridDraw Z b=>(totalWithinCollisions F g:ℝ)) ≤
      (Fintype.card X:ℝ)*((Fintype.card C:ℝ)*Fintype.card (GridIndex b))^2*q := by
  classical
  let U := GridIndex b×GridIndex b×C×C
  have hc (g : GridDraw Z b) : (totalWithinCollisions F g:ℝ)≤
      ∑ x : X,∑ p : U,if p.1≠p.2.1 ∧ markedPairCollision E x x p.1 p.2.1 p.2.2.1 p.2.2.2 g
        then (1:ℝ) else 0 := by
    unfold totalWithinCollisions
    rw [Nat.cast_sum]
    apply Finset.sum_le_sum
    intro x _
    have h := withinCollision_card_le hL F hF g x
    exact_mod_cast (by rw [←Finset.sum_filter]; simpa using h :
      (rowCollisions (rawRowSites F g x)).card≤
       ∑ p : U,if p.1≠p.2.1 ∧ markedPairCollision E x x p.1 p.2.1 p.2.2.1 p.2.2.2 g then (1:ℕ) else 0)
  apply le_trans (uniformMean_mono hc)
  rw [uniformMean_sum]
  simp_rw [uniformMean_sum]
  have hp (x : X) (p : U) :
      uniformMean (fun g : GridDraw Z b=>if p.1≠p.2.1 ∧ markedPairCollision E x x p.1 p.2.1 p.2.2.1 p.2.2.2 g
        then (1:ℝ) else 0)≤q := by
    by_cases he : p.1=p.2.1
    · simp [he,uniformMean_const,hq]
    · have hi : ∃ i,p.1 i≠p.2.1 i := by
        by_contra! hn
        exact he (funext hn)
      obtain ⟨i,hi⟩ := hi
      have hm := grid_collision_pair_probability_le hL x x i p.1 p.2.1 p.2.2.1 p.2.2.2 hi
      have he' : uniformProb (markedPairCollision E x x p.1 p.2.1 p.2.2.1 p.2.2.2)=
        uniformMean (fun g : GridDraw Z b=>if p.1≠p.2.1 ∧ markedPairCollision E x x p.1 p.2.1 p.2.2.1 p.2.2.2 g
          then (1:ℝ) else 0) := by
        unfold uniformProb
        congr 1
        funext g
        simp [he]
      rw [←he']
      exact hm.trans (hZ i)
  calc
    _ ≤ ∑ _x : X,∑ _p : U,q := Finset.sum_le_sum (fun x _=>Finset.sum_le_sum (fun p _=>hp x p))
    _ = _ := by simp [U,Fintype.card_prod]; ring
abbrev CrossIndex (b : Fin d→ℕ) (Y : Type u) := GridIndex b×GridIndex b×Y

def crossDisjoint {a : ℕ} (i : Fin d) (p : Fin a→CrossIndex b Y) : Prop :=
  Function.Injective (fun t=>(p t).1 i) ∧
  Function.Injective (fun t=>(p t).2.1 i) ∧
  (∀ t t',(p t).1 i ≠ (p t').2.1 i)

noncomputable def crossLists (F : Finset (GridCell X Y Z)) (g : GridDraw Z b)
    (x x' : X) (i : Fin d) (a : ℕ) : Finset (Fin a→CrossIndex b Y) :=
  Finset.univ.filter (fun p=>crossDisjoint i p ∧
    ∀ t,(x,gridValue g (p t).1,(p t).2.2)∈F ∧
      (x',gridValue g (p t).2.1,(p t).2.2)∈F)

abbrev MarkedCrossIndex (b : Fin d→ℕ) (C : Type u) := GridIndex b×GridIndex b×C×C

def markedCrossDisjoint {a : ℕ} (i : Fin d) (p : Fin a→MarkedCrossIndex b C) : Prop :=
  Function.Injective (fun t=>(p t).1 i) ∧
  Function.Injective (fun t=>(p t).2.1 i) ∧
  (∀ t t',(p t).1 i ≠ (p t').2.1 i)

omit [Fintype X] [∀ i,Fintype (Z i)] [∀ i,Nonempty (Z i)] in
/-- Actual ordered collision lists inject into marked codes.  The shared last
coordinate stays determined by each first endpoint, so multiple carried
marks do not erase any counted list. -/
theorem crossLists_card_le {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) (F : Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E)
    (g : GridDraw Z b) (x x' : X) (i : Fin d) (a : ℕ) :
    (crossLists F g x x' i a).card ≤
      (Finset.univ.filter (fun p : Fin a→MarkedCrossIndex b C=>markedCrossDisjoint i p ∧
        ∀ t,markedPairCollision E x x' (p t).1 (p t).2.1 (p t).2.2.1 (p t).2.2.2 g)).card := by
  classical
  let S := crossLists F g x x' i a
  let U := (Finset.univ : Finset (Fin a→MarkedCrossIndex b C)).filter
    (fun p=>markedCrossDisjoint i p ∧ ∀ t,
        markedPairCollision E x x' (p t).1 (p t).2.1 (p t).2.2.1 (p t).2.2.2 g)
  have hl (p : {p // p∈S}) (t : Fin a) : ∃ c,(x,gridValue g (p.val t).1,(p.val t).2.2)∈E c := by
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp (hF ((Finset.mem_filter.mp p.property).2.2 t).1)
    exact ⟨c,hc⟩
  have hr (p : {p // p∈S}) (t : Fin a) : ∃ c,(x',gridValue g (p.val t).2.1,(p.val t).2.2)∈E c := by
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp (hF ((Finset.mem_filter.mp p.property).2.2 t).2)
    exact ⟨c,hc⟩
  let f : {p // p∈S}→{p // p∈U} := fun p=>
    ⟨fun t=>((p.val t).1,(p.val t).2.1,(hl p t).choose,(hr p t).choose),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp p.property).2.1,
        fun t=>⟨(p.val t).2.2,(hl p t).choose_spec,(hr p t).choose_spec⟩⟩⟩
  have hi : Function.Injective f := by
    intro p q h
    apply Subtype.ext
    funext t
    have hp := congrArg (fun v=>v.val t) h
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg (fun r : MarkedCrossIndex b C=>r.2.1) hp
    have hc := congrArg (fun r : MarkedCrossIndex b C=>r.2.2.1) hp
    change (p.val t).1=(q.val t).1 at h1
    change (p.val t).2.1=(q.val t).2.1 at h2
    change (hl p t).choose=(hl q t).choose at hc
    have hm := (hl q t).choose_spec
    rw [←hc,←h1] at hm
    exact Prod.ext h1 (Prod.ext h2 (hL.last_unique (hl p t).choose x _ _ _ (hl p t).choose_spec hm))
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

omit [Fintype X] in
theorem crossLists_mean_le {E : C→Finset (GridCell X Y Z)}
    (hL : PartialGridLatin E) (F : Finset (GridCell X Y Z)) (hF : F⊆MarkedCells E)
    (x x' : X) (i : Fin d) (a : ℕ) (q : ℝ) (hq : 0≤q)
    (hZ : 1/(Fintype.card (Z i):ℝ)≤q) :
    uniformMean (fun g : GridDraw Z b=>(crossLists F g x x' i a).card) ≤
      (((Fintype.card C:ℝ)*Fintype.card (GridIndex b))^2*q)^a := by
  classical
  let U := Fin a→MarkedCrossIndex b C
  have hc (g : GridDraw Z b) : ((crossLists F g x x' i a).card:ℝ)≤
      ∑ p : U,if markedCrossDisjoint i p ∧ ∀ t,
        markedPairCollision E x x' (p t).1 (p t).2.1 (p t).2.2.1 (p t).2.2.2 g then (1:ℝ) else 0 := by
    have h := crossLists_card_le hL F hF g x x' i a
    exact_mod_cast (by rw [←Finset.sum_filter]; simpa using h :
      (crossLists F g x x' i a).card≤
       ∑ p : U,if markedCrossDisjoint i p ∧ ∀ t,
         markedPairCollision E x x' (p t).1 (p t).2.1 (p t).2.2.1 (p t).2.2.2 g then (1:ℕ) else 0)
  apply le_trans (uniformMean_mono hc)
  rw [uniformMean_sum]
  have hp (p : U) :
      uniformMean (fun g : GridDraw Z b=>if markedCrossDisjoint i p ∧ ∀ t,
        markedPairCollision E x x' (p t).1 (p t).2.1 (p t).2.2.1 (p t).2.2.2 g then (1:ℝ) else 0)≤q^a := by
    by_cases he : markedCrossDisjoint i p
    · have hm := grid_collision_list_probability_le hL x x' i (fun t=>(p t).1)
        (fun t=>(p t).2.1) (fun t=>(p t).2.2.1) (fun t=>(p t).2.2.2) he.2.1 he.2.2
      have he' : uniformProb (fun g : GridDraw Z b=>∀ t,
        markedPairCollision E x x' (p t).1 (p t).2.1 (p t).2.2.1 (p t).2.2.2 g)=
        uniformMean (fun g : GridDraw Z b=>if markedCrossDisjoint i p ∧ ∀ t,
          markedPairCollision E x x' (p t).1 (p t).2.1 (p t).2.2.1 (p t).2.2.2 g then (1:ℝ) else 0) := by
        unfold uniformProb
        congr 1
        funext g
        simp [he]
      rw [←he']
      apply hm.trans
      rw [←one_div_pow]
      gcongr
    · simp [he,uniformMean_const,pow_nonneg hq]
  calc
    _ ≤ ∑ _p : U,q^a := Finset.sum_le_sum (fun p _=>hp p)
    _ = _ := by
      simp [U,Fintype.card_prod]
      rw [←mul_pow]
      congr 1
      ring

end Within

end SharpSparseBases

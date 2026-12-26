module
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.OfFn
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-! Literal finite coordinate lists and boxes. -/
@[expose] public section
open scoped BigOperators Pointwise
namespace SharpSparseBases
universe u v
variable {h d : ℕ}

abbrev Tuple (α : Fin h → Type u) := ∀ i, α i
abbrev Box (α : Fin h → Type u) := ∀ i, Finset (α i)

def boxTuples {α : Fin h → Type u} (B : Box α) : Finset (Tuple α) :=
  Fintype.piFinset B

def outputs {α : Fin h → Type u} {A : Type v} [DecidableEq A]
    (T : Tuple α → A) (B : Box α) : Finset A := (boxTuples B).image T

def Covers {α : Fin h → Type u} {A : Type v} [DecidableEq A]
    (T : Tuple α → A) (B : Box α) (S : Finset A) : Prop := S ⊆ outputs T B

def weightedCost {α : Fin h → Type u} (w : Fin h → ℝ) (B : Box α) : ℝ :=
  ∑ i, w i*(B i).card

def unitCost {α : Fin h → Type u} (B : Box α) : ℕ := ∑ i,(B i).card

def commonBox {A : Type u} (B : Finset A) : Box (fun _ : Fin h ↦ A) := fun _ ↦ B

@[simp] theorem mem_boxTuples {α : Fin h → Type u} (B : Box α) (x : Tuple α) :
    x∈boxTuples B ↔ ∀ i,x i∈B i := Fintype.mem_piFinset

@[simp] theorem card_boxTuples {α : Fin h → Type u} (B : Box α) :
    (boxTuples B).card=∏ i,(B i).card := Fintype.card_piFinset B

theorem mem_outputs {α : Fin h → Type u} {A : Type v} [DecidableEq A]
    (T : Tuple α → A) (B : Box α) (a : A) :
    a∈outputs T B ↔ ∃ x : Tuple α, (∀ i,x i∈B i) ∧ T x=a := by
  simp [outputs]

theorem card_outputs_le {α : Fin h → Type u} {A : Type v} [DecidableEq A]
    (T : Tuple α → A) (B : Box α) : (outputs T B).card≤∏ i,(B i).card := by
  rw [←card_boxTuples];exact Finset.card_image_le

def taggedBox {α : Fin h → Type u} (B : Box α) : Finset (Σ i, α i) :=
  Finset.univ.sigma B

@[simp] theorem card_taggedBox {α : Fin h → Type u} (B : Box α) :
    (taggedBox B).card=unitCost B := by simp [taggedBox,unitCost]

theorem taggedBox_injective {α : Fin h → Type u} :
    Function.Injective (taggedBox (α:=α)) := by
  intro B C H
  funext i
  ext a
  have h := congrArg (fun S : Finset (Σ i,α i) ↦ Sigma.mk i a∈S) H
  simpa [taggedBox] using h

theorem unitCost_le_weightedCost {α : Fin h → Type u} (w : Fin h → ℝ)
    (hw : ∀ i,1≤w i) (B : Box α) : (unitCost B:ℝ)≤weightedCost w B := by
  simp only [unitCost,weightedCost,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  have hc : 0≤((B i).card:ℝ) := Nat.cast_nonneg _
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (hw i) hc

theorem weightedCost_side_le {α : Fin h → Type u} (w : Fin h → ℝ)
    (hw : ∀ i,0≤w i) (B : Box α) (i : Fin h) :
    w i*(B i).card≤weightedCost w B :=
  Finset.single_le_sum (f:=fun j ↦ w j*((B j).card:ℝ)) (fun j _ ↦ mul_nonneg (hw j) (Nat.cast_nonneg _)) (Finset.mem_univ i)

theorem outputs_weighted_bound {α : Fin h → Type u} {A : Type v} [DecidableEq A]
    (T : Tuple α → A) (w : Fin h → ℝ) (hw : ∀ i,1≤w i) (B : Box α)
    {q : ℝ} (_hq : 0≤q) (hB : weightedCost w B≤q) :
    ((outputs T B).card:ℝ)≤q^h/(∏ i,w i) := by
  have hp : 0<(∏ i,w i) := Finset.prod_pos (fun i _ ↦ lt_of_lt_of_le zero_lt_one (hw i))
  apply (le_div_iff₀ hp).mpr
  calc
    _ ≤ (∏ i,((B i).card:ℝ))*(∏ i,w i) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast card_outputs_le T B) hp.le
    _ = ∏ i,w i*((B i).card:ℝ) := by rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro i _; ring
    _ ≤ ∏ _i : Fin h,q := Finset.prod_le_prod₀ (fun i _ ↦ mul_nonneg (zero_le_one.trans (hw i)) (Nat.cast_nonneg _))
      (fun i _ ↦ (weightedCost_side_le w (fun j ↦ zero_le_one.trans (hw j)) B i).trans hB)
    _ = q^h := by simp

theorem outputs_common_bound {A : Type u} [DecidableEq A]
    (T : (Fin h→A)→A) (B : Finset A) : (outputs T (commonBox (h:=h) B)).card≤B.card^h := by
  simpa [commonBox] using card_outputs_le T (commonBox (h:=h) B)

/-- Latin means literal bijective variation of each coordinate. -/
structure LatinTable (α : Fin h → Type u) (A : Type u) where
  map : Tuple α → A
  coordinate_bijective : ∀ (i : Fin h) (t : Tuple α),
    Function.Bijective (fun x : α i ↦ map (Function.update t i x))

/-- The solved last coordinate after restricting the other alphabets.
The parameter d counts intermediate coordinates, not the last coordinate. -/
structure SolvedTable (X A : Type u) (Z : Fin d → Type u) (Last : Type u) where
  F : X → A → Tuple Z → Last
  injective_row : ∀ a z, Function.Injective (fun x ↦ F x a z)
  injective_target : ∀ x z, Function.Injective (fun a ↦ F x a z)
  injective_middle : ∀ x a z (i : Fin d),
    Function.Injective (fun y : Z i ↦ F x a (Function.update z i y))


/-- Product in the actual axis order, valid for noncommutative groups. -/
def groupProduct {G : Type u} [Monoid G] (t : Fin h→G) : G := (List.ofFn t).prod

theorem groupProduct_cons {G : Type u} [Monoid G] (t : Fin (h+1)→G) :
    groupProduct t=t 0*groupProduct (fun i : Fin h ↦ t i.succ) := by
  simp [groupProduct,List.ofFn_succ]

/-- Varying any factor of a noncommutative ordered product is bijective. -/
theorem groupProduct_update_bijective {G : Type u} [Group G] (h : ℕ) (i : Fin h) (t : Fin h→G) :
    Function.Bijective (fun x : G ↦ groupProduct (Function.update t i x)) := by
  induction h with
  | zero => exact Fin.elim0 i
  | succ h ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · have he : (fun x : G ↦ groupProduct (Function.update t (0:Fin (h+1)) x)) =
          fun x ↦ x*groupProduct (fun j : Fin h ↦ t j.succ) := by
        funext x
        rw [groupProduct_cons,Function.update_self]
        congr 1
      rw [he]
      exact ⟨fun a b hab ↦ mul_right_cancel hab,fun y ↦ ⟨y*(groupProduct (fun j : Fin h ↦ t j.succ))⁻¹,by simp [mul_assoc]⟩⟩
    · let tail := fun j : Fin h ↦ t j.succ
      have he : (fun x : G ↦ groupProduct (Function.update t j.succ x)) =
          fun x ↦ t 0*groupProduct (Function.update tail j x) := by
        funext x
        rw [groupProduct_cons,Function.update_of_ne (Ne.symm (Fin.succ_ne_zero j))]
        congr 1
        apply congrArg groupProduct
        funext k
        by_cases hk : k=j
        · subst k; simp
        · rw [Function.update_of_ne (fun h ↦ hk (Fin.succ_injective _ h)),Function.update_of_ne hk]
      rw [he]
      have hb := ih j tail
      exact ⟨fun a b hab ↦ hb.1 (mul_left_cancel hab),fun y ↦ by
        obtain ⟨x,hx⟩ := hb.2 ((t 0)⁻¹*y)
        change groupProduct (Function.update tail j x) = _ at hx
        exact ⟨x,by change t 0*groupProduct (Function.update tail j x)=y;rw [hx];simp⟩⟩

def groupLatinTable (G : Type u) [Group G] (h : ℕ) :
    LatinTable (fun _ : Fin h ↦ G) G :=
  ⟨groupProduct, groupProduct_update_bijective h⟩

/-- Actual product set B^h, with repetition and no commutativity assumption. -/
theorem common_group_outputs_eq_pow {G : Type u} [Group G] [DecidableEq G] (B : Finset G)
    (h : ℕ) :
    outputs groupProduct (commonBox (h:=h) B)=B^h := by
  classical
  ext a
  rw [mem_outputs]
  have he : (List.ofFn (fun _ : Fin h ↦ B)).prod=B^h := by
    rw [List.ofFn_const,List.prod_replicate]
  rw [←he,Finset.mem_prod_list_ofFn]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨fun i ↦ ⟨x i,hx i⟩,rfl⟩
  · rintro ⟨x,hx⟩
    exact ⟨fun i ↦ (x i).val,fun i ↦ (x i).property,hx⟩

namespace LatinTable
variable {α : Fin h→Type u} {A : Type u} (T : LatinTable α A)

/-- Unique solution for a chosen last coordinate with all others fixed. -/
noncomputable def solve (i : Fin h) (t : Tuple α) (a : A) : α i :=
  (Equiv.ofBijective _ (T.coordinate_bijective i t)).symm a

theorem solve_spec (i : Fin h) (t : Tuple α) (a : A) :
    T.map (Function.update t i (T.solve i t a))=a :=
  (Equiv.ofBijective _ (T.coordinate_bijective i t)).apply_symm_apply a

theorem solve_injective_target (i : Fin h) (t : Tuple α) :
    Function.Injective (T.solve i t) :=
  (Equiv.ofBijective _ (T.coordinate_bijective i t)).symm.injective

theorem solve_unique (i : Fin h) (t : Tuple α) (a : A) (x : α i)
    (hx : T.map (Function.update t i x)=a) : x=T.solve i t a :=
  (T.coordinate_bijective i t).injective (hx.trans (T.solve_spec i t a).symm)

theorem solve_injective_other (i j : Fin h) (hij : i≠j) (t : Tuple α) (a : A) :
    Function.Injective (fun x : α j ↦ T.solve i (Function.update t j x) a) := by
  intro x y h
  have hx := T.solve_spec i (Function.update t j x) a
  have hy := T.solve_spec i (Function.update t j y) a
  change T.solve i (Function.update t j x) a=T.solve i (Function.update t j y) a at h
  rw [h] at hx
  let z := T.solve i (Function.update t j y) a
  have e (w : α j) : Function.update (Function.update t j w) i z =
      Function.update (Function.update t i z) j w := by
    funext k
    by_cases hki : k=i
    · subst k; rw [Function.update_self,Function.update_of_ne hij,Function.update_self]
    · by_cases hkj : k=j
      · subst k; rw [Function.update_of_ne hki,Function.update_self,Function.update_self]
      · rw [Function.update_of_ne hki,Function.update_of_ne hkj,Function.update_of_ne hkj,Function.update_of_ne hki]
  exact (T.coordinate_bijective j (Function.update t i z)).injective
    (by simpa only [←e] using hx.trans hy.symm)

end LatinTable

/-- Solved group table: F(x,a,z)=(x·prod(z))⁻¹a in the literal source order. -/
def groupSolvedTable (G : Type u) [Group G] (d : ℕ) :
    SolvedTable G G (fun _ : Fin d ↦ G) G where
  F x a z := (x*groupProduct z)⁻¹*a
  injective_row := by
    intro a z x y h
    exact mul_right_cancel (inv_injective (mul_right_cancel h))
  injective_target := by
    intro x z a c h
    exact mul_left_cancel h
  injective_middle := by
    intro x a z i y w h
    exact (groupProduct_update_bijective d i z).injective
      (mul_left_cancel (inv_injective (mul_right_cancel h)))



/-- Actual symbol set covered by a restricted solved table box. -/
noncomputable def solvedOutputs {X A Last : Type u} {Z : Fin d→Type u} [Fintype A]
    (T : SolvedTable X A Z Last) (R : Finset X) (M : Box Z) (L : Finset Last) : Finset A := by
  classical
  exact Finset.univ.filter (fun a ↦ ∃ x∈R, ∃ z : Tuple Z, (∀ i,z i∈M i) ∧ T.F x a z∈L)

theorem mem_solvedOutputs {X A Last : Type u} {Z : Fin d→Type u} [Fintype A]
    (T : SolvedTable X A Z Last) (R : Finset X) (M : Box Z) (L : Finset Last) (a : A) :
    a∈solvedOutputs T R M L ↔ ∃ x∈R, ∃ z : Tuple Z, (∀ i,z i∈M i) ∧ T.F x a z∈L := by
  classical
  simp [solvedOutputs]

noncomputable def SolvedCovers {X A Last : Type u} {Z : Fin d→Type u} [Fintype A]
    (T : SolvedTable X A Z Last) (R : Finset X) (M : Box Z) (L : Finset Last) (S : Finset A) : Prop :=
  S⊆solvedOutputs T R M L



/-- Embed restricted row and middle alphabets into the full axes, with
an arbitrary placeholder in the (subsequently solved) last coordinate. -/
noncomputable def latinBaseTuple {G X : Type u} {Z : Fin d→Type u} [Nonempty G]
    (row : X→G) (mid : ∀ i,Z i→G) (x : X) (z : Tuple Z) : Fin (d+2)→G :=
  Fin.cons (row x) (Fin.snoc (fun i ↦ mid i (z i)) (Classical.choice inferInstance))

theorem latinBaseTuple_row {G X : Type u} {Z : Fin d→Type u} [Nonempty G]
    (row : X→G) (mid : ∀ i,Z i→G) (x x' : X) (z : Tuple Z) :
    latinBaseTuple row mid x' z = Function.update (latinBaseTuple row mid x z) 0 (row x') := by
  funext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · simp [latinBaseTuple]
  · rw [Function.update_of_ne (Fin.succ_ne_zero j)]
    simp [latinBaseTuple]

theorem latinBaseTuple_middle {G X : Type u} {Z : Fin d→Type u} [Nonempty G]
    (row : X→G) (mid : ∀ i,Z i→G) (x : X) (z : Tuple Z) (i : Fin d) (a : Z i) :
    latinBaseTuple row mid x (Function.update z i a) =
      Function.update (latinBaseTuple row mid x z) i.castSucc.succ (mid i a) := by
  funext k
  refine Fin.cases ?_ (fun j ↦ ?_) k
  · rw [Function.update_of_ne (Ne.symm (Fin.succ_ne_zero _))]
    simp [latinBaseTuple]
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hn : (Fin.last d).succ≠i.castSucc.succ := by
        intro he; have hh := congrArg Fin.val he; simp at hh; omega
      rw [Function.update_of_ne hn]
      simp [latinBaseTuple]
    · by_cases hi : j'=i
      · subst j';simp [latinBaseTuple]
      · have hn : j'.castSucc.succ≠i.castSucc.succ := by
          intro he; exact hi (Fin.castSucc_injective _ (Fin.succ_injective _ he))
        rw [Function.update_of_ne hn]
        simp [latinBaseTuple, Function.update_of_ne hi]

/-- Literal solved-last restriction of a full Latin hypercube (all axes G).
Row, middle, and target restrictions are arbitrary embeddings; last axis
is unchanged, as in the manuscript. -/
noncomputable def latinRestrictedTable {G X A B : Type u} {Z : Fin d→Type u} [Nonempty G]
    (T : LatinTable (fun _ : Fin (d+2) ↦ G) B)
    (row : X↪G) (mid : ∀ i,Z i↪G) (target : A↪B) : SolvedTable X A Z G where
  F x a z := T.solve (Fin.last (d+1)) (latinBaseTuple row (fun i ↦ mid i) x z) (target a)
  injective_row := by
    intro a z x y h
    apply row.injective
    have hn : (Fin.last (d+1))≠(0:Fin (d+2)) := by intro he; have hh := congrArg Fin.val he; simp at hh
    apply T.solve_injective_other (Fin.last (d+1)) 0 hn (latinBaseTuple row (fun i ↦ mid i) x z) (target a)
    change T.solve _ (Function.update _ 0 (row x)) _=T.solve _ (Function.update _ 0 (row y)) _
    rw [← latinBaseTuple_row row (fun i ↦ mid i) x x z,
      ← latinBaseTuple_row row (fun i ↦ mid i) x y z]
    exact h
  injective_target := by
    intro x z a b h
    exact target.injective (T.solve_injective_target _ _ h)
  injective_middle := by
    intro x a z i y w h
    apply (mid i).injective
    have hn : (Fin.last (d+1))≠i.castSucc.succ := by
      intro he; have hh := congrArg Fin.val he; simp at hh;omega
    apply T.solve_injective_other (Fin.last (d+1)) i.castSucc.succ hn
      (latinBaseTuple row (fun i ↦ mid i) x z) (target a)
    change T.solve _ (Function.update _ i.castSucc.succ (mid i y)) _ =
      T.solve _ (Function.update _ i.castSucc.succ (mid i w)) _
    rw [← latinBaseTuple_middle row (fun i ↦ mid i) x z i y,
      ← latinBaseTuple_middle row (fun i ↦ mid i) x z i w]
    exact h

theorem latinRestrictedTable_spec {G X A B : Type u} {Z : Fin d→Type u} [Nonempty G]
    (T : LatinTable (fun _ : Fin (d+2) ↦ G) B)
    (row : X↪G) (mid : ∀ i,Z i↪G) (target : A↪B) (x : X) (a : A) (z : Tuple Z) :
    T.map (Function.update (latinBaseTuple row (fun i ↦ mid i) x z) (Fin.last (d+1))
      ((latinRestrictedTable T row mid target).F x a z))=target a :=
  T.solve_spec _ _ _


end SharpSparseBases

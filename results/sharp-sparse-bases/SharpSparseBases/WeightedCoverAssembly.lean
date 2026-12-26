module
public import SharpSparseBases.WeightedSourcePivot
public import SharpSparseBases.WeightedGridThinning
import Mathlib.Tactic

/-! # Actual weighted boxes, union and finite covering endgame -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases
universe u
variable {d : ℕ} {X Y C : Type u} {Z : Fin d→Type u}

structure GridBox (X Y : Type u) (Z : Fin d→Type u) where
  rows : Finset X
  middle : ∀ i,Finset (Z i)
  last : Finset Y

def GridBox.meets (B : GridBox X Y Z) (p : GridCell X Y Z) : Prop :=
  p.1∈B.rows ∧ (∀ i,p.2.1 i∈B.middle i) ∧ p.2.2∈B.last

noncomputable def GridBox.cost (W : Fin (d+1)→ℝ) (B : GridBox X Y Z) : ℝ :=
  B.rows.card+(∑ i : Fin d,W i.castSucc*(B.middle i).card)+W (Fin.last d)*B.last.card

def GridBox.empty : GridBox X Y Z := ⟨∅,fun _=>∅,∅⟩

def GridBox.single (p : GridCell X Y Z) : GridBox X Y Z := ⟨{p.1},fun i=>{p.2.1 i},{p.2.2}⟩

theorem GridBox.single_meets (p : GridCell X Y Z) : (GridBox.single p).meets p := by
  simp [GridBox.single,GridBox.meets]

theorem GridBox.single_cost (W : Fin (d+1)→ℝ) (M : ℝ) (hM : 1≤M)
    (hW : ∀ i,W i≤M) (p : GridCell X Y Z) :
    (GridBox.single p).cost W≤(d+2:ℕ)*M := by
  unfold GridBox.cost GridBox.single
  simp only [Finset.card_singleton,Nat.cast_one,mul_one]
  have hsum : (∑ i : Fin d,W i.castSucc)≤(d:ℝ)*M := by
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin d=>M) (fun i _=>hW i.castSucc))
  push_cast
  nlinarith only [hsum,hM,hW (Fin.last d)]

variable [DecidableEq X] [DecidableEq Y] [∀ i,DecidableEq (Z i)]

def GridBox.union (A B : GridBox X Y Z) : GridBox X Y Z :=
  ⟨A.rows∪B.rows,fun i=>A.middle i∪B.middle i,A.last∪B.last⟩

theorem GridBox.meets_union_left (A B : GridBox X Y Z) {p : GridCell X Y Z}
    (h : A.meets p) : (A.union B).meets p :=
  ⟨Finset.mem_union_left _ h.1,fun i=>Finset.mem_union_left _ (h.2.1 i),Finset.mem_union_left _ h.2.2⟩

theorem GridBox.meets_union_right (A B : GridBox X Y Z) {p : GridCell X Y Z}
    (h : B.meets p) : (A.union B).meets p :=
  ⟨Finset.mem_union_right _ h.1,fun i=>Finset.mem_union_right _ (h.2.1 i),Finset.mem_union_right _ h.2.2⟩

theorem GridBox.cost_union_le (W : Fin (d+1)→ℝ) (hW : ∀ i,0≤W i)
    (A B : GridBox X Y Z) : (A.union B).cost W≤A.cost W+B.cost W := by
  unfold GridBox.cost GridBox.union
  have hr : ((A.rows∪B.rows).card:ℝ)≤A.rows.card+B.rows.card := by exact_mod_cast Finset.card_union_le _ _
  have hl : ((A.last∪B.last).card:ℝ)≤A.last.card+B.last.card := by exact_mod_cast Finset.card_union_le _ _
  have hm : (∑ i : Fin d,W i.castSucc*((A.middle i∪B.middle i).card:ℝ))≤
      ∑ i : Fin d,W i.castSucc*((A.middle i).card+(B.middle i).card:ℝ) :=
    Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_union_le _ _) (hW _))
  simp only [mul_add,Finset.sum_add_distrib] at hm
  linarith only [hr,hm,mul_le_mul_of_nonneg_left hl (hW (Fin.last d))]

def GridBox.covers (B : GridBox X Y Z) (E : C→Finset (GridCell X Y Z)) (S : Finset C) : Prop :=
  ∀ c∈S,∃ p∈E c,B.meets p

variable [DecidableEq C]

theorem GridBox.cover_union (A B : GridBox X Y Z) (E : C→Finset (GridCell X Y Z)) (S T : Finset C)
    (hS : A.covers E S) (hT : B.covers E T) : (A.union B).covers E (S∪T) := by
  intro c hc
  rcases Finset.mem_union.mp hc with hc|hc
  · obtain ⟨p,hp,hm⟩ := hS c hc
    exact ⟨p,hp,A.meets_union_left B hm⟩
  · obtain ⟨p,hp,hm⟩ := hT c hc
    exact ⟨p,hp,A.meets_union_right B hm⟩

/-- Actual individual-cell finish: each remaining nonempty request has
one literal tuple, combined by componentwise finite union. -/
theorem grid_finish_individually (E : C→Finset (GridCell X Y Z)) (S : Finset C)
    (hE : ∀ c∈S,(E c).Nonempty) (W : Fin (d+1)→ℝ) (M : ℝ) (hM : 1≤M)
    (hW : ∀ i,0≤W i ∧ W i≤M) :
    ∃ B : GridBox X Y Z,B.covers E S ∧ B.cost W≤(S.card:ℝ)*(d+2:ℕ)*M := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨GridBox.empty,?_,?_⟩
    · simp [GridBox.covers]
    · simp [GridBox.empty,GridBox.cost]
  | @insert c S hc ih =>
    obtain ⟨B,hB,hcost⟩ := ih (fun c' hc'=>hE c' (Finset.mem_insert_of_mem hc'))
    obtain ⟨p,hp⟩ := hE c (Finset.mem_insert_self _ _)
    let A := GridBox.single p
    have hA : A.covers E {c} := by
      intro c' hc'
      rw [Finset.mem_singleton] at hc'
      subst c'
      exact ⟨p,hp,GridBox.single_meets p⟩
    refine ⟨A.union B,?_,?_⟩
    · simpa using A.cover_union B E {c} S hA hB
    · have h := A.cost_union_le W (fun i=>(hW i).1) B
      have hA' := GridBox.single_cost W M hM (fun i=>(hW i).2) p
      change A.cost W≤_ at hA'
      rw [Finset.card_insert_of_notMem hc,Nat.cast_add,Nat.cast_one]
      nlinarith only [h,hA',hcost]


omit [DecidableEq C] in
theorem grid_single_cell_step [Fintype C] (E : C→Finset (GridCell X Y Z))
    (p : GridCell X Y Z) (W : Fin (d+1)→ℝ) (M L : ℝ) (hM : 1≤M)
    (hW : ∀ i,W i≤M) (hL : 0<L)
    (hbig : (d+2:ℕ)*M*L^2≤(Marks E p).card) :
    ∃ B : GridBox X Y Z,B.covers E (Marks E p) ∧
      0<(Marks E p).card ∧ B.cost W≤(Marks E p).card/L^2 := by
  refine ⟨GridBox.single p,?_,?_,?_⟩
  · intro c hc
    exact ⟨p,(Finset.mem_filter.mp hc).2,GridBox.single_meets p⟩
  · have hp : 0<(d+2:ℕ)*M*L^2 := by positivity
    exact_mod_cast hp.trans_le hbig
  · apply (GridBox.single_cost W M hM hW p).trans
    exact (le_div_iff₀ (by positivity)).mpr hbig

omit [DecidableEq C] in
theorem grid_pivot_box [Fintype C] (E : C→Finset (GridCell X Y Z))
    (z : GridTuple Z) (rows : Finset X) (P : Finset Y) (cols : Finset {y // y∈P})
    (W : Fin (d+1)→ℝ) (M : ℝ) (hW : ∀ i,0≤W i ∧ W i≤M) :
    ∃ B : GridBox X Y Z, B.covers E (weightedPivotCovered E z rows P cols) ∧
      B.cost W≤(rows.card:ℝ)+M*(d+(cols.card:ℝ)) := by
  classical
  let B : GridBox X Y Z := ⟨rows,fun i=>{z i},cols.image Subtype.val⟩
  refine ⟨B,?_,?_⟩
  · intro c hc
    have hh := (Finset.mem_filter.mp hc).2
    obtain ⟨y,hy⟩ := hh
    obtain ⟨hy1,hy2⟩ := Finset.mem_inter.mp hy
    obtain ⟨x,hx,he⟩ := (Finset.mem_filter.mp hy1).2
    exact ⟨(x,z,y.val),he,⟨hx,fun i=>Finset.mem_singleton_self _,Finset.mem_image.mpr ⟨y,hy2,rfl⟩⟩⟩
  · unfold B GridBox.cost
    simp only [Finset.card_singleton,Nat.cast_one,mul_one]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    have hm : (∑ i : Fin d,W i.castSucc)≤(d:ℝ)*M := by
      simpa using (Finset.sum_le_sum (s:=Finset.univ) (g:=fun _ : Fin d=>M) (fun i _=>(hW i.castSucc).2))
    have hl := mul_le_mul_of_nonneg_right (hW (Fin.last d)).2 (show 0≤(cols.card:ℝ) by positivity)
    linarith only [hm,hl]

/-- Actual union of step boxes, charging each of the j removed marks
exactly once among the integer indices r-j+1 through r. -/
theorem grid_cover_telescope (E : C→Finset (GridCell X Y Z)) (S : Finset C)
    (hE : ∀ c∈S,(E c).Nonempty) (W : Fin (d+1)→ℝ) (M : ℝ)
    (hM : 1≤M) (hW : ∀ i,0≤W i ∧ W i≤M)
    (cutoff : ℕ) (charge : ℕ→ℝ) (hcharge : ∀ i,0≤charge i)
    (hmono : Antitone charge)
    (hstep : ∀ T⊆S,cutoff<T.card→∃ (B : GridBox X Y Z) (U : Finset C),
      U⊆T ∧ U.Nonempty ∧ B.covers E U ∧ B.cost W≤(U.card:ℝ)*charge T.card) :
    ∃ B : GridBox X Y Z,B.covers E S ∧
      B.cost W≤(cutoff:ℝ)*(d+2:ℕ)*M+∑ i∈Finset.range S.card,charge (i+1) := by
  classical
  have main : ∀ n (T : Finset C),T⊆S→T.card=n→∃ B : GridBox X Y Z,B.covers E T ∧
      B.cost W≤(cutoff:ℝ)*(d+2:ℕ)*M+∑ i∈Finset.range n,charge (i+1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro T hTS hcard
      by_cases hs : cutoff<T.card
      · obtain ⟨A,U,hUT,hU,hA,hAc⟩ := hstep T hTS hs
        let V := T \ U
        have hv : V.card+U.card=T.card := by
          unfold V
          rw [Finset.card_sdiff_of_subset hUT]
          have h := Finset.card_le_card hUT
          omega
        have hlt : V.card<n := by
          have h := Finset.card_pos.mpr hU
          omega
        obtain ⟨B,hB,hBc⟩ := ih V.card hlt V ((Finset.sdiff_subset).trans hTS) rfl
        have hUnion : U∪V=T := Finset.union_sdiff_of_subset hUT
        have hsum : (U.card:ℝ)*charge n≤∑ i∈Finset.range U.card,charge (V.card+i+1) := by
          calc
            _ = ∑ _i∈Finset.range U.card,charge n := by simp
            _ ≤ _ := Finset.sum_le_sum (fun i hi=>hmono (by have hi' := Finset.mem_range.mp hi; omega))
        have he : (∑ i∈Finset.range n,charge (i+1))=
            (∑ i∈Finset.range V.card,charge (i+1))+
             ∑ i∈Finset.range U.card,charge (V.card+i+1) := by
          rw [←hcard,←hv,Finset.sum_range_add]
        refine ⟨A.union B,?_,?_⟩
        · rw [←hUnion]
          exact A.cover_union B E U V hA hB
        · have hh := A.cost_union_le W (fun i=>(hW i).1) B
          rw [hcard] at hAc
          rw [he]
          linarith only [hh,hAc,hBc,hsum]
      · obtain ⟨B,hB,hBc⟩ := grid_finish_individually E T (fun c hc=>hE c (hTS hc)) W M hM hW
        refine ⟨B,hB,?_⟩
        have hh : (T.card:ℝ)*(d+2:ℕ)*M≤(cutoff:ℝ)*(d+2:ℕ)*M := by gcongr; exact_mod_cast not_lt.mp hs
        have hn : 0≤∑ i∈Finset.range n,charge (i+1) := Finset.sum_nonneg (fun i _=>hcharge _)
        linarith only [hh,hBc,hn]
  exact main S.card S (fun _ h=>h) rfl

end SharpSparseBases

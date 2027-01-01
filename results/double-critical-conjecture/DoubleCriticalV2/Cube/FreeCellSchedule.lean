module

public import DoubleCritical.CubeSchedule

@[expose] public section
namespace DoubleCritical.V2

open DoubleCritical.Cube

abbrev Directions (n : ℕ) := Finset (Fin n)
abbrev OutsideWord {n : ℕ} (F : Directions n) := {i : Fin n // i ∉ F} → Bool
abbrev InsideWord {n : ℕ} (F : Directions n) := {i : Fin n // i ∈ F} → Bool

def freeCell {n : ℕ} (F : Directions n) (x : Word n) : Cell n :=
  fun i => if i ∈ F then none else some (x i)

def outsideWord {n : ℕ} (F : Directions n) (x : Word n) : OutsideWord F :=
  fun i => x i.val

def extendOutside {n : ℕ} (F : Directions n) (g : OutsideWord F) : Word n :=
  fun i => if h : i ∈ F then false else g ⟨i,h⟩

def fillInside {n : ℕ} (F : Directions n) (x : Word n) (g : InsideWord F) : Word n :=
  fun i => if h : i ∈ F then g ⟨i,h⟩ else x i

theorem freeCell_free {n : ℕ} (F : Directions n) (x : Word n) (i : Fin n) :
    freeCell F x i = none ↔ i ∈ F := by
  by_cases h : i ∈ F <;> simp [freeCell,h]

theorem matches_freeCell_iff {n : ℕ} (F : Directions n) (x y : Word n) :
    Matches (freeCell F x) y ↔ ∀ i, i ∉ F → y i = x i := by
  constructor
  · intro h i hi
    exact h i (x i) (by simp [freeCell,hi])
  · intro h i b hb
    by_cases hi : i ∈ F
    · simp [freeCell,hi] at hb
    · exact (h i hi).trans (Option.some.inj (by simpa [freeCell,hi] using hb))

theorem outside_extend {n : ℕ} (F : Directions n) (g : OutsideWord F) :
    outsideWord F (extendOutside F g) = g := by
  funext i
  simp [outsideWord,extendOutside,i.property]

theorem fillInside_matches {n : ℕ} (F : Directions n) (x : Word n) (g : InsideWord F) :
    Matches (freeCell F x) (fillInside F x g) :=
  (matches_freeCell_iff F x _).mpr (fun i hi => by simp [fillInside,hi])

theorem matches_fillInside {n : ℕ} (F : Directions n) (x y : Word n)
    (h : Matches (freeCell F x) y) :
    y = fillInside F x (fun i => y i.val) := by
  funext i
  by_cases hi : i ∈ F
  · simp [fillInside,hi]
  · simpa [fillInside,hi] using (matches_freeCell_iff F x y).mp h i hi

theorem insideWord_card {n : ℕ} (F : Directions n) :
    Fintype.card (InsideWord F) = 2^F.card := by
  classical
  rw [Fintype.card_fun,Fintype.card_coe]
  simp

theorem outsideWord_card {n : ℕ} (F : Directions n) :
    Fintype.card (OutsideWord F) = 2^(n-F.card) := by
  classical
  rw [Fintype.card_fun,Fintype.card_subtype_compl,Fintype.card_fin,Fintype.card_coe]
  simp

abbrev FreeCellSpec (n : ℕ) := Directions n × Word n

noncomputable def badCell {n : ℕ} (F : Directions n) (s : FreeCellSpec n) :
    Finset (OutsideWord F) := by
  classical
  exact Finset.univ.image (fun g : InsideWord s.1 => outsideWord F (fillInside s.1 s.2 g))

theorem badCell_card_le {n : ℕ} (F : Directions n) (s : FreeCellSpec n) :
    (badCell F s).card ≤ 2^s.1.card := by
  classical
  unfold badCell
  calc
    _ ≤ (Finset.univ : Finset (InsideWord s.1)).card := Finset.card_image_le
    _ = 2^s.1.card := by rw [Finset.card_univ,insideWord_card]

theorem intersecting_mem_badCell {n : ℕ} (F : Directions n) (g : OutsideWord F)
    (s : FreeCellSpec n) (h : ¬ Disjoint (freeCell F (extendOutside F g)) (freeCell s.1 s.2)) :
    g ∈ badCell F s := by
  classical
  obtain ⟨y,hy,hs⟩ : ∃ y, Matches (freeCell F (extendOutside F g)) y ∧
      Matches (freeCell s.1 s.2) y := Classical.not_not.mp h
  have he : outsideWord F y = g := by
    funext i
    have hi := (matches_freeCell_iff F (extendOutside F g) y).mp hy i.val i.property
    simpa [outsideWord,extendOutside,i.property] using hi
  unfold badCell
  refine Finset.mem_image.mpr ⟨fun i => y i.val,Finset.mem_univ _,?_⟩
  rw [← matches_fillInside s.1 s.2 y hs]
  exact he

noncomputable def badCells {n : ℕ} (F : Directions n) :
    List (FreeCellSpec n) → Finset (OutsideWord F)
  | [] => ∅
  | s :: ss => by
    classical
    exact badCell F s ∪ badCells F ss

theorem badCells_card_le {n r : ℕ} (F : Directions n) (ss : List (FreeCellSpec n))
    (hr : ∀ s ∈ ss, s.1.card = r) :
    (badCells F ss).card ≤ 2^r * ss.length := by
  classical
  induction ss with
  | nil => simp [badCells]
  | cons s ss ih =>
    have hb := badCell_card_le F s
    rw [hr s (by simp)] at hb
    have ht := ih (fun t ht => hr t (List.mem_cons_of_mem _ ht))
    have hu := Finset.card_union_le (badCell F s) (badCells F ss)
    simp only [badCells,List.length_cons,Nat.mul_succ]
    omega

theorem mem_badCells {n : ℕ} (F : Directions n) (ss : List (FreeCellSpec n))
    (s : FreeCellSpec n) (hs : s ∈ ss) {g : OutsideWord F} (hg : g ∈ badCell F s) :
    g ∈ badCells F ss := by
  classical
  induction ss with
  | nil => simp at hs
  | cons t ss ih =>
    rcases List.mem_cons.mp hs with h | h
    · subst s
      exact Finset.mem_union_left _ hg
    · exact Finset.mem_union_right _ (ih h)

theorem exists_fresh_freeCell {n r : ℕ} (F : Directions n) (ss : List (FreeCellSpec n))
    (hF : F.card = r) (hr : ∀ s ∈ ss, s.1.card = r)
    (hbound : 2^r * ss.length < 2^(n-r)) :
    ∃ x : Word n, ∀ s ∈ ss, Disjoint (freeCell F x) (freeCell s.1 s.2) := by
  classical
  have hc : (badCells F ss).card < (Finset.univ : Finset (OutsideWord F)).card := by
    rw [Finset.card_univ,outsideWord_card,hF]
    exact (badCells_card_le F ss hr).trans_lt hbound
  obtain ⟨g,_,hg⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨extendOutside F g,?_⟩
  intro s hs
  by_contra hn
  exact hg (mem_badCells F ss s hs (intersecting_mem_badCell F g s hn))

end DoubleCritical.V2

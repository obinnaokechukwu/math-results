module
public import SharpSparseBases.WeightedCollisionExamples
public import SharpSparseBases.WeightedCoverAssembly

/-! Literal full words, coordinate deletion, and actual grid boxes.
The bijection changes no letters or cost. -/
@[expose] public section
open scoped BigOperators
namespace SharpSparseBases

variable {d N : ℕ}
abbrev FullGridWord (d N : ℕ) := GridCell (Fin N) (Fin N) (fun _ : Fin d=>Fin N)

def fullGridWord (p : FullGridWord d N) : Fin (d+2)→Fin N :=
  Fin.cases p.1 (Fin.lastCases p.2.2 p.2.1)

def wordFullGrid (w : Fin (d+2)→Fin N) : FullGridWord d N :=
  (w 0,fun i=>w i.castSucc.succ,w (Fin.last (d+1)))

@[simp] theorem fullGridWord_row (p : FullGridWord d N) : fullGridWord p 0=p.1 := rfl
@[simp] theorem fullGridWord_middle (p : FullGridWord d N) (i : Fin d) :
    fullGridWord p i.castSucc.succ=p.2.1 i := by simp [fullGridWord]
@[simp] theorem fullGridWord_last (p : FullGridWord d N) :
    fullGridWord p (Fin.last (d+1))=p.2.2 := by simp [fullGridWord,←Fin.succ_last]

theorem wordFullGrid_fullGridWord (p : FullGridWord d N) : wordFullGrid (fullGridWord p)=p := by
  rcases p with ⟨x,z,y⟩
  simp [wordFullGrid]

theorem fullGridWord_wordFullGrid (w : Fin (d+2)→Fin N) : fullGridWord (wordFullGrid w)=w := by
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · refine Fin.lastCases ?_ (fun k=>?_) j
    · rw [Fin.succ_last,fullGridWord_last]; rfl
    · rw [fullGridWord_middle]; rfl

def fullGridWordEquiv (d N : ℕ) : FullGridWord d N ≃ (Fin (d+2)→Fin N) :=
  ⟨fullGridWord,wordFullGrid,wordFullGrid_fullGridWord,fullGridWord_wordFullGrid⟩

/-- Deleting the same coordinate from the tagged-grid tuple and from the
literal word gives exactly the same fibre partition. -/
theorem gridDelete_eq_wordDelete (i : Fin (d+2)) (p q : FullGridWord d N) :
    gridDelete i p=gridDelete i q ↔
      deleteCoordinate (α:=fun _ : Fin (d+2)=>Fin N) i (fullGridWord p)=
      deleteCoordinate i (fullGridWord q) := by
  constructor <;> intro h <;> funext j
  · have hj := congrFun h j
    change gridCellTuple p j.val=gridCellTuple q j.val at hj
    change fullGridWord p j.val=fullGridWord q j.val
    generalize j.val=k at *
    revert hj
    refine Fin.cases ?_ (fun l=>?_) k
    · intro hj; simpa using hj
    · refine Fin.lastCases ?_ (fun t=>?_) l
      · intro hj; simpa [Fin.succ_last] using hj
      · intro hj; simpa using hj
  · have hj := congrFun h j
    change fullGridWord p j.val=fullGridWord q j.val at hj
    change gridCellTuple p j.val=gridCellTuple q j.val
    generalize j.val=k at *
    revert hj
    refine Fin.cases ?_ (fun l=>?_) k
    · intro hj; simpa using hj
    · refine Fin.lastCases ?_ (fun t=>?_) l
      · intro hj; simpa [Fin.succ_last] using hj
      · intro hj; simpa using hj

/-- An actual box meets a word exactly when it meets its literal grid cell. -/
theorem gridWord_meets_iff (B : GridBox (Fin N) (Fin N) (fun _ : Fin d=>Fin N))
    (w : Fin (d+2)→Fin N) :
    B.meets (wordFullGrid w) ↔
      w 0∈B.rows ∧ (∀ i,w i.castSucc.succ∈B.middle i) ∧ w (Fin.last (d+1))∈B.last := Iff.rfl

/-- Exact cardinality and bounded completion transfer to the weighted
theorem's actual cells. -/
theorem wordFamily_grid_collision (hN : 0<N) (E : Finset (Fin (d+2)→Fin N))
    (c : ℝ) (hc : 0<c) (C : ℕ) (hsize : c*(N:ℝ)^(d+1)≤E.card)
    (hC : ∀ (i : Fin (d+2)) (p : {j : Fin (d+2) // j≠i}→Fin N),
      (E.filter (fun x=>deleteCoordinate (α:=fun _ : Fin (d+2)=>Fin N) i x=p)).card≤C) :
    ∃ μ : FullGridWord d N→ℝ,RequestMass (E.image wordFullGrid) μ ∧
      ∀ i,collisionProbability (fun j=>gridDelete (X:=Fin N) (Y:=Fin N) (Z:=fun _ : Fin d=>Fin N) j)
        (E.image wordFullGrid) μ i≤max 1 ((C:ℝ)/c)/(N:ℝ)^(d+1) := by
  classical
  let G := E.image wordFullGrid
  have hG : G.card=E.card := Finset.card_image_of_injective _ (fullGridWordEquiv d N).symm.injective
  have hC' : ∀ i p,(G.filter (fun x=>gridDelete i x=p)).card≤C := by
    intro i p
    by_cases h : ∃ x∈G,gridDelete i x=p
    · obtain ⟨x,hx,he⟩ := h
      let H := E.filter (fun w=>deleteCoordinate (α:=fun _ : Fin (d+2)=>Fin N) i w=
        deleteCoordinate i (fullGridWord x))
      have hsub : G.filter (fun x=>gridDelete i x=p)⊆H.image wordFullGrid := by
        intro y hy
        have ⟨hyG,hyE⟩ := Finset.mem_filter.mp hy
        obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hyG
        refine Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨hw,?_⟩,rfl⟩
        have hh := (gridDelete_eq_wordDelete i (wordFullGrid w) x).mp (hyE.trans he.symm)
        rwa [fullGridWord_wordFullGrid] at hh
      exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (hC i _))
    · have he : G.filter (fun x=>gridDelete i x=p)=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx; exact h ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
      simp [he]
  exact bounded_completion_collision _ G _ c (by exact_mod_cast pow_pos hN (d+1)) hc
    (by rwa [hG]) C hC'

end SharpSparseBases

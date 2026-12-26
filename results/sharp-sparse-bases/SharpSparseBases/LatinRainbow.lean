module
public import SharpSparseBases.FiniteFiftyConclusions

/-! # The literal bipartite graph formulation of a Latin square. -/
@[expose] public section
namespace SharpSparseBases
universe u

def twoTuple {G : Type u} (x y : G) : Fin 2→G := Fin.cons x (fun _=>y)

def latinEdgeColour {G A : Type u} (T : LatinTable (fun _ : Fin 2=>G) A) (p : G×G) : A :=
  T.map (twoTuple p.1 p.2)

def latinMarkedEdges {G A : Type u} [Fintype G] [DecidableEq A]
    (T : LatinTable (fun _ : Fin 2=>G) A) (S : Finset A) : Finset (G×G) :=
  Finset.univ.filter (fun p=>latinEdgeColour T p∈S)

theorem twoTuple_eq {G : Type u} (t : Fin 2→G) : twoTuple (t 0) (t 1)=t := by
  funext i;fin_cases i <;> rfl

/-- Each colour is a genuine perfect matching: every row and column has
one and only one edge of the given colour. -/
theorem latin_colour_perfect_matching {G A : Type u} [Nonempty G]
    (T : LatinTable (fun _ : Fin 2=>G) A) (a : A) :
    (∀ x : G,∃! y : G,latinEdgeColour T (x,y)=a) ∧
    (∀ y : G,∃! x : G,latinEdgeColour T (x,y)=a) := by
  classical
  let z : G := Classical.choice inferInstance
  constructor
  · intro x
    have he (y : G) : Function.update (twoTuple x z) 1 y=twoTuple x y := by
      funext i; fin_cases i <;> simp [twoTuple,Function.update]
    have hb := T.coordinate_bijective 1 (twoTuple x z)
    obtain ⟨y,hy⟩ := hb.2 a
    change T.map (Function.update (twoTuple x z) 1 y)=a at hy
    rw [he] at hy
    refine ⟨y,hy,?_⟩
    intro y' hy'
    apply hb.1
    change T.map (Function.update (twoTuple x z) 1 y')=T.map (Function.update (twoTuple x z) 1 y)
    rw [he,he]
    exact hy'.trans hy.symm
  · intro y
    have he (x : G) : Function.update (twoTuple z y) 0 x=twoTuple x y := by
      funext i; fin_cases i <;> simp [twoTuple,Function.update]
    have hb := T.coordinate_bijective 0 (twoTuple z y)
    obtain ⟨x,hx⟩ := hb.2 a
    change T.map (Function.update (twoTuple z y) 0 x)=a at hx
    rw [he] at hx
    refine ⟨x,hx,?_⟩
    intro x' hx'
    apply hb.1
    change T.map (Function.update (twoTuple z y) 0 x')=T.map (Function.update (twoTuple z y) 0 x)
    rw [he,he]
    exact hx'.trans hx.symm

/-- The true rectangle covers each requested colour iff its induced
bipartite edges contain every requested colour. -/
theorem latin_rainbow_pair_iff {G A : Type u} [Fintype G] [DecidableEq G] [DecidableEq A]
    (T : LatinTable (fun _ : Fin 2=>G) A) (S : Finset A) (R C : Finset G) :
    Covers T.map (FiniteFifty.pairBox R C) S ↔
      ∀ a∈S,∃ p∈latinMarkedEdges T S,p.1∈R ∧ p.2∈C ∧ latinEdgeColour T p=a := by
  classical
  constructor
  · intro h a ha
    obtain ⟨t,ht,he⟩ := (mem_outputs T.map (FiniteFifty.pairBox R C) a).mp (h ha)
    have he' : latinEdgeColour T (t 0,t 1)=a := by unfold latinEdgeColour; rwa [twoTuple_eq]
    exact ⟨(t 0,t 1),Finset.mem_filter.mpr ⟨Finset.mem_univ _,he' ▸ ha⟩,
      by simpa [FiniteFifty.pairBox] using ht 0,by simpa [FiniteFifty.pairBox] using ht 1,he'⟩
  · intro h a ha
    obtain ⟨p,_,hpR,hpC,he⟩ := h a ha
    refine (mem_outputs T.map (FiniteFifty.pairBox R C) a).mpr ⟨twoTuple p.1 p.2,?_,he⟩
    intro i
    fin_cases i
    · simpa [FiniteFifty.pairBox,twoTuple] using hpR
    · simpa [FiniteFifty.pairBox,twoTuple] using hpC

/-- Excess coloured edges can be deleted without altering the selected row
and column budget. Every selected edge has an assigned distinct colour. -/
theorem latin_exact_one_edge_per_colour {G A : Type u} [Fintype G] [DecidableEq G] [DecidableEq A]
    (T : LatinTable (fun _ : Fin 2=>G) A) (S : Finset A) (R C : Finset G)
    (hcov : Covers T.map (FiniteFifty.pairBox R C) S) :
    ∃ E : Finset (G×G), E⊆latinMarkedEdges T S ∧
      (∀ p∈E,p.1∈R ∧ p.2∈C) ∧
      E.card=S.card ∧ (∀ a∈S,∃! p : G×G,p∈E ∧ latinEdgeColour T p=a) := by
  classical
  have hex (a : ↥S) := (latin_rainbow_pair_iff T S R C).mp hcov a.val a.property
  choose p hp hR hC hcol using hex
  let E := S.attach.image p
  have hp_inj : Function.Injective p := fun a b he=>Subtype.ext (by
    have h := congrArg (latinEdgeColour T) he
    rwa [hcol a,hcol b] at h)
  refine ⟨E,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
    exact hp a
  · intro q hq
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨hR a,hC a⟩
  · rw [Finset.card_image_of_injective _ hp_inj,Finset.card_attach]
  · intro a ha
    let b : ↥S := ⟨a,ha⟩
    refine ⟨p b,⟨Finset.mem_image.mpr ⟨b,Finset.mem_attach _ _,rfl⟩,hcol b⟩,?_⟩
    rintro q ⟨hq,hqc⟩
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hq
    have he : c=b := Subtype.ext ((hcol c).symm.trans hqc)
    rw [he]

end SharpSparseBases

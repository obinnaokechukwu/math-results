module

public import DoubleCritical.PaletteLocality
public import Mathlib.Tactic.FinCases

/-! # Explicit finite palette construction (§6.2).
Use the bipartition and a unique common neighbor instead of a graph
distance API. For the root's side, a nonroot vertex with a common neighbor
is exactly a distance-two vertex; all remaining vertices use defaults.
No edge can be within one side. -/

@[expose] public section

namespace DoubleCritical.IncidencePlane

universe u
variable {B : Type u}

def rootPalette : Finset (Fin 9) := {0,1}
def ordinaryNeighborPalette : Finset (Fin 9) := {2,3,4}
def defaultRootPalette : Finset (Fin 9) := {0,1,2}
def defaultOppositePalette : Finset (Fin 9) := {3,4,5}
def assignedPalette (g : Fin 3) : Finset (Fin 9) :=
  if g=0 then {0,1,2} else if g=1 then {3,4,5} else {6,7,8}

theorem root_palette_card : rootPalette.card=2 := by decide
theorem ordinary_neighbor_card : ordinaryNeighborPalette.card=3 := by decide
theorem default_root_card : defaultRootPalette.card=3 := by decide
theorem default_opposite_card : defaultOppositePalette.card=3 := by decide
theorem root_ordinary_disjoint : Disjoint rootPalette ordinaryNeighborPalette := by decide
theorem default_disjoint : Disjoint defaultRootPalette defaultOppositePalette := by decide
theorem assigned_palette_card (g : Fin 3) : (assignedPalette g).card=3 := by
  fin_cases g <;> decide
theorem assigned_palette_partition (i : Fin 9) :
    ∃! g : Fin 3,i∈assignedPalette g := by
  fin_cases i
  · refine ⟨0, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨0, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨0, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨1, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨1, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨1, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨2, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨2, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide
  · refine ⟨2, by decide, ?_⟩
    intro g hg
    fin_cases g <;> revert hg <;> decide

variable (side : B→Bool) (A : B→B→Prop)
variable (root : B) {q : ℕ} (assign : Fin 3 × Fin q ↪ B)

structure PaletteCertificate (side : B→Bool) (A : B→B→Prop) (root : B)
    (assign : Fin 3 × Fin q ↪ B) where
  groups : B→Finset (Fin 9)
  root_exact : groups root=rootPalette
  ordinary_card : ∀ x,x≠root → (groups x).card=3
  assigned_exact : ∀ t,groups (assign t)=assignedPalette t.1
  disjoint_except_assigned : ∀ x y,A x y →
    ¬((x=root ∧ ∃ t,assign t=y) ∨ (y=root ∧ ∃ t,assign t=x)) →
    Disjoint (groups x) (groups y)

noncomputable def neighborPalette (assign : Fin 3 × Fin q ↪ B) (y : B) : Finset (Fin 9) := by
  classical
  exact if h : ∃ t,assign t=y then assignedPalette (Classical.choose h).1
    else ordinaryNeighborPalette

theorem neighborPalette_card (y : B) : (neighborPalette assign y).card=3 := by
  classical
  unfold neighborPalette
  split
  · exact assigned_palette_card _
  · exact ordinary_neighbor_card

theorem neighborPalette_assigned (t : Fin 3 × Fin q) :
    neighborPalette assign (assign t)=assignedPalette t.1 := by
  classical
  have h : ∃ u,assign u=assign t := ⟨t,rfl⟩
  have he : Classical.choose h=t := assign.injective (Classical.choose_spec h)
  simp only [neighborPalette,dite_eq_left h,he]

theorem neighborPalette_unassigned {y : B} (h : ¬∃ t,assign t=y) :
    neighborPalette assign y=ordinaryNeighborPalette := by
  classical
  simp [neighborPalette,h]

theorem phase_palette_exists
    (hsym : ∀ x y,A x y → A y x)
    (hcross : ∀ x y,A x y → side x≠side y)
    (hunique : ∀ x y z, x≠root → A root y → A x y → A root z → A x z → y=z)
    (hassigned : ∀ t,A root (assign t)) :
    Nonempty (PaletteCertificate side A root assign) := by
  classical
  let common (x : B) := ∃ y,A root y ∧ A x y
  let middle (x : B) (hx : common x) : Finset (Fin 9) :=
    Classical.choose (three_remaining_groups (neighborPalette assign (Classical.choose hx))
      defaultOppositePalette (neighborPalette_card assign (Classical.choose hx)).le default_opposite_card.le)
  have middle_spec (x : B) (hx : common x) :
      (middle x hx).card=3 ∧
      Disjoint (middle x hx) (neighborPalette assign (Classical.choose hx)) ∧
      Disjoint (middle x hx) defaultOppositePalette :=
    Classical.choose_spec (three_remaining_groups (neighborPalette assign (Classical.choose hx))
      defaultOppositePalette (neighborPalette_card assign (Classical.choose hx)).le default_opposite_card.le)
  let groups (x : B) : Finset (Fin 9) :=
    if x=root then rootPalette else
    if side x=side root then
      if hx : common x then middle x hx else defaultRootPalette
    else if A root x then neighborPalette assign x else defaultOppositePalette
  have groot : groups root=rootPalette := by simp [groups]
  have gopp (x : B) (hx : side x≠side root) :
      groups x=(if A root x then neighborPalette assign x else defaultOppositePalette) := by
    have hne : x≠root := fun he=>hx (congrArg side he)
    simp [groups,hne,hx]
  have gnear (x : B) (hn : x≠root) (hs : side x=side root) (hc : common x) :
      groups x=middle x hc := by simp [groups,hn,hs,hc]
  have gfar (x : B) (hn : x≠root) (hs : side x=side root) (hc : ¬common x) :
      groups x=defaultRootPalette := by simp [groups,hn,hs,hc]
  have edge_same_opp (x y : B) (hx : side x=side root) (hy : side y≠side root)
      (hxy : A x y) (hnot : ¬(x=root ∧ ∃ t,assign t=y)) : Disjoint (groups x) (groups y) := by
    by_cases hr : x=root
    · subst x
      rw [groot,gopp y hy,ite_eq_left hxy,neighborPalette_unassigned assign (fun he=>hnot ⟨rfl,he⟩)]
      exact root_ordinary_disjoint
    · by_cases hn : A root y
      · have hc : common x := ⟨y,hn,hxy⟩
        have he : Classical.choose hc=y :=
          hunique x (Classical.choose hc) y hr (Classical.choose_spec hc).1
            (Classical.choose_spec hc).2 hn hxy
        rw [gnear x hr hx hc,gopp y hy,ite_eq_left hn,← he]
        exact (middle_spec x hc).2.1
      · rw [gopp y hy,ite_eq_right hn]
        by_cases hc : common x
        · rw [gnear x hr hx hc]; exact (middle_spec x hc).2.2
        · rw [gfar x hr hx hc]; exact default_disjoint
  refine ⟨{
    groups := groups
    root_exact := groot
    ordinary_card := ?_
    assigned_exact := ?_
    disjoint_except_assigned := ?_ }⟩
  · intro x hn
    by_cases hs : side x=side root
    · by_cases hc : common x
      · rw [gnear x hn hs hc]; exact (middle_spec x hc).1
      · rw [gfar x hn hs hc]; exact default_root_card
    · rw [gopp x hs]
      split
      · exact neighborPalette_card assign x
      · exact default_opposite_card
  · intro t
    have he:=hassigned t
    have hs : side (assign t)≠side root := (hcross root (assign t) he).symm
    rw [gopp _ hs,ite_eq_left he,neighborPalette_assigned]
  · intro x y he hn
    by_cases hx : side x=side root
    · have hy : side y≠side root := fun hy=>hcross x y he (hx.trans hy.symm)
      exact edge_same_opp x y hx hy he (fun he=>hn (Or.inl he))
    · have hy : side y=side root := by
        have hxy := hcross x y he
        cases h₁:side x <;> cases h₂:side y <;> cases h₃:side root <;> simp_all
      exact (edge_same_opp y x hy hx (hsym x y he) (fun he=>hn (Or.inr he))).symm

end DoubleCritical.IncidencePlane

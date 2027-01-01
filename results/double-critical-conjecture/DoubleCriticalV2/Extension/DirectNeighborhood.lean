module

public import DoubleCriticalV2.Extension.SigmaJoinDeletion
public import DoubleCritical.CubeCells

/-! Literal neighborhoods of the revised direct extension. The optional
target of an added occurrence is a dependent factor and an allowed set.
The target's designated bit must remain free; this makes conjunction of
the target and bit clauses exactly the manuscript's priority rule. -/
@[expose] public section
namespace DoubleCritical.V2

open DoubleCritical.Cube

abbrev DirectTarget {I : Type*} (V : I → Type*) := Option (Σ i,Set (V i))

def targetAllows {I : Type*} {V : I→Type*}
    (t : DirectTarget V) (z : Σ i,V i) : Prop :=
  ∀ q : (Σ i,Set (V i)), t=some q → ∀ e : q.1=z.1,
    (e.symm ▸ z.2) ∉ q.2

def directNeighbors {I : Type*} {V : I→Type*} {A : Type*} {n : ℕ}
    (slot : Fin n ↪ I) (β : ∀ k,V (slot k)→Bool)
    (box : A→Cell n) (target : A→DirectTarget V) (a : A) :
    Set (Σ i,V i) :=
  {z | targetAllows (target a) z ∧
    ∀ k (e : slot k=z.1),
      box a k=none ∨ box a k=some (β k (e.symm ▸ z.2))}

def DirectTargetFree {I : Type*} {V : I→Type*} {A : Type*} {n : ℕ}
    (slot : Fin n ↪ I) (box : A→Cell n) (target : A→DirectTarget V) : Prop :=
  ∀ a i (Q : Set (V i)), target a=some ⟨i,Q⟩ →
    ∀ k,slot k=i → box a k=none

theorem direct_target_mem_iff {I : Type*} {V : I→Type*} {A : Type*} {n : ℕ}
    (slot : Fin n ↪ I) (β : ∀ k,V (slot k)→Bool)
    (box : A→Cell n) (target : A→DirectTarget V)
    (hfree : DirectTargetFree slot box target)
    (a : A) (i : I) (Q : Set (V i)) (ht : target a=some ⟨i,Q⟩) (x : V i) :
    (⟨i,x⟩ : Σ j,V j) ∈ directNeighbors slot β box target a ↔ x∉Q := by
  constructor
  · intro h
    exact h.1 ⟨i,Q⟩ ht rfl
  · intro hx
    refine ⟨?_,fun k e => Or.inl (hfree a i Q ht k e)⟩
    intro q hq e
    have hq' : q = ⟨i,Q⟩ := Option.some.inj (hq.symm.trans ht)
    subst q
    exact hx

theorem direct_nontarget_bit_mem_iff {I : Type*} {V : I→Type*} {A : Type*} {n : ℕ}
    (slot : Fin n ↪ I) (β : ∀ k,V (slot k)→Bool)
    (box : A→Cell n) (target : A→DirectTarget V) (a : A) (k : Fin n)
    (hn : ∀ q : (Σ i,Set (V i)), target a=some q → q.1≠slot k)
    (x : V (slot k)) :
    (⟨slot k,x⟩ : Σ i,V i) ∈ directNeighbors slot β box target a ↔
      box a k=none ∨ box a k=some (β k x) := by
  constructor
  · intro h
    exact h.2 k rfl
  · intro hx
    refine ⟨?_,?_⟩
    · intro q hq e
      exact False.elim ((hn q hq) e)
    · intro j e
      have hj : j=k := slot.injective e
      subst j
      exact hx

theorem direct_nontarget_unused_mem {I : Type*} {V : I→Type*} {A : Type*} {n : ℕ}
    (slot : Fin n ↪ I) (β : ∀ k,V (slot k)→Bool)
    (box : A→Cell n) (target : A→DirectTarget V) (a : A) (i : I)
    (hn : ∀ q : (Σ j,Set (V j)), target a=some q → q.1≠i)
    (hno : ∀ k,slot k≠i) (x : V i) :
    (⟨i,x⟩ : Σ j,V j) ∈ directNeighbors slot β box target a := by
  refine ⟨?_,?_⟩
  · intro q hq e
    exact False.elim ((hn q hq) e)
  · intro k e
    exact False.elim ((hno k) e)

theorem direct_inactive_bit_avoids {I : Type*} {V : I→Type*} {A : Type*} {n : ℕ}
    (slot : Fin n ↪ I) (β : ∀ k,V (slot k)→Bool)
    (box : A→Cell n) (target : A→DirectTarget V) (a : A) (k : Fin n)
    (u v : Bool) (hfix : box a k=some u) (hne : v≠u) {x : V (slot k)}
    (hx : β k x=v) :
    (⟨slot k,x⟩ : Σ i,V i) ∉ directNeighbors slot β box target a := by
  intro h
  have he := h.2 k rfl
  change box a k=none ∨ box a k=some (β k x) at he
  rw [hfix,hx] at he
  rcases he with he|he
  · cases he
  · exact hne (Option.some.inj he).symm

theorem direct_active_bit_adjacent {I : Type*} {V : I→Type*} {A : Type*} {n : ℕ}
    (slot : Fin n ↪ I) (β : ∀ k,V (slot k)→Bool)
    (box : A→Cell n) (target : A→DirectTarget V) (a : A) (k : Fin n)
    (w : Word n) (hm : Matches (box a) w)
    (hn : ∀ q : (Σ i,Set (V i)),target a=some q → q.1≠slot k)
    (x : V (slot k)) (hx : β k x=w k) :
    (⟨slot k,x⟩ : Σ i,V i) ∈ directNeighbors slot β box target a := by
  apply (direct_nontarget_bit_mem_iff slot β box target a k hn x).mpr
  cases hb : box a k with
  | none => exact Or.inl rfl
  | some b =>
    have h := hm k b hb
    exact Or.inr (congrArg some (h.symm.trans hx.symm))

end DoubleCritical.V2

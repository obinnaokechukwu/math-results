module

public import Init

@[expose] public section

namespace FairPrefixCompact

private def patchBit (x : Nat → Bool) (n : Nat) (b : Bool) : Nat → Bool :=
  fun j => if j = n then b else x j

private theorem patchBit_before (x : Nat → Bool) (n j : Nat) (b : Bool)
    (hj : j < n) : patchBit x n b j = x j := by
  exact ite_eq_right (Nat.ne_of_lt hj)

private theorem agrees_patchBit (x y : Nat → Bool) (n : Nat)
    (h : ∀ j < n, y j = x j) :
    ∀ j < n+1, y j = patchBit x n (y n) j := by
  intro j hj
  by_cases eq : j = n
  · subst j
    simp [patchBit]
  · have lt : j < n := by omega
    exact (h j lt).trans (ite_eq_right eq).symm

private noncomputable def escapePath
    (E : Nat → (Nat → Bool) → Prop) : Nat → (Nat → Bool) := by
  classical
  exact Nat.rec (fun _ => false) (fun n previous =>
    if E (n+1) (patchBit previous n false) then patchBit previous n false
    else patchBit previous n true)

/-- Prefix compactness for the actual binary streams, with an explicit
escape path proof in Init. A depth-local set covered by countably many
depth-local sets is covered by an initial finite subfamily. -/
theorem depth_local_countable_cover_has_finite_prefix
    (C : (Nat → Bool) → Prop) (U : Nat → (Nat → Bool) → Prop)
    (d : Nat) (depth : Nat → Nat)
    (locC : ∀ x y, (∀ j < d, x j = y j) → (C x ↔ C y))
    (locU : ∀ i x y, (∀ j < depth i, x j = y j) → (U i x ↔ U i y))
    (cover : ∀ x, C x → ∃ i, U i x) :
    ∃ N, ∀ x, C x → ∃ i < N, U i x := by
  classical
  apply Classical.byContradiction
  intro fail
  let E := fun n (x : Nat → Bool) => ∀ N, ∃ y, C y ∧
    (∀ j < n, y j = x j) ∧ (∀ i < N, ¬ U i y)
  have base : E 0 (fun _ => false) := by
    intro N
    have failed : ¬ (∀ x, C x → ∃ i < N, U i x) := fun h => fail ⟨N,h⟩
    obtain ⟨y, hy⟩ := Classical.not_forall.mp failed
    have mem : C y := by
      apply Classical.byContradiction
      intro nope
      exact hy (fun h => (nope h).elim)
    refine ⟨y,mem,(fun j hj => (Nat.not_lt_zero j hj).elim),?_⟩
    intro i hi hit
    exact hy (fun _ => ⟨i,hi,hit⟩)
  have extend (n : Nat) (x : Nat → Bool) (good : E n x) :
      E (n+1) (patchBit x n false) ∨ E (n+1) (patchBit x n true) := by
    by_cases left : E (n+1) (patchBit x n false)
    · exact Or.inl left
    · have right : E (n+1) (patchBit x n true) := by
        apply Classical.byContradiction
        intro bad
        change ¬ (∀ N, ∃ y, C y ∧ (∀ j < n+1, y j = patchBit x n false j) ∧
          (∀ i < N, ¬ U i y)) at left
        change ¬ (∀ N, ∃ y, C y ∧ (∀ j < n+1, y j = patchBit x n true j) ∧
          (∀ i < N, ¬ U i y)) at bad
        obtain ⟨N,hN⟩ := Classical.not_forall.mp left
        obtain ⟨M,hM⟩ := Classical.not_forall.mp bad
        obtain ⟨y,hy,pref,lost⟩ := good (max N M)
        have next := agrees_patchBit x y n pref
        cases seen : y n with
        | false =>
            rw [seen] at next
            exact hN ⟨y,hy,next,fun i hi => lost i (Nat.lt_of_lt_of_le hi (Nat.le_max_left _ _))⟩
        | true =>
            rw [seen] at next
            exact hM ⟨y,hy,next,fun i hi => lost i (Nat.lt_of_lt_of_le hi (Nat.le_max_right _ _))⟩
      exact Or.inr right
  let path := escapePath E
  have alive (n : Nat) : E n (path n) := by
    induction n with
    | zero => exact base
    | succ n ih =>
        change E (n+1) (if E (n+1) (patchBit (path n) n false) then
          patchBit (path n) n false else patchBit (path n) n true)
        split
        · assumption
        · exact (extend n (path n) ih).resolve_left (by assumption)
  have adjacent (n j : Nat) (lt : j < n) : path (n+1) j = path n j := by
    change (if E (n+1) (patchBit (path n) n false) then
        patchBit (path n) n false else patchBit (path n) n true) j = path n j
    split <;> exact patchBit_before _ _ _ _ lt
  let x : Nat → Bool := fun j => path (j+1) j
  have coherent (n : Nat) : ∀ j < n, path n j = x j := by
    induction n with
    | zero => exact fun _ hj => (Nat.not_lt_zero _ hj).elim
    | succ n ih =>
        intro j hj
        by_cases eq : j=n
        · subst j
          rfl
        · have lt : j < n := by omega
          exact (adjacent n j lt).trans (ih j lt)
  obtain ⟨y,hy,pref,_⟩ := alive d 0
  have hx : C x := (locC y x (fun j hj => (pref j hj).trans (coherent d j hj))).mp hy
  obtain ⟨i,hit⟩ := cover x hx
  obtain ⟨z,_,zpref,lost⟩ := alive (depth i) (i+1)
  have hitZ : U i z :=
    (locU i z x (fun j hj => (zpref j hj).trans (coherent (depth i) j hj))).mpr hit
  exact lost i (Nat.lt_succ_self _) hitZ

end FairPrefixCompact

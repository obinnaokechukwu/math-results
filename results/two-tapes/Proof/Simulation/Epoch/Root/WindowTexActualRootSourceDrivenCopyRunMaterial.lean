module

public import TwoTapes.Physical
import Lean.Elab.Tactic.Omega

@[expose] public section

namespace TwoTapes.Physical.Preparation

abbrev texActualRootSourceDrivenCopyModeMaterial : Fin 3 := 0
abbrev texActualRootSourceDrivenAdvanceModeMaterial : Fin 3 := 1
abbrev texActualRootSourceDrivenDoneModeMaterial : Fin 3 := 2

/-- Three fixed states, independent of the ruler length. The end test
uses only the protected end field in the immutable source A word. -/
def texActualRootSourceDrivenCopyTableMaterial {a b : Nat} (high : Fin a → Bool) (put : Fin b → Fin a → Fin b) :
    Table 3 a b :=
  fun q x y =>
    if q = texActualRootSourceDrivenCopyModeMaterial then
      ⟨if high x
          then texActualRootSourceDrivenDoneModeMaterial else texActualRootSourceDrivenAdvanceModeMaterial,
        x, put y x,
        .stay, .stay⟩
    else if q = texActualRootSourceDrivenAdvanceModeMaterial then
      ⟨texActualRootSourceDrivenCopyModeMaterial, x, y, .right, .right⟩
    else ⟨q, x, y, .stay, .stay⟩

/-- Exact contents after i paid copy rows. The preexisting complete B word
is the base at each column; only the selected record lane is replaced. -/
def texActualRootSourceDrivenLoadedPrefixMaterial {a b : Nat}
    (c : Configuration 3 a b)
    (put : Fin b → Fin a → Fin b) (i : Nat) : Int → Fin b :=
  fun z =>
    if c.headB ≤ z ∧ z < c.headB+Int.ofNat i then
      put (c.tapeB z) (c.tapeA (c.headA+(z-c.headB)))
    else c.tapeB z

/-- Exact prefix and first terminal of the arbitrary-size stationary copy.
The source record's protected end bit is genuine input; earlier authorship
and later epoch composition are distinct. -/
theorem texActualRootSourceDrivenLoadRunMaterial {a b : Nat}
    (N : Nat) (high : Fin a → Bool) (put : Fin b → Fin a → Fin b)
    (c : Configuration 3 a b)
    (entry : c.state = texActualRootSourceDrivenCopyModeMaterial)
    (endGuide : ∀ i ≤ 4*N, high (c.tapeA (c.headA+Int.ofNat i)) = decide (i = 4*N))
    (ownsA ownsB writeLane : Int → Prop)
    (readA : ∀ i ≤ 4*N, ownsA (c.headA+Int.ofNat i))
    (readB : ∀ i ≤ 4*N, ownsB (c.headB+Int.ofNat i))
    (writesB : ∀ i ≤ 4*N, writeLane (c.headB+Int.ofNat i)) :
    let R := run (texActualRootSourceDrivenCopyTableMaterial high put) c
    (∀ i ≤ 4*N, R (2*i) =
      ⟨texActualRootSourceDrivenCopyModeMaterial, c.tapeA, texActualRootSourceDrivenLoadedPrefixMaterial c put i,
        c.headA+Int.ofNat i, c.headB+Int.ofNat i⟩) ∧
    (∀ i ≤ 4*N, R (2*i+1) =
      ⟨if i = 4*N then texActualRootSourceDrivenDoneModeMaterial else texActualRootSourceDrivenAdvanceModeMaterial,
        c.tapeA, texActualRootSourceDrivenLoadedPrefixMaterial c put (i+1),
        c.headA+Int.ofNat i, c.headB+Int.ofNat i⟩) ∧
    (∀ t < 8*N+1, (R t).state ≠ texActualRootSourceDrivenDoneModeMaterial) ∧
    R (8*N+1) = ⟨texActualRootSourceDrivenDoneModeMaterial, c.tapeA, texActualRootSourceDrivenLoadedPrefixMaterial c put (4*N+1),
      c.headA+Int.ofNat (4*N), c.headB+Int.ofNat (4*N)⟩ ∧
    (∀ t ≤ 8*N, ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i ≤ 4*N, writeLane (R (2*i)).headB) := by
  intro R
  let T := texActualRootSourceDrivenCopyTableMaterial high put
  let P := c.headB
  let A := c.headA
  let pat := texActualRootSourceDrivenLoadedPrefixMaterial c put
  let C := fun i : Nat => (⟨texActualRootSourceDrivenCopyModeMaterial, c.tapeA, pat i,
    A+Int.ofNat i, P+Int.ofNat i⟩ : Configuration 3 a b)
  let D := fun i : Nat => (⟨if i = 4*N then texActualRootSourceDrivenDoneModeMaterial else texActualRootSourceDrivenAdvanceModeMaterial,
    c.tapeA, pat (i+1), A+Int.ofNat i, P+Int.ofNat i⟩ :
      Configuration 3 a b)
  have hold {m : Nat} (tape : Int → Fin m) (z : Int) : overwrite tape z (tape z) = tape := by
    funext u
    by_cases eq : u = z
    · subst u
      simp [overwrite]
    · simp [overwrite, eq]
  have nextHead (Q : Int) (i : Nat) : Q+Int.ofNat i+1 = Q+Int.ofNat (i+1) := by
    have h : Int.ofNat (i+1) = Int.ofNat i + 1 := rfl
    rw [h, Int.add_assoc]
  have atCurrent (i : Nat) : pat i (P+Int.ofNat i) = c.tapeB (P+Int.ofNat i) := by
    change (if P ≤ P+Int.ofNat i ∧ P+Int.ofNat i < P+Int.ofNat i then _ else _) = _
    exact ite_eq_right (fun h => (lt_irrefl _ h.2))
  have nextPat (i : Nat) :
      overwrite (pat i) (P+Int.ofNat i) (put (c.tapeB (P+Int.ofNat i)) (c.tapeA (A+Int.ofNat i))) =
        pat (i+1) := by
    funext z
    have nxt : P+Int.ofNat (i+1) = P+Int.ofNat i+1 := (nextHead P i).symm
    have nonneg : 0 ≤ Int.ofNat i := Int.natCast_nonneg i
    have inside (r : Nat) (hz : P ≤ z ∧ z < P+Int.ofNat r) :
        pat r z = put (c.tapeB z) (c.tapeA (A+(z-P))) := ite_eq_left hz
    have outside (r : Nat) (hz : ¬ (P ≤ z ∧ z < P+Int.ofNat r)) :
        pat r z = c.tapeB z := ite_eq_right hz
    by_cases eq : z = P+Int.ofNat i
    · have fresh : P ≤ z ∧ z < P+Int.ofNat (i+1) := by
        rw [nxt]
        omega
      have sub : z-P = Int.ofNat i := by omega
      change (if z = P+Int.ofNat i then _ else pat i z) = pat (i+1) z
      rw [ite_eq_left eq, inside (i+1) fresh, sub, eq]
    · change (if z = P+Int.ofNat i then _ else pat i z) = pat (i+1) z
      rw [ite_eq_right eq]
      by_cases old : P ≤ z ∧ z < P+Int.ofNat i
      · have fresh : P ≤ z ∧ z < P+Int.ofNat (i+1) := by
          rw [nxt]
          omega
        rw [inside i old, inside (i+1) fresh]
      · have fresh : ¬ (P ≤ z ∧ z < P+Int.ofNat (i+1)) := by
          rw [nxt]
          omega
        rw [outside i old, outside (i+1) fresh]
  have copy (i : Nat) (hi : i ≤ 4*N) : step T (C i) = D i := by
    have highAt : high (c.tapeA (A+Int.ofNat i)) = decide (i = 4*N) := endGuide i hi
    have row : T (C i).state ((C i).tapeA (C i).headA) ((C i).tapeB (C i).headB) =
        ⟨if i = 4*N then texActualRootSourceDrivenDoneModeMaterial else texActualRootSourceDrivenAdvanceModeMaterial,
          c.tapeA (A+Int.ofNat i),
          put (c.tapeB (P+Int.ofNat i)) (c.tapeA (A+Int.ofNat i)), .stay, .stay⟩ := by
      change T texActualRootSourceDrivenCopyModeMaterial (c.tapeA (A+Int.ofNat i)) (pat i (P+Int.ofNat i)) = _
      rw [atCurrent i]
      unfold T texActualRootSourceDrivenCopyTableMaterial
      rw [ite_eq_left (rfl : texActualRootSourceDrivenCopyModeMaterial = texActualRootSourceDrivenCopyModeMaterial), highAt]
      by_cases h : i = 4*N
      · simp [h]
      · simp [h]
    unfold step
    rw [row]
    change (⟨_, overwrite c.tapeA (A+Int.ofNat i) (c.tapeA (A+Int.ofNat i)),
      overwrite (pat i) (P+Int.ofNat i) _, A+Int.ofNat i+0, P+Int.ofNat i+0⟩ :
        Configuration 3 a b) = _
    simp only [hold, nextPat, Int.add_zero, D]
  have advance (i : Nat) (hi : i < 4*N) : step T (D i) = C (i+1) := by
    have ne : i ≠ 4*N := Nat.ne_of_lt hi
    have mode : (D i).state = texActualRootSourceDrivenAdvanceModeMaterial := by
      change (if i = 4*N then _ else _) = _
      exact ite_eq_right ne
    have row : T (D i).state ((D i).tapeA (D i).headA) ((D i).tapeB (D i).headB) =
        ⟨texActualRootSourceDrivenCopyModeMaterial, (D i).tapeA (D i).headA, (D i).tapeB (D i).headB, .right, .right⟩ := by
      rw [mode]
      rfl
    unfold step
    rw [row]
    change (⟨_, overwrite c.tapeA (A+Int.ofNat i) (c.tapeA (A+Int.ofNat i)),
      overwrite (pat (i+1)) (P+Int.ofNat i) (pat (i+1) (P+Int.ofNat i)),
      A+Int.ofNat i+1, P+Int.ofNat i+1⟩ :
        Configuration 3 a b) = _
    simp only [hold, nextHead A, nextHead P, C]
  have even (i : Nat) (hi : i ≤ 4*N) : R (2*i) = C i := by
    induction i with
    | zero =>
      have empty : pat 0 = c.tapeB := by
        funext z
        change (if P ≤ z ∧ z < P+0 then _ else _) = _
        exact ite_eq_right (by omega)
      change c = C 0
      cases c
      simp_all [C, A, P]
    | succ i ih =>
      have low : i < 4*N := by omega
      have clock : 2*(i+1) = (2*i+1)+1 := by omega
      rw [clock]
      change step T (step T (R (2*i))) = _
      rw [ih low.le, copy i low.le, advance i low]
  have odd (i : Nat) (hi : i ≤ 4*N) : R (2*i+1) = D i := by
    change step T (R (2*i)) = _
    rw [even i hi, copy i hi]
  have exactEnd : 8*N+1 = 2*(4*N)+1 := by omega
  refine ⟨even, odd, ?_, ?_, ?_, ?_⟩
  · intro t ht
    let i := t/2
    have hp : t%2 = 0 ∨ t%2 = 1 := by omega
    have hi : i ≤ 4*N := by dsimp only [i]; omega
    rcases hp with h | h
    · have clock : t = 2*i := by dsimp only [i]; omega
      rw [clock, even i hi]
      change (0 : Fin 3) ≠ 2
      decide
    · have low : i < 4*N := by dsimp only [i]; omega
      have clock : t = 2*i+1 := by dsimp only [i]; omega
      rw [clock, odd i hi]
      change (if i = 4*N then texActualRootSourceDrivenDoneModeMaterial else texActualRootSourceDrivenAdvanceModeMaterial) ≠
        texActualRootSourceDrivenDoneModeMaterial
      rw [ite_eq_right (Nat.ne_of_lt low)]
      decide
  · rw [exactEnd, odd (4*N) (Nat.le_refl _)]
    change (⟨if 4*N = 4*N then texActualRootSourceDrivenDoneModeMaterial else texActualRootSourceDrivenAdvanceModeMaterial,
      c.tapeA, texActualRootSourceDrivenLoadedPrefixMaterial c put (4*N+1),
      c.headA+Int.ofNat (4*N), c.headB+Int.ofNat (4*N)⟩ :
        Configuration 3 a b) = _
    rw [ite_eq_left (rfl : 4*N = 4*N)]
  · intro t ht
    let i := t/2
    have hp : t%2 = 0 ∨ t%2 = 1 := by omega
    have hi : i ≤ 4*N := by dsimp only [i]; omega
    rcases hp with h | h
    · have clock : t = 2*i := by dsimp only [i]; omega
      rw [clock, even i hi]
      exact ⟨readA i hi, readB i hi⟩
    · have clock : t = 2*i+1 := by dsimp only [i]; omega
      rw [clock, odd i hi]
      exact ⟨readA i hi, readB i hi⟩
  · intro i hi
    rw [even i hi]
    exact writesB i hi

end TwoTapes.Physical.Preparation

module

public import WindowTexActualRootFreshGuideCoreMaterial

@[expose] public section

namespace TwoTapes.Physical.Preparation

variable {b rawCount dataCount : Nat} (G : TexActualRootFreshGuideCodecMaterial b rawCount dataCount)

theorem texActualRootFreshGuideClearAtMaterial (tape : Int → Fin b)
    (P : Int) (d : Nat) :
    texActualRootFreshGuideClearedPrefixMaterial G tape P d (P+Int.ofNat d) =
      tape (P+Int.ofNat d) :=
  ite_eq_right (fun h => (lt_irrefl _ h.2))

theorem texActualRootFreshGuideClearNextMaterial (tape : Int → Fin b)
    (P : Int) (d : Nat) :
    overwrite (texActualRootFreshGuideClearedPrefixMaterial G tape P d)
      (P+Int.ofNat d) (texActualRootFreshGuideStoreMaterial G
        (tape (P+Int.ofNat d)) (if d=0 then 1 else 0)) =
    texActualRootFreshGuideClearedPrefixMaterial G tape P (d+1) := by
  funext z
  let clear := texActualRootFreshGuideClearedPrefixMaterial G tape P
  change (if z = P+Int.ofNat d then _ else clear d z) = clear (d+1) z
  have arith : P+Int.ofNat (d+1) = P+Int.ofNat d+1 := by
    change P+(Int.ofNat d+1) = P+Int.ofNat d+1
    exact (Int.add_assoc _ _ _).symm
  have pos : 0 ≤ Int.ofNat d := Int.natCast_nonneg d
  have inside (r : Nat) (hz : P ≤ z ∧ z < P+Int.ofNat r) :
      clear r z = texActualRootFreshGuideStoreMaterial G (tape z) (if z=P then 1 else 0) :=
    ite_eq_left hz
  have outside (r : Nat) (hz : ¬(P ≤ z ∧ z < P+Int.ofNat r)) :
      clear r z = tape z := ite_eq_right hz
  by_cases eq : z = P+Int.ofNat d
  · have fresh : P ≤ z ∧ z < P+Int.ofNat (d+1) := by rw [arith]; omega
    have zero : d=0 ↔ z=P := by
      constructor
      · intro h
        subst d
        change z = P + (0 : Int) at eq
        exact eq.trans (Int.add_zero P)
      · intro hz
        apply Int.ofNat_inj.mp
        apply Int.add_left_cancel (a := P)
        calc
          P+Int.ofNat d = P := eq.symm.trans hz
          _ = P+Int.ofNat 0 := by simp
    have tag : (if d=0 then (1 : Fin 4) else 0) = (if z=P then 1 else 0) :=
      if_congr zero rfl rfl
    rw [ite_eq_left eq, inside (d+1) fresh, tag, eq]
  · rw [ite_eq_right eq]
    by_cases old : P ≤ z ∧ z < P+Int.ofNat d
    · have fresh : P ≤ z ∧ z < P+Int.ofNat (d+1) := by rw [arith]; omega
      rw [inside d old, inside (d+1) fresh]
    · have fresh : ¬(P ≤ z ∧ z < P+Int.ofNat (d+1)) := by rw [arith]; omega
      rw [outside d old, outside (d+1) fresh]

def texActualRootFreshGuideAfterPaintModeMaterial (p : Fin 4) : Fin 10 :=
  ⟨2*p.val+1, by have h := p.isLt; omega⟩

def texActualRootFreshGuideAfterBackAModeMaterial (p : Fin 3) : Fin 10 :=
  ⟨2*p.val+2, by have h := p.isLt; omega⟩

theorem texActualRootFreshGuideActualPaintRowMaterial {u : Nat} (lowA highA : Fin u → Bool)
    (p : Fin 4) (x : Fin u) (y : Fin b) :
    texActualRootFreshGuideAuthorTableMaterial G lowA highA
      (texActualRootFreshGuidePaintModeMaterial p) x y =
    texActualRootFreshGuidePaintRowMaterial G lowA highA
      (decide (p.val=0)) (texActualRootFreshGuidePaintModeMaterial p) (texActualRootFreshGuideAfterPaintModeMaterial p) x y := by
  have hs : p.val=0 ∨ p.val=1 ∨ p.val=2 ∨ p.val=3 := by
    have h := p.isLt
    omega
  rcases hs with h | h | h | h
  · have hp : p=(0 : Fin 4) := Fin.ext h
    subst p
    rfl
  · have hp : p=(1 : Fin 4) := Fin.ext h
    subst p
    rfl
  · have hp : p=(2 : Fin 4) := Fin.ext h
    subst p
    rfl
  · have hp : p=(3 : Fin 4) := Fin.ext h
    subst p
    rfl

theorem texActualRootFreshGuideActualBackARowMaterial {u : Nat} (lowA highA : Fin u → Bool)
    (p : Fin 3) (x : Fin u) (y : Fin b) :
    texActualRootFreshGuideAuthorTableMaterial G lowA highA
      (texActualRootFreshGuideBackAModeMaterial p) x y =
    texActualRootFreshGuideBackARowMaterial lowA (texActualRootFreshGuideBackAModeMaterial p) (texActualRootFreshGuideAfterBackAModeMaterial p) x y := by
  have hs : p.val=0 ∨ p.val=1 ∨ p.val=2 := by
    have h := p.isLt
    omega
  rcases hs with h | h | h
  · have hp : p=(0 : Fin 3) := Fin.ext h
    subst p
    rfl
  · have hp : p=(1 : Fin 3) := Fin.ext h
    subst p
    rfl
  · have hp : p=(2 : Fin 3) := Fin.ext h
    subst p
    rfl

private theorem texActualRootFreshGuideRestoreSameMaterial {q : Nat} (tape : Int → Fin q) (z : Int) :
    overwrite tape z (tape z) = tape := by
  funext i
  by_cases h : i=z
  · subst i
    simp [overwrite]
  · simp [overwrite, h]

theorem texActualRootFreshGuideActualPaintStepMaterial {u : Nat} (lowA highA : Fin u → Bool) (p : Fin 4)
    (c : Configuration 10 u b) (mode : c.state = texActualRootFreshGuidePaintModeMaterial p) :
    let x := c.tapeA c.headA
    let y := c.tapeB c.headB
    let write := texActualRootFreshGuideStoreMaterial G y
      (if decide (p.val=0) && lowA x then 1 else 0)
    step (texActualRootFreshGuideAuthorTableMaterial G lowA highA) c =
      ⟨if highA x then texActualRootFreshGuideAfterPaintModeMaterial p else texActualRootFreshGuidePaintModeMaterial p,
        c.tapeA, overwrite c.tapeB c.headB write, (if highA x then c.headA else c.headA+1),
        c.headB+1⟩ := by
  intro x y write
  have row : texActualRootFreshGuideAuthorTableMaterial G lowA highA
      c.state x y = texActualRootFreshGuidePaintRowMaterial G lowA highA
        (decide (p.val=0)) (texActualRootFreshGuidePaintModeMaterial p) (texActualRootFreshGuideAfterPaintModeMaterial p) x y := by
    rw [mode]
    exact texActualRootFreshGuideActualPaintRowMaterial G lowA highA p x y
  unfold step
  change (let i := texActualRootFreshGuideAuthorTableMaterial G lowA highA c.state x y
          ; (⟨i.state, overwrite c.tapeA c.headA i.writeA, overwrite c.tapeB c.headB i.writeB,
              c.headA+i.moveA.delta, c.headB+i.moveB.delta⟩ :
                Configuration 10 u b)) = _
  rw [row]
  cases h : highA x <;>
    simp [texActualRootFreshGuidePaintRowMaterial, h, Motion.delta, texActualRootFreshGuideRestoreSameMaterial, write, x]

theorem texActualRootFreshGuideActualBackAStepMaterial {u : Nat} (lowA highA : Fin u → Bool) (p : Fin 3)
    (c : Configuration 10 u b) (mode : c.state = texActualRootFreshGuideBackAModeMaterial p) :
    let x := c.tapeA c.headA
    step (texActualRootFreshGuideAuthorTableMaterial G lowA highA) c =
      ⟨if lowA x then texActualRootFreshGuideAfterBackAModeMaterial p else texActualRootFreshGuideBackAModeMaterial p,
        c.tapeA, c.tapeB, (if lowA x then c.headA else c.headA-1), c.headB⟩ := by
  intro x
  let y := c.tapeB c.headB
  have row : texActualRootFreshGuideAuthorTableMaterial G lowA highA
      c.state x y = texActualRootFreshGuideBackARowMaterial lowA (texActualRootFreshGuideBackAModeMaterial p) (texActualRootFreshGuideAfterBackAModeMaterial p) x y := by
    rw [mode]
    exact texActualRootFreshGuideActualBackARowMaterial G lowA highA p x y
  unfold step
  change (let i := texActualRootFreshGuideAuthorTableMaterial G lowA highA c.state x y
          ; (⟨i.state, overwrite c.tapeA c.headA i.writeA, overwrite c.tapeB c.headB i.writeB,
              c.headA+i.moveA.delta, c.headB+i.moveB.delta⟩ :
                Configuration 10 u b)) = _
  rw [row]
  cases h : lowA x <;>
    simp [texActualRootFreshGuideBackARowMaterial, h, Motion.delta, texActualRootFreshGuideRestoreSameMaterial, x, y, sub_eq_add_neg]

end TwoTapes.Physical.Preparation

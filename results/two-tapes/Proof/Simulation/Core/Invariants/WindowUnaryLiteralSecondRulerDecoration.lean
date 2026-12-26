module
public import WindowUnaryConsumedPackedCodec

@[expose] public section
namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Reserve the actual second-ruler lanes in the initial alphabet.
Both additional B digits are separate from the whole old word,
which may already contain its long guide and corrected short exponent. -/
def literalSecondRulerDecorate {s a b : Nat} (ha : 0<a) (hb : 0<b)
    (tagsA tagsCount tagsB : Int → Fin 4) (c : Configuration s a b) :
    Configuration s (ConsumedPackedA a) (ConsumedPackedB b) :=
  ⟨c.state,
    (fun z => unitRulerPack ha (c.tapeA z) (tagsA z)),
    (fun z => unitRulerPack (consumedInnerPositive b hb)
      (unitRulerPack hb (c.tapeB z) (tagsCount z)) (tagsB z)),
    c.headA,c.headB⟩

/-- Lift a real old table over new ruler lanes. The controller sees
the exact old raw words and changes only those words, never new digits. -/
def literalSecondRulerLift {s a b : Nat} (ha : 0<a) (hb : 0<b) (old : Table s a b) :
    Table s (ConsumedPackedA a) (ConsumedPackedB b) :=
  fun q x y =>
    let r := old q (unitRulerOld ha x) (consumedPackedKeepB hb y)
    ⟨r.state,unitRulerPack ha r.writeA (unitRulerBits x),
      unitRulerPack (consumedInnerPositive b hb)
        (unitRulerPack hb r.writeB (unitRulerBits (consumedPackedInner hb y)))
        (unitRulerBits y),r.moveA,r.moveB⟩

private theorem decorateOverwrite {u v : Nat} (f : Int → Fin u → Fin v)
    (t : Int → Fin u) (z : Int) (x : Fin u) :
    overwrite (fun i => f i (t i)) z (f z x)=fun i => f i (overwrite t z x i) := by
  funext i
  by_cases eq : i=z
  · subst i
    simp [overwrite]
  · simp [overwrite,eq]

/-- Exact old physical computation on a widened alphabet: no
run-time reseeding, movement, or hidden clock between old stages. -/
theorem literalSecondRulerLiftRun {s a b : Nat} (ha : 0<a) (hb : 0<b)
    (old : Table s a b) (tagsA tagsCount tagsB : Int → Fin 4)
    (c : Configuration s a b) (t : Nat) :
    run (literalSecondRulerLift ha hb old) (literalSecondRulerDecorate ha hb tagsA tagsCount tagsB c) t=
      literalSecondRulerDecorate ha hb tagsA tagsCount tagsB (run old c t) := by
  let D := literalSecondRulerDecorate (s := s) ha hb tagsA tagsCount tagsB
  let T := literalSecondRulerLift ha hb old
  let p := consumedInnerPositive b hb
  have one (x : Configuration s a b) : step T (D x)=D (step old x) := by
    let y := old x.state (x.tapeA x.headA) (x.tapeB x.headB)
    let aa := unitRulerPack ha (x.tapeA x.headA) (tagsA x.headA)
    let mid := unitRulerPack hb (x.tapeB x.headB) (tagsCount x.headB)
    let bb := unitRulerPack p mid (tagsB x.headB)
    have aRead : unitRulerOld ha aa=x.tapeA x.headA := (unitRulerPackFields ha _ _).1
    have aTag : unitRulerBits aa=tagsA x.headA := (unitRulerPackFields ha _ _).2
    have bMid : consumedPackedInner hb bb=mid := (unitRulerPackFields p _ _).1
    have bRead : consumedPackedKeepB hb bb=x.tapeB x.headB := by
      unfold consumedPackedKeepB
      rw [bMid]
      exact (unitRulerPackFields hb _ _).1
    have countTag : unitRulerBits (consumedPackedInner hb bb)=tagsCount x.headB := by
      rw [bMid]
      exact (unitRulerPackFields hb _ _).2
    have bTag : unitRulerBits bb=tagsB x.headB := (unitRulerPackFields p _ _).2
    have row : T x.state aa bb=
        ⟨y.state,unitRulerPack ha y.writeA (tagsA x.headA),
          unitRulerPack p (unitRulerPack hb y.writeB (tagsCount x.headB)) (tagsB x.headB),
          y.moveA,y.moveB⟩ := by
      unfold T literalSecondRulerLift
      dsimp only
      rw [aRead,bRead,aTag,countTag,bTag]
    unfold step D literalSecondRulerDecorate
    dsimp only
    change (let w := T x.state aa bb;
      (⟨w.state,overwrite (fun i => unitRulerPack ha (x.tapeA i) (tagsA i)) x.headA w.writeA,
        overwrite (fun i => unitRulerPack p (unitRulerPack hb (x.tapeB i) (tagsCount i)) (tagsB i))
          x.headB w.writeB,x.headA+w.moveA.delta,x.headB+w.moveB.delta⟩ :
        Configuration s (ConsumedPackedA a) (ConsumedPackedB b)))=_
    rw [row]
    dsimp only
    have writeA := decorateOverwrite (fun i u => unitRulerPack ha u (tagsA i))
      x.tapeA x.headA y.writeA
    have writeB := decorateOverwrite
      (fun i u => unitRulerPack p (unitRulerPack hb u (tagsCount i)) (tagsB i))
      x.tapeB x.headB y.writeB
    rw [writeA,writeB]
  induction t with
  | zero => rfl
  | succ t ih =>
    change step T (run T (D c) t)=D (step old (run old c t))
    rw [ih]
    exact one _

end TwoTapes.Physical.Preparation

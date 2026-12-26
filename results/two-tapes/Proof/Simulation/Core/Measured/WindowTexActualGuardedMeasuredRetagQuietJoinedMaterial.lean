module
public import WindowTexActualR6MovingFitShiftSeamMaterial
public import WindowTexActualFixedOldQuietPhysicalPrefixMaterial
public import WindowTexActualRunWorkPrefixJoinMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- The exact actual guarded rows of a local measured bank suffice to
replay all attained paid prefixes on the single fixed S. It keeps
actual quiet Work, reports, and ownership at every paid date, including
the real retagged producing terminal. No hypothetical initial step. -/
theorem texActualGuardedMeasuredRetagQuietJoinedMaterial {n Q a b u v k g : Nat}
    (localTable : Table n a b) (S : Table Q a b) (mode output : Fin n→Fin Q)
    (live : Fin n→Prop) (c : Configuration n a b) (paid : Nat)
    (rows : ∀ i,live i→∀ x y,let row:=localTable i x y
      S (mode i) x y=⟨output row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩)
    (before : ∀ t<paid,live (run localTable c t).state ∧ output (run localTable c t).state=mode (run localTable c t).state)
    (zero returned : Fin Q) (launch : Fin u) (high : Fin a→Bool)
    (unit : OriginalPaperPreWorkProgram 2 k (TexUnitMountedControl u v k g)
      (TexTwoTapeOriginalWord a b) (Fin g))
    (fixed : Fin v) (source : CommandSchedule (OriginalPaperParallelAction k (Fin g))) (coins : CoinTable)
    (ordinal coin cursor : Nat) (latch : Option (LatchedInput (OriginalPaperParallelAction k (Fin g))))
    (ownsA ownsB : Int→Prop)
    (away : ∀ i,live i→mode i≠zero)
    (visits : ∀ t≤paid,ownsA (run localTable c t).headA∧ownsB (run localTable c t).headB) :
    let seed:=texActualMovingRetagCfgMaterial output c
    let R:=run S seed
    let P:=texUnitSplitOriginalProgram S zero returned launch high unit
    let wrap (d : Configuration Q a b):=texActualNonrootPhysicalWrap (u:=u) d fixed ordinal coin cursor latch
    ∀ (prior : Nat) (start : TrailingState 2 (OriginalPaperPreDriverPhase (TexUnitSplitControl Q u v k g))
      (TexTwoTapeOriginalWord a b) (OriginalPaperParallelAction k (Fin g)))
      (reports : List (TrailingReport 2 (OriginalPaperParallelAction k (Fin g)) (Fin k→Fin g))),
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins prior start=some (wrap seed,reports) →
    (∀ t≤prior,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
      ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) →
    (∀ t≤paid,R t=texActualMovingRetagCfgMaterial output (run localTable c t)) ∧
    texUnitOriginalRunWork (originalPaperPreDriver P) source coins (prior+paid) start=
      some (wrap (R paid),reports++texTwoTapeOriginalQuietReports R cursor ordinal 0 paid) ∧
    (∀ t≤prior+paid,∀ z rs,texUnitOriginalRunWork (originalPaperPreDriver P) source coins t start=some (z,rs) →
      ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) :=by
  intro seed R P wrap prior start reports priorWork priorFence
  have physics (t : Nat) : t≤paid→R t=texActualMovingRetagCfgMaterial output (run localTable c t) :=by
    induction t with
    | zero=>intro _; rfl
    | succ t ih=>
      intro ht
      have early : t<paid:=ht
      have previous:=ih early.le
      change step S (R t)=texActualMovingRetagCfgMaterial output (step localTable (run localTable c t))
      rw [previous]
      let d:=run localTable c t
      change step S (texActualMovingRetagCfgMaterial output d)=texActualMovingRetagCfgMaterial output (step localTable d)
      obtain ⟨liveNow,stateEq⟩:=before t early
      have row:=rows d.state liveNow (d.tapeA d.headA) (d.tapeB d.headB)
      unfold texActualMovingRetagCfgMaterial step
      dsimp only
      rw [stateEq,row]
  have safe (t : Nat) (early : t<paid) : (R t).state≠zero:=by
    rw [physics t early.le]
    change output (run localTable c t).state≠zero
    rw [(before t early).2]
    exact away _ (before t early).1
  have quiet:=texActualFixedOldQuietPhysicalPrefixMaterial S zero returned launch high unit fixed seed source coins ordinal coin cursor paid latch safe
  have localFence (t : Nat) (ht : t≤paid) (z) (rs)
      (h : texUnitOriginalRunWork (originalPaperPreDriver P) source coins t (wrap seed)=some (z,rs)) :
      ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1) :=by
    have eq : wrap (R t)=z:=congrArg Prod.fst (Option.some.inj ((quiet t ht).symm.trans h))
    rw [←eq]
    change ownsA (R t).headA∧ownsB (R t).headB
    rw [physics t ht]
    exact visits t ht
  have joined:=texActualRunWorkJoinEveryPrefixMaterial (originalPaperPreDriver P) source coins prior paid
    start (wrap seed) (wrap (R paid)) reports (texTwoTapeOriginalQuietReports R cursor ordinal 0 paid)
    (fun z=>ownsA (z.work.header.heads 0)∧ownsB (z.work.header.heads 1)) priorWork (quiet paid le_rfl) priorFence localFence
  exact ⟨physics,joined.1,joined.2⟩

end TwoTapes.Physical.Preparation

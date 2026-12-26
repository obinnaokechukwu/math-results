module
public import WindowTexFixedActualWidthStageProjectionMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual fixed width scan and the two actual read-only returns
are one physical spliced run. The paid lengths are precisely s, u,
s where u=s-e; the handoff executes the first return row without an
extra tick. The old selected width word and both retained ruler fields
are observed in their real nested physical A carrier. -/
theorem texFixedActualWidthStageThroughPaidRoundTripMaterial {a b pa pb tag r : Nat}
    (ha0 : 0<a) (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    {U : UnaryCountCodec a b pa pb} (S : LiteralShortCopyFields (p:=tag) U)
    (s e : Nat) (positive : 0<e) (strict : e<s)
    (c : Configuration 4 (TexFixedSecondFullA r (UnitRulerB a)) b) (entry : c.state=0)
    (header : unaryCountHeader U c.tapeB c.headB s)
    (short : literalShortExtent S c.headB c.tapeB e)
    (ownsA ownsB stage : Int → Prop)
    (read : ∀ i<s, ownsB (unaryCountAddress c.headB i))
    (write : ∀ i<s-e, ownsA (unaryCountAddress c.headA i) ∧ stage (unaryCountAddress c.headA i)) :
    let u := s-e
    let readA := texFixedActualOriginalWidthRead hw ha hA hr
    let markA := fun x : Fin (TexFixedSecondFullA r (UnitRulerB a)) =>
      rulerLowBit (unitRulerBits (readA x))
    let markB := fun y : Fin b => U.first (U.keepB y)
    let bank := texFixedActualWidthStageTableMaterial ha0 hw ha hA hr S
    let rewind := unaryShortTwoRewindTable markA markB
    let R := run (phaseSpliceTable bank rewind (3 : Fin 4) (0 : Fin 4)) (phaseSpliceOldCfg 4 c)
    let duration := s+(u+s)
    let out := R duration
    duration≤3*s ∧
    (∀ t<duration, (R t).state≠phaseSpliceNewMode 4 (3 : Fin 4)) ∧
    out.state=phaseSpliceNewMode 4 (3 : Fin 4) ∧
    out.headA=c.headA ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    (∀ i<u, let z := unaryCountAddress c.headA i
      stage z ∧ rulerLowBit (unitRulerBits (readA (out.tapeA z)))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (readA (out.tapeA z)))=decide (i+1=u)) ∧
    (∀ z, unitRulerOld ha0 (readA (out.tapeA z))=unitRulerOld ha0 (readA (c.tapeA z))) ∧
    (∀ t≤duration, ∀ z, (∀ i<u, z≠unaryCountAddress c.headA i) →
      (R t).tapeA z=c.tapeA z) ∧
    (∀ t≤duration, ownsA (R t).headA ∧ ownsB (R t).headB ∧ (R t).tapeB=c.tapeB) ∧
    (∀ t≤duration, ∀ z,
      unitRulerBits (texFixedSecondARead ha hA hr ((R t).tapeA z))=
        unitRulerBits (texFixedSecondARead ha hA hr (c.tapeA z)) ∧
      unitRulerBits (texPreparedChildRawA hA hr ((R t).tapeA z))=
        unitRulerBits (texPreparedChildRawA hA hr (c.tapeA z))) := by
  intro u readA markA markB bank rewind R duration out
  obtain ⟨atMode,atA,atB,first,owned,paint,oldA,offA⟩ :=
    texFixedActualWidthStageActualScanMaterial ha0 hw ha hA hr S s e positive strict
      c entry header short ownsA ownsB stage read write
  let x := run bank c s
  let localSeed : Configuration 2 (TexFixedSecondFullA r (UnitRulerB a)) b :=
    ⟨0,x.tapeA,x.tapeB,x.headA,x.headB⟩
  let home := run rewind (phaseSpliceOldCfg 2 localSeed)
  have xB : x.tapeB=c.tapeB := (owned s (Nat.le_refl _)).2.2
  have uPos : 0<u := by dsimp [u]; omega
  have sPos : 0<s := by omega
  have lowA (i : Nat) (within : i<u) :
      markA (localSeed.tapeA (c.headA+Int.ofNat i))=decide (i=0) :=
    (paint i within).2.2.1
  have lowB (i : Nat) (within : i<s) :
      markB (localSeed.tapeB (c.headB+Int.ofNat i))=decide (i=0) := by
    change U.first (U.keepB (x.tapeB (unaryCountAddress c.headB i)))=decide (i=0)
    rw [xB]
    exact (header i within).2.1
  have grantA (i : Nat) (within : i<u) : ownsA (c.headA+Int.ofNat i) := (write i within).1
  obtain ⟨left,back,rewindEarly,done,homeA,homeB⟩ :=
    texCounterAuthorUnequalTwoRewind markA markB localSeed c.headA c.headB u s uPos sPos rfl
      atA atB lowA lowB ownsA ownsB grantA read
  have beforeEnd := runPhaseSpliceAtFirst bank rewind (3 : Fin 4) (0 : Fin 4) c s atMode first
  have after (i : Nat) (active : 0<i) : R (s+i)=phaseSpliceNewCfg 4 (home i) := by
    have exactStep := beforeEnd.2 (i-1)
    rw [show i-1+1=i by omega] at exactStep
    exact exactStep
  have terminal : out=phaseSpliceNewCfg 4 (home (u+s)) := after (u+s) (by omega)
  have packedA : (home (u+s)).tapeA=x.tapeA := (back s sPos (Nat.le_refl _)).2.2.1
  have packedB : (home (u+s)).tapeB=x.tapeB := (back s sPos (Nat.le_refl _)).2.2.2.1
  have homeCustody (j : Nat) (bound : j≤u+s) :
      (home j).tapeA=x.tapeA ∧ (home j).tapeB=x.tapeB ∧
      ownsA (home j).headA ∧ ownsB (home j).headB := by
    by_cases early : j≤u
    · obtain ⟨_,_,rawA,rawB,ownA,ownB⟩ := left j early
      exact ⟨rawA,rawB,ownA,ownB⟩
    · let i := j-u
      have iPos : 0<i := by dsimp [i]; omega
      have iBound : i≤s := by dsimp [i]; omega
      have date : j=u+i := by dsimp [i]; omega
      rw [date]
      obtain ⟨_,_,rawA,rawB,ownA,ownB⟩ := back i iPos iBound
      exact ⟨rawA,rawB,ownA,ownB⟩
  have notEarly (t : Nat) (inside : t<duration) :
      (R t).state≠phaseSpliceNewMode 4 (3 : Fin 4) := by
    intro bad
    by_cases old : t≤s
    · have earlier : R t=phaseSpliceOldCfg 4 (run bank c t) := beforeEnd.1 t old
      rw [earlier] at bad
      have val := congrArg Fin.val bad
      change (run bank c t).state.val=4+3 at val
      have bound := (run bank c t).state.isLt
      omega
    · let j := t-s
      have paid : 0<j := by dsimp [j]; omega
      have clock : t=s+j := by dsimp [j]; omega
      have inside' : j<u+s := by dsimp [duration,j] at *; omega
      rw [clock,after j paid] at bad
      have val := congrArg Fin.val bad
      change 4+(home j).state.val=4+3 at val
      exact rewindEarly j inside' (Fin.ext (Nat.add_left_cancel val))
  have stationPrefix (t : Nat) (bound : t≤duration) :
      let w := run bank c (min t s)
      (R t).tapeA=w.tapeA ∧ (R t).tapeB=w.tapeB ∧
        ownsA (R t).headA ∧ ownsB (R t).headB := by
    intro w
    by_cases old : t≤s
    · have earlier : R t=phaseSpliceOldCfg 4 (run bank c t) := beforeEnd.1 t old
      rw [earlier]
      change (run bank c t).tapeA=w.tapeA ∧ (run bank c t).tapeB=w.tapeB ∧
        ownsA (run bank c t).headA ∧ ownsB (run bank c t).headB
      have date : min t s=t := Nat.min_eq_left old
      have h := owned t old
      refine ⟨?_,?_,h.1,h.2.1⟩
      · change (run bank c t).tapeA=(run bank c (min t s)).tapeA
        rw [date]
      · change (run bank c t).tapeB=(run bank c (min t s)).tapeB
        rw [date]
    · let j := t-s
      have paid : 0<j := by dsimp [j]; omega
      have clock : t=s+j := by dsimp [j]; omega
      have inside : j≤u+s := by dsimp [duration,j] at *; omega
      have date : min t s=s := Nat.min_eq_right (by omega)
      have splice : R t=phaseSpliceNewCfg 4 (home j) := by rw [clock,after j paid]
      rw [splice]
      obtain ⟨rawA,rawB,ownA,ownB⟩ := homeCustody j inside
      refine ⟨?_,?_,ownA,ownB⟩
      · change (home j).tapeA=(run bank c (min t s)).tapeA
        rw [date]
        exact rawA
      · change (home j).tapeB=(run bank c (min t s)).tapeB
        rw [date]
        exact rawB
  refine ⟨?_,notEarly,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · dsimp [duration,u]
    omega
  · rw [terminal]
    exact congrArg (phaseSpliceNewMode 4) done
  · rw [terminal]
    exact homeA
  · rw [terminal]
    exact homeB
  · rw [terminal]
    exact packedB.trans xB
  · intro i within z
    rw [terminal]
    change stage z ∧ rulerLowBit (unitRulerBits (readA ((home (u+s)).tapeA z)))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (readA ((home (u+s)).tapeA z)))=decide (i+1=u)
    rw [packedA]
    exact (paint i within).2
  · intro z
    rw [terminal]
    change unitRulerOld ha0 (readA ((home (u+s)).tapeA z))=_
    rw [packedA]
    exact oldA z
  · intro t bound z off
    have keep := (stationPrefix t bound).1
    rw [keep]
    exact offA (min t s) (Nat.min_le_right _ _) z off
  · intro t bound
    have keep := stationPrefix t bound
    have h := owned (min t s) (Nat.min_le_right _ _)
    exact ⟨keep.2.2.1,keep.2.2.2,keep.2.1.trans h.2.2⟩
  · intro t bound z
    rw [(stationPrefix t bound).1]
    exact texFixedActualWidthStageOtherFieldsPrefixMaterial ha0 hw ha hA hr S c (min t s) z

end TwoTapes.Physical.Preparation

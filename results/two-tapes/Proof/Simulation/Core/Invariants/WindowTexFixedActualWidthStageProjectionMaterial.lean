module
public import WindowTexOriginalWidthStageFieldProjectionMaterial
public import WindowTexFixedActualOriginalWidthStage
public import WindowTexOriginalArithmeticWidthStageRoundTrip
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The fixed actual four-mode width scan; only the chosen full-width
word writer differs from the already verified inner width scan. -/
def texFixedActualWidthStageTableMaterial {a b pa pb tag r : Nat}
    (ha0 : 0<a) (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    {U : UnaryCountCodec a b pa pb} (S : LiteralShortCopyFields (p:=tag) U) :
    Table 4 (TexFixedSecondFullA r (UnitRulerB a)) b :=
  texOriginalWidthStageWordRefinement S.last (fun y=>U.last (U.keepB y))
    (texFixedActualOriginalWidthStagePut ha0 hw ha hA hr)

/-- The exact actual fixed writer yields the literal raw selected-lane
write and the native original scan table, on this same paid prefix. -/
theorem texFixedActualWidthStageProjectedRunMaterial {a b pa pb tag r : Nat}
    (ha0 : 0<a) (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    {U : UnaryCountCodec a b pa pb} (S : LiteralShortCopyFields (p:=tag) U)
    (c : Configuration 4 (TexFixedSecondFullA r (UnitRulerB a)) b) (t : Nat) :
    let readA := texFixedActualOriginalWidthRead hw ha hA hr
    let T := texFixedActualWidthStageTableMaterial ha0 hw ha hA hr S
    texWidthFieldProjectCfgMaterial readA (run T c t) =
      run (texOriginalWidthStageTable ha0 S) (texWidthFieldProjectCfgMaterial readA c) t := by
  intro readA T
  have readPut (w : Fin (TexFixedSecondFullA r (UnitRulerB a))) (lo hi : Bool) :
      readA (texFixedActualOriginalWidthStagePut ha0 hw ha hA hr w lo hi)=
        texOriginalWidthStagePut ha0 (readA w) lo hi :=
    (texFixedActualOriginalWidthStageReadback ha0 hw ha hA hr w lo hi).1
  have raw := texOriginalWidthStageWordRefinementNative ha0 S
  rw [← raw]
  exact texWidthFieldProjectRunMaterial readA S.last (fun y=>U.last (U.keepB y))
    (texFixedActualOriginalWidthStagePut ha0 hw ha hA hr)
    (texOriginalWidthStagePut ha0) readPut c t

/-- A field retained by the actual selected width writer is retained by
every physical row, including seek and terminal. No unrelated raw
field is frozen. -/
private theorem widthMaterialRowObserve {A b : Nat} {V : Type}
    (observe : Fin A→V) (shortLast headerLast : Fin b→Bool)
    (put : Fin A→Bool→Bool→Fin A)
    (held : ∀ x lo hi, observe (put x lo hi)=observe x)
    (q : Fin 4) (x : Fin A) (y : Fin b) :
    observe (texOriginalWidthStageWordRefinement shortLast headerLast put q x y).writeA=
      observe x := by
  by_cases hz : q=0
  · subst q
    rw [texOriginalWidthStageWordRefinementSeek]
  · by_cases hPaint : q=1 ∨ q=2
    · rw [texOriginalWidthStageWordRefinementPaint shortLast headerLast put q hPaint]
      exact held x (decide (q=1)) (headerLast y)
    · simp only [texOriginalWidthStageWordRefinement,hz,hPaint,ite_false]

private theorem widthMaterialObserveStep {A b : Nat} {V : Type}
    (observe : Fin A→V) (shortLast headerLast : Fin b→Bool)
    (put : Fin A→Bool→Bool→Fin A)
    (held : ∀ x lo hi, observe (put x lo hi)=observe x)
    (c : Configuration 4 A b) (z : Int) :
    observe ((step (texOriginalWidthStageWordRefinement shortLast headerLast put) c).tapeA z)=
      observe (c.tapeA z) := by
  change observe (overwrite c.tapeA c.headA
    (texOriginalWidthStageWordRefinement shortLast headerLast put c.state
      (c.tapeA c.headA) (c.tapeB c.headB)).writeA z)=observe (c.tapeA z)
  by_cases hz : z=c.headA
  · subst z
    rw [overwrite,ite_eq_left (show c.headA=c.headA from rfl)]
    exact widthMaterialRowObserve observe shortLast headerLast put held
      c.state (c.tapeA c.headA) (c.tapeB c.headB)
  · rw [overwrite,ite_eq_right hz]

/-- Actual other two observed ruler fields stay fixed at every paid
prefix, by the actual fixed writer's readback fields, not by assuming
whole raw A equality inside the writable width lane. -/
theorem texFixedActualWidthStageOtherFieldsPrefixMaterial {a b pa pb tag r : Nat}
    (ha0 : 0<a) (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    {U : UnaryCountCodec a b pa pb} (S : LiteralShortCopyFields (p:=tag) U)
    (c : Configuration 4 (TexFixedSecondFullA r (UnitRulerB a)) b) (t : Nat) (z : Int) :
    let T := texFixedActualWidthStageTableMaterial ha0 hw ha hA hr S
    let out := (run T c t).tapeA z
    unitRulerBits (texFixedSecondARead ha hA hr out)=
        unitRulerBits (texFixedSecondARead ha hA hr (c.tapeA z)) ∧
      unitRulerBits (texPreparedChildRawA hA hr out)=
        unitRulerBits (texPreparedChildRawA hA hr (c.tapeA z)) := by
  intro T out
  let observe := fun w : Fin (TexFixedSecondFullA r (UnitRulerB a)) =>
    (unitRulerBits (texFixedSecondARead ha hA hr w),
      unitRulerBits (texPreparedChildRawA hA hr w))
  let put := texFixedActualOriginalWidthStagePut ha0 hw ha hA hr
  have held (w : Fin (TexFixedSecondFullA r (UnitRulerB a))) (lo hi : Bool) :
      observe (put w lo hi)=observe w := by
    have h := texFixedActualOriginalWidthStageReadback ha0 hw ha hA hr w lo hi
    exact Prod.ext h.2.1 h.2.2
  have all (n : Nat) : observe ((run T c n).tapeA z)=observe (c.tapeA z) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have stepHeld := widthMaterialObserveStep observe S.last (fun y=>U.last (U.keepB y))
        put held (run T c n) z
      exact stepHeld.trans ih
  have final : observe out=observe (c.tapeA z) := all t
  exact ⟨congrArg Prod.fst final,congrArg Prod.snd final⟩

private theorem widthMaterialEcho {a : Nat} (tape : Int→Fin a) (h : Int) :
    overwrite tape h (tape h)=tape := by
  funext z
  by_cases hz : z=h
  · subst z
    simp only [overwrite,ite_true]
  · simp only [overwrite,ite_eq_right hz]

private theorem widthMaterialAddressStep (B : Int) (i : Nat) :
    unaryCountAddress B (i+1)=unaryCountAddress B i+1 := by
  have cast : Int.ofNat (i+1)=Int.ofNat i+(1:Int) := Int.natCast_add i 1
  change B+Int.ofNat (i+1)=B+Int.ofNat i+1
  rw [cast,Int.add_assoc]

/-- The genuine short seek prefix before the selected A paint begins.
This is the mode-zero part of the original measured scan, recovered
from its actual short-last row, not a new clock or a supplied trace. -/
private theorem widthMaterialRawSeek {a b pa pb tag : Nat}
    (ha0 : 0<a) {U : UnaryCountCodec a b pa pb}
    (S : LiteralShortCopyFields (p:=tag) U) (e : Nat)
    (c : Configuration 4 (UnitRulerB a) b) (entry : c.state=0)
    (short : literalShortExtent S c.headB c.tapeB e) :
    ∀ i<e, run (texOriginalWidthStageTable ha0 S) c i=
      ⟨0,c.tapeA,c.tapeB,c.headA,unaryCountAddress c.headB i⟩ := by
  intro i inside
  induction i with
  | zero =>
    change c=⟨0,c.tapeA,c.tapeB,c.headA,c.headB+(0:Int)⟩
    rw [Int.add_zero]
    exact congrArg (fun q : Fin 4 =>
      (⟨q,c.tapeA,c.tapeB,c.headA,c.headB⟩ : Configuration 4 (UnitRulerB a) b)) entry
  | succ i ih =>
    have previous : i<e := by omega
    have last : S.last (c.tapeB (unaryCountAddress c.headB i))=false :=
      (short i previous).2.2.trans (decide_eq_false_iff_not.mpr (by omega))
    have row : texOriginalWidthStageTable ha0 S 0 (c.tapeA c.headA)
        (c.tapeB (unaryCountAddress c.headB i))=
        ⟨0,c.tapeA c.headA,c.tapeB (unaryCountAddress c.headB i),.stay,.right⟩ := by
      rw [texOriginalWidthStageSeekRow,last]
      rfl
    change step (texOriginalWidthStageTable ha0 S) (run (texOriginalWidthStageTable ha0 S) c i)=_
    rw [ih previous]
    unfold step
    dsimp only
    rw [row,widthMaterialEcho,widthMaterialEcho,widthMaterialAddressStep]
    simp only [Motion.delta,Int.add_zero]

/-- The fixed actual scan at the original s paid ticks, with the
original positive short extent and the actual physical leases. The
complete width-lane statements of the old scan hold for the decoded
lane, and offstage whole physical A words stay unchanged because the
only write locations are the actually visited paint addresses. -/
theorem texFixedActualWidthStageActualScanMaterial {a b pa pb tag r : Nat}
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
    let R := run (texFixedActualWidthStageTableMaterial ha0 hw ha hA hr S) c
    let out := R s
    out.state=3 ∧ out.headA=unaryCountAddress c.headA (u-1) ∧
    out.headB=unaryCountAddress c.headB (s-1) ∧
    (∀ t<s, (R t).state≠3) ∧
    (∀ t≤s, ownsA (R t).headA ∧ ownsB (R t).headB ∧ (R t).tapeB=c.tapeB) ∧
    (∀ i<u, let z := unaryCountAddress c.headA i
      (R (e+i)).headA=z ∧ stage z ∧
      rulerLowBit (unitRulerBits (readA (out.tapeA z)))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (readA (out.tapeA z)))=decide (i+1=u)) ∧
    (∀ z, unitRulerOld ha0 (readA (out.tapeA z))=unitRulerOld ha0 (readA (c.tapeA z))) ∧
    (∀ t≤s, ∀ z, (∀ i<u, z≠unaryCountAddress c.headA i) →
      (R t).tapeA z=c.tapeA z) := by
  intro u readA R out
  let T := texFixedActualWidthStageTableMaterial ha0 hw ha hA hr S
  let c0 := texWidthFieldProjectCfgMaterial readA c
  let Q := run (texOriginalWidthStageTable ha0 S) c0
  have projected (t : Nat) : texWidthFieldProjectCfgMaterial readA (R t)=Q t :=
    texFixedActualWidthStageProjectedRunMaterial ha0 hw ha hA hr S c t
  have qState (t : Nat) : (R t).state=(Q t).state :=
    congrArg (fun x : Configuration 4 (UnitRulerB a) b => x.state) (projected t)
  have qA (t : Nat) : (R t).headA=(Q t).headA :=
    congrArg (fun x : Configuration 4 (UnitRulerB a) b => x.headA) (projected t)
  have qB (t : Nat) : (R t).headB=(Q t).headB :=
    congrArg (fun x : Configuration 4 (UnitRulerB a) b => x.headB) (projected t)
  have qTapeB (t : Nat) : (R t).tapeB=(Q t).tapeB :=
    congrArg (fun x : Configuration 4 (UnitRulerB a) b => x.tapeB) (projected t)
  have qTapeA (t : Nat) (z : Int) : readA ((R t).tapeA z)=(Q t).tapeA z :=
    congrArg (fun x : Configuration 4 (UnitRulerB a) b => x.tapeA z) (projected t)
  obtain ⟨mode,atA,atB,owned,paint,oldA,_⟩ :=
    texOriginalWidthStageActualScan ha0 S s e positive strict c0 entry header short
      ownsA ownsB stage read write
  have first (t : Nat) (inside : t<s) : (R t).state≠3 := by
    rw [qState t]
    exact (texOriginalWidthStageNoEarlyTerminal ha0 S s c0 entry header t inside).1
  have preSeek (t : Nat) (inside : t<e) : (R t).state=0 := by
    rw [qState t]
    exact congrArg (fun x : Configuration 4 (UnitRulerB a) b => x.state)
      (widthMaterialRawSeek ha0 S e c0 entry short t inside)
  have offstage (t : Nat) (bound : t≤s) (z : Int)
      (off : ∀ i<u, z≠unaryCountAddress c.headA i) :
      (R t).tapeA z=c.tapeA z := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have earlier : t≤s := Nat.le_of_succ_le bound
      let x := R t
      change (step T x).tapeA z=c.tapeA z
      by_cases seek : t<e
      · have zero : x.state=0 := preSeek t seek
        unfold step
        dsimp only
        change overwrite x.tapeA x.headA
          (texOriginalWidthStageWordRefinement S.last (fun y=>U.last (U.keepB y))
           (texFixedActualOriginalWidthStagePut ha0 hw ha hA hr) x.state
           (x.tapeA x.headA) (x.tapeB x.headB)).writeA z=_
        rw [zero,texOriginalWidthStageWordRefinementSeek,widthMaterialEcho]
        exact ih earlier
      · let i := t-e
        have within : i<u := by dsimp [i,u]; omega
        have clock : t=e+i := by dsimp [i]; omega
        have hx : x.headA=unaryCountAddress c.headA i := by
          change (R t).headA=_
          rw [clock,qA]
          exact (paint i within).1
        have outside : z≠x.headA := by rw [hx]; exact off i within
        unfold step
        dsimp only
        rw [overwrite,ite_eq_right outside]
        exact ih earlier
  refine ⟨(qState s).trans mode,(qA s).trans atA,(qB s).trans atB,first,?_,?_,?_,offstage⟩
  · intro t within
    rw [qA t,qB t,qTapeB t]
    exact owned t within
  · intro i within z
    change (R (e+i)).headA=z ∧ stage z ∧
      rulerLowBit (unitRulerBits (readA ((R s).tapeA z)))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (readA ((R s).tapeA z)))=decide (i+1=u)
    rw [qA (e+i),qTapeA s z]
    exact paint i within
  · intro z
    change unitRulerOld ha0 (readA ((R s).tapeA z))=unitRulerOld ha0 (readA (c.tapeA z))
    rw [qTapeA s z]
    exact oldA z

end TwoTapes.Physical.Preparation

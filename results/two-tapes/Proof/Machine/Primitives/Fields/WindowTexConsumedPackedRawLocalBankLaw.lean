module
public import WindowUnaryConsumedPackedCodec
public import WindowUnaryConsumedScheduleCore
public import WindowUnaryRulerDouble
public import WindowUnaryRulerAlternation

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Real outer ruler selectors used by both raw consumed-packed banks.
Singleton cases are the literal protected codec writes. -/
def texConsumedPackedOuterRulerView {a b : Nat} (ha : 0<a) (hb : 0<b)
    (token first last : Fin b → Bool) :
    UnaryCountRulerView (packedUnaryCount a b ha hb token first last) where
  lowA w := rulerLowBit (unitRulerBits w)
  highA w := rulerHighBit (unitRulerBits w)
  lowB w := rulerLowBit (unitRulerBits w)
  highB w := rulerHighBit (unitRulerBits w)
  seedA := by
    intro w
    have bits := (unitRulerPackFields ha (unitRulerOld ha w) (rulerTwoBits true true)).2
    have read := rulerTwoBitsRead true true
    exact ⟨(congrArg rulerLowBit bits).trans read.1,(congrArg rulerHighBit bits).trans read.2⟩
  seedB := by
    intro w
    have hi := consumedInnerPositive b hb
    have bits := (unitRulerPackFields hi (consumedPackedInner hb w) (rulerTwoBits true true)).2
    have read := rulerTwoBitsRead true true
    exact ⟨(congrArg rulerLowBit bits).trans read.1,(congrArg rulerHighBit bits).trans read.2⟩

private theorem texLeaseIndexOfPhysicalBounds (base pos : Int) (width : Nat) (positive : 0<width)
    (lo : base≤pos) (hi : pos≤base+Int.ofNat (width-1)) :
    ∃ k<width, pos=unaryCountAddress base k := by
  let k := (pos-base).toNat
  have room : 0≤pos-base := by omega
  have exactCast : Int.ofNat k=pos-base := Int.toNat_of_nonneg room
  have gap : pos-base≤Int.ofNat (width-1) := by omega
  have castLe : Int.ofNat k≤Int.ofNat (width-1) := exactCast.le.trans gap
  have indexLe : k≤width-1 := Int.ofNat_le.mp castLe
  have rightEnd : width-1<width := by omega
  have index : k<width := indexLe.trans_lt rightEnd
  refine ⟨k,index,?_⟩
  change pos=base+Int.ofNat k
  rw [exactCast]
  omega

/-- Exact literal raw AB/BA doubling-bank law. Each supplied source
chart and each source/destination/scratch lease is used by the checked
measured six-state sweep, and entries use no external count oracle. -/
theorem texConsumedPackedRawLocalBankLaw {a b : Nat} (ha : 0<a) (hb : 0<b)
    (token first last : Fin b → Bool) :
    unaryCountLocalBankLaw (texConsumedPackedOuterRulerView ha hb token first last)
      (rulerDoubleTable (consumedPackedAB a b ha hb))
      (rulerSwapTable (rulerDoubleTable (consumedPackedBA a b ha hb))) := by
  intro onA h c positive entry chart ownsA ownsB scratchA scratchB grantA grantB write
  cases onA with
  | true =>
    let D := consumedPackedAB a b ha hb
    have src : rulerSourceCertified D h c :=
      ⟨fun i hi => (chart i hi).1,fun i hi => (chart i hi).2⟩
    have ownA (i : Nat) (hi : i<h) : ownsA (c.headA+Int.ofNat i) := grantA i hi
    have ownB (i : Nat) (hi : i<2*h) : ownsB (c.headB+Int.ofNat i) := grantB i hi
    have writeB (i : Nat) (hi : i<2*h) : scratchB (c.headB+Int.ofNat i) := write i hi
    obtain ⟨frames,past,hit,atA,atB,_,lastChart⟩ :=
      actualRulerDouble D h c positive entry src ownsA ownsB scratchB ownA ownB writeB
    refine ⟨past,?_,hit,atA,atB,lastChart⟩
    intro t ht
    obtain ⟨loA,hiA,loB,hiB,_,_,keepA,keepB,changes⟩ := frames t ht
    have bFacts (z : Int) := consumedPackedABFactors ha hb _ _ (keepB z)
    refine ⟨texLeaseIndexOfPhysicalBounds _ _ h positive loA hiA,
      texLeaseIndexOfPhysicalBounds _ _ (2*h) (by omega) loB hiB,?_,?_,?_,?_,?_⟩
    · intro z
      exact congrArg (fun tape : Int → Fin (ConsumedPackedA a) =>
        (packedUnaryCount a b ha hb token first last).keepA (tape z)) keepA
    · intro z; exact (bFacts z).1
    · intro z; exact (bFacts z).2
    · intro z changed; exact False.elim (changed (congrFun keepA z))
    · intro z changed; exact ⟨rfl,changes z changed⟩
  | false =>
    let D := consumedPackedBA a b ha hb
    let seed := rulerSwapCfg c
    let raw := rulerDoubleTable D
    let B := run raw seed
    let R := run (rulerSwapTable raw) c
    have swap (t : Nat) : R t=rulerSwapCfg (B t) := by
      have step := rulerSwapRun raw seed t
      have original : rulerSwapCfg seed=c := by cases c; rfl
      rw [original] at step
      exact step
    have src : rulerSourceCertified D h seed :=
      ⟨fun i hi => (chart i hi).1,fun i hi => (chart i hi).2⟩
    have ownSource (i : Nat) (hi : i<h) : ownsB (seed.headA+Int.ofNat i) := grantB i hi
    have ownDest (i : Nat) (hi : i<2*h) : ownsA (seed.headB+Int.ofNat i) := grantA i hi
    have writeDest (i : Nat) (hi : i<2*h) : scratchA (seed.headB+Int.ofNat i) := write i hi
    obtain ⟨frames,past,hit,atSource,atDest,_,lastChart⟩ :=
      actualRulerDouble D h seed positive entry src ownsB ownsA scratchA ownSource ownDest writeDest
    let n := unaryCountDoubleTicks h
    have early (t : Nat) (ht : t<n) : (R t).state≠5 := by rw [swap]; exact past t ht
    have done : (R n).state=5 := by rw [swap]; exact hit
    have headA : (R n).headA=c.headA := by rw [swap]; exact atDest
    have headB : (R n).headB=c.headB := by rw [swap]; exact atSource
    refine ⟨early,?_,done,headA,headB,?_⟩
    · intro t ht
      have off : (false : Bool)≠true := by decide
      simp only [ite_eq_right off]
      have reflected : run (rulerSwapTable (rulerDoubleTable (consumedPackedBA a b ha hb))) c t=
          rulerSwapCfg (B t) := swap t
      rw [reflected]
      obtain ⟨loSource,hiSource,loDest,hiDest,_,_,keepSource,keepDest,changes⟩ := frames t ht
      refine ⟨texLeaseIndexOfPhysicalBounds _ _ (2*h) (by omega) loDest hiDest,
        texLeaseIndexOfPhysicalBounds _ _ h positive loSource hiSource,?_,?_,?_,?_,?_⟩
      · intro z; exact keepDest z
      · intro z
        change consumedPackedKeepB hb ((B t).tapeA z)=consumedPackedKeepB hb (c.tapeB z)
        rw [keepSource]
        rfl
      · intro z
        change consumedPackedCount hb ((B t).tapeA z)=consumedPackedCount hb (c.tapeB z)
        rw [keepSource]
        rfl
      · intro z changed; exact ⟨rfl,changes z changed⟩
      · intro z changed; exact False.elim (changed (congrFun keepSource z))
    · intro i hi
      change rulerLowBit (unitRulerBits ((R n).tapeA (c.headA+Int.ofNat i)))=decide (i=0) ∧
        rulerHighBit (unitRulerBits ((R n).tapeA (c.headA+Int.ofNat i)))=decide (i+1=2*h)
      rw [swap]
      exact lastChart i hi

end TwoTapes.Physical.Preparation

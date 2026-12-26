module
public import WindowTexActualSelectedBroadcastPaintMaterial
public import WindowTexActualBroadcastCohortOrdinaryReplayMaterial
public import WindowTexActualBroadcastAfterPaintTailBackMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original actual safe selected six-mode broadcast loop,
independent of the number of ordinary slots. The current
selected outer sentinel is physically read at mode0. -/
def texActualSelectedBroadcastCohortTableMaterial {a p k g b : Nat}
    (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (prefB highB lowB : Fin b→Bool) :
    Table 6 (TexActualSuccessShiftA p a) b :=
  let paint:=texActualSelectedBroadcastPaintTableMaterial hw ha hA hp E lane prefB highB lowB
  let slotHigh:=fun w=>rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp w))
  let tail:=signedRulerDriveTable (b:=b) slotHigh .right .stay false
  let back:=rulerSwapTable (signedRulerDriveTable (b:=TexActualSuccessShiftA p a) highB .right .stay false)
  texActualBroadcastCohortTableMaterial (fun w=>decide (stationarySlotPayload (by decide : 0<2) w=(1:Fin 2))) paint tail back

/-- One actual ordinary selected slot, true reflected paint
and reached whole-slot tail/B-back then actual final A-right.
Exact width+m+3 paid, true next low and same B high.
Only the first m actual scratch addresses are written; all
actual navigation and older markers and unselected lanes
remain held, and new template/short/ordinary sentinel are
obtained from the actual scanned B chart. -/
theorem texActualSelectedBroadcastCohortOneSlotMaterial {a p k g b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (prefB highB lowB : Fin b→Bool)
    (c : Configuration 6 (TexActualSuccessShiftA p a) b)
    (m used width : Nat) (mp : 0<m) (room : m≤width) (entry : c.state=0)
    (ordinary : stationarySlotPayload (by decide : 0<2) (c.tapeA c.headA)≠1)
    (mirror : ∀ i<m,let w:=c.tapeB (signedRulerAddress c.headB .left i)
      prefB w=decide (i<used) ∧ highB w=decide (i=0) ∧ lowB w=decide (i+1=m))
    (whole : ∀ i<width,rulerHighBit (unitRulerBits (texActualMovingStageNavReadMaterial hN hw ha hA hp
      (c.tapeA (c.headA+Int.ofNat i))))=decide (i+1=width))
    (ownsA ownsB writesA : Int→Prop)
    (leaseA : ∀ i≤width,ownsA (c.headA+Int.ofNat i))
    (scratch : ∀ i<m,writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i<m,ownsB (signedRulerAddress c.headB .left i)) :
    let T:=texActualSelectedBroadcastCohortTableMaterial hN hw ha hA hp E lane prefB highB lowB
    let paid:=width+m+3
    let y:=run T c paid
    let datum:=texEpochIncomingSlotDatum (h:=TexActualDetectorDeepRawA a) hp E
    let nav:=texActualMovingStageNavReadMaterial hN hw ha hA hp
    (∀ t<paid,(run T c t).state≠5) ∧ y.state=0 ∧
    y.headA=c.headA+Int.ofNat width ∧ y.headB=c.headB ∧ y.tapeB=c.tapeB ∧
    (∀ t≤paid,ownsA (run T c t).headA ∧ ownsB (run T c t).headB) ∧
    (∀ i<m,let w:=y.tapeA (c.headA+Int.ofNat i)
      datum w lane=((datum (c.tapeA (c.headA+Int.ofNat i)) lane).1,decide (i<used)) ∧
      texActualDetectorFixedShortRead hp ha hA w=rulerTwoBits (decide (i=0)) (decide (i+1=m)) ∧
      stationarySlotPayload (by decide : 0<2) w=0) ∧
    (∀ z,nav (y.tapeA z)=nav (c.tapeA z) ∧
      texActualSelectedBroadcastOlderBitsMaterial (y.tapeA z)=texActualSelectedBroadcastOlderBitsMaterial (c.tapeA z)) ∧
    (∀ j≠lane,∀ z,datum (y.tapeA z) j=datum (c.tapeA z) j) ∧
    (∀ z,(∀ i<m,z≠c.headA+Int.ofNat i)→y.tapeA z=c.tapeA z) := by
  intro T paid y datum nav
  let sentinel:=fun w : Fin (TexActualSuccessShiftA p a)=>decide (stationarySlotPayload (by decide : 0<2) w=(1:Fin 2))
  let paint:=texActualSelectedBroadcastPaintTableMaterial hw ha hA hp E lane prefB highB lowB
  let slotHigh:=fun w=>rulerHighBit (unitRulerBits (nav w))
  let tail:=signedRulerDriveTable (b:=b) slotHigh .right .stay false
  let backRaw:=signedRulerDriveTable (b:=TexActualSuccessShiftA p a) highB .right .stay false
  let back:=rulerSwapTable backRaw
  let front:=phaseSpliceView (0:Fin 2) c
  let mid:=run paint front m
  let tailSeed:=phaseSpliceView (0:Fin 2) mid
  let u:=width-m+1
  let tailOut:=run tail tailSeed u
  let backSeed:=phaseSpliceView (0:Fin 2) tailOut
  let last:=run back backSeed m
  have awake : sentinel (c.tapeA c.headA)=false := decide_eq_false ordinary
  obtain ⟨pEarly,pHit,pA,pB,pTape,pVisits,ink,held,other,outside⟩:=
    texActualSelectedBroadcastPaintMeasuredMaterial h0 hN hw ha hA hp E lane prefB highB lowB front m used mp rfl mirror
      ownsA ownsB writesA (fun i hi=>⟨leaseA i (hi.le.trans room),scratch i hi⟩) leaseB
  have kept (z : Int) : slotHigh (mid.tapeA z)=slotHigh (front.tapeA z) :=
    congrArg (fun w=>rulerHighBit (unitRulerBits w)) (held m le_rfl z).1
  obtain ⟨tailBank,backBank⟩:=texActualBroadcastAfterPaintTailBackMaterial paint slotHigh highB front m width mp room ownsA ownsB
    pA pB pTape kept whole (fun i hi=>(mirror i hi).2.1) leaseA leaseB
  have tailEarly (t : Nat) (ht : t<u) : (run tail tailSeed t).state=0 := by
    have no : (run tail tailSeed t).state≠1 := tailBank.1 t ht
    have cap:=(run tail tailSeed t).state.isLt
    apply Fin.ext
    change (run tail tailSeed t).state.val=0
    by_contra bad
    apply no
    apply Fin.ext
    change (run tail tailSeed t).state.val=1
    omega
  have backEarly (t : Nat) (ht : t<m) : (run back backSeed t).state=0 := by
    have no : (run back backSeed t).state≠1 := backBank.1 t ht
    have cap:=(run back backSeed t).state.isLt
    apply Fin.ext
    change (run back backSeed t).state.val=0
    by_contra bad
    apply no
    apply Fin.ext
    change (run back backSeed t).state.val=1
    omega
  have tHit : tailOut.state=1 := congrArg Configuration.state tailBank.2.1
  have bHit : last.state=1 := congrArg Configuration.state backBank.2.1
  obtain ⟨firstPhase,secondPhase,thirdPhase,atFinish⟩:=
    texActualBroadcastCohortOrdinaryReplayMaterial sentinel paint tail back c entry awake m u m pEarly pHit tailEarly tHit backEarly bHit
  have firstActual (t : Nat) (ht : t≤m) : run T c (1+t)=texActualBroadcastCohortEmbedMaterial (run paint front t) 1 2 := firstPhase t ht
  have secondActual (t : Nat) (ht : t≤u) : run T c (1+m+t)=texActualBroadcastCohortEmbedMaterial (run tail tailSeed t) 2 3 := secondPhase t ht
  have thirdActual (t : Nat) (ht : t≤m) : run T c (1+m+u+t)=texActualBroadcastCohortEmbedMaterial (run back backSeed t) 3 4 := thirdPhase t ht
  have actualFinish : run T c (1+m+u+m+1)=⟨0,last.tapeA,last.tapeB,last.headA+1,last.headB⟩ := atFinish
  have bill : paid=1+m+u+m+1 := by change width+m+3=1+m+(width-m+1)+m+1; omega
  have final : y=⟨0,mid.tapeA,c.tapeB,c.headA+Int.ofNat width,c.headB⟩ := by
    change run T c paid=_
    rw [bill,actualFinish]
    have poseBack : last=⟨1,backSeed.tapeA,backSeed.tapeB,c.headA+Int.ofNat (width-1),c.headB⟩ := backBank.2.1
    have poseTail : tailOut=⟨1,mid.tapeA,mid.tapeB,c.headA+Int.ofNat (width-1),signedRulerAddress c.headB .left (m-1)⟩ := tailBank.2.1
    rw [poseBack]
    change (⟨0,tailOut.tapeA,tailOut.tapeB,c.headA+Int.ofNat (width-1)+1,c.headB⟩ : Configuration 6 _ _)=_
    rw [poseTail]
    have tape : mid.tapeB=c.tapeB := pTape
    rw [tape]
    have nEq : c.headA+Int.ofNat (width-1)+1=c.headA+Int.ofNat width := by
      simp only [Int.ofNat_eq_natCast,Int.natCast_sub (by omega : 1≤width)]
      omega
    rw [nEq]
  refine ⟨?_,congrArg Configuration.state final,congrArg Configuration.headA final,(by rw [final]),
    (by rw [final]),?_,?_,?_,?_,?_⟩
  · intro t ht bad
    by_cases zero : t=0
    · subst t
      exact (by decide : (0:Fin 6)≠5) (entry.symm.trans bad)
    · by_cases first : t≤1+m
      · have clock : 1+(t-1)=t := by omega
        rw [←clock,firstActual _ (by omega)] at bad
        unfold texActualBroadcastCohortEmbedMaterial at bad
        split at bad
        · exact (by decide : (1:Fin 6)≠5) bad
        · exact (by decide : (2:Fin 6)≠5) bad
      · by_cases second : t≤1+m+u
        · have clock : 1+m+(t-(1+m))=t := by omega
          rw [←clock,secondActual _ (by omega)] at bad
          unfold texActualBroadcastCohortEmbedMaterial at bad
          split at bad
          · exact (by decide : (2:Fin 6)≠5) bad
          · exact (by decide : (3:Fin 6)≠5) bad
        · have clock : 1+m+u+(t-(1+m+u))=t := by omega
          rw [←clock,thirdActual _ (by omega)] at bad
          unfold texActualBroadcastCohortEmbedMaterial at bad
          split at bad
          · exact (by decide : (3:Fin 6)≠5) bad
          · exact (by decide : (4:Fin 6)≠5) bad
  · intro t ht
    by_cases zero : t=0
    · subst t
      change ownsA c.headA ∧ ownsB c.headB
      exact ⟨by simpa only [Int.ofNat_eq_natCast,Int.natCast_zero,Int.add_zero] using leaseA 0 (Nat.zero_le _),
        by simpa only [signedRulerAddress,Int.ofNat_eq_natCast,Int.natCast_zero,Int.mul_zero,Int.add_zero] using leaseB 0 mp⟩
    · by_cases first : t≤1+m
      · have clock : 1+(t-1)=t := by omega
        rw [←clock,firstActual _ (by omega)]
        exact pVisits _ (by omega)
      · by_cases second : t≤1+m+u
        · have clock : 1+m+(t-(1+m))=t := by omega
          rw [←clock,secondActual _ (by omega)]
          exact tailBank.2.2 _ (by omega)
        · by_cases third : t≤1+m+u+m
          · have clock : 1+m+u+(t-(1+m+u))=t := by omega
            rw [←clock,thirdActual _ (by omega)]
            exact backBank.2.2 _ (by omega)
          · have eq : t=paid := by omega
            rw [eq]
            change ownsA y.headA ∧ ownsB y.headB
            rw [final]
            exact ⟨leaseA width le_rfl,by simpa only [signedRulerAddress,Int.ofNat_eq_natCast,Int.natCast_zero,Int.mul_zero,Int.add_zero] using leaseB 0 mp⟩
  · intro i hi
    rw [final]
    exact ink i hi
  · intro z
    rw [final]
    exact held m le_rfl z
  · intro j ne z
    rw [final]
    exact other m le_rfl j ne z
  · intro z away
    rw [final]
    exact outside m le_rfl z away

end TwoTapes.Physical.Preparation

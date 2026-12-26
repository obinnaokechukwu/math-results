module
public import WindowTexActualSelectedFullStartupOuterHomeReadyWithVisitsAndNavTiles
public import WindowTexActualSelectedStampedStartupArithmeticHighAlignmentMaterial
public import WindowTexActualSelectedFullStartupOuterTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact native allocator Nav-low paint at the very same first stop
of the old physical startup. The actual HomeReady measured clock
is matched to the given observed first-stop clock, not a new
independent future tape. -/
theorem texActualSelectedFullStartupNavLowAtKnownStopMaterial {q a b r p g : Nat} (hg : 0<g)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (entry : Configuration q (2*TexSelectedAllocatorFullA r a) (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (k K s : Nat) (positive : 0<s) (kPos : 0<K) (actualTime : Nat)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA : Int→Prop) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let localSeed:=phaseSpliceView (0:Fin 116) entry
    let c:=texActualSelectedOuterStartupProject hg localSeed
    let raw:=packedUnaryCount (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
      (UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))) ha hinner
      (fun _=>false) (fun _=>false) (fun _=>false)
    let U:=texPreparedBankCountCodec hA hr hB hp hbody hret raw
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    let Bp:=c.headB+Int.ofNat s
    let B0:=Bp+Int.ofNat (4*L+1+((k+1)*m-1))
    let Bc:=Bp+Int.ofNat (4*L+1+(k+2)*m)
    let _q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
    unaryCountHeader U c.tapeB c.headB s →
    (∀ i<L,ownsA (unaryCountAddress c.headA i) ∧ scratchA (unaryCountAddress c.headA i)) →
    (∀ i<L,ownsB (unaryCountAddress c.headB i) ∧ scratchB (unaryCountAddress c.headB i)) →
    (∀ i<s,countLease (unaryCountAddress c.headB i)) →
    (∀ i<L,stripeLease (unaryCountAddress c.headB i)) →
    (∀ i<s,shelfLease (unaryCountAddress c.headB i)) →
    (∀ i<s,scratchB (unaryCountAddress c.headB i)) →
    (∀ i≤4*L+1+((k+1)*m-1),ownsB (Bp+Int.ofNat i)) →
    (∀ i<m,ownsB (B0+Int.ofNat i) ∧ scratchB (B0+Int.ofNat i)) →
    (∀ i<u,arithB (texSelectedArithReverseAddress (Bc-2) i)) →
    (∀ i<K*L, ownsA (c.headA+Int.ofNat i) ∧ navA (c.headA+Int.ofNat i)) →
    let rawFull:=texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
    let oldFull:=texActualSelectedOuterStartupTable hg rawFull
    let seed:=texActualSelectedFullStartupOuterSeed k K localSeed
    let R:=run oldFull seed
    let stop:=texActualSelectedFullStartupRawStop k K
    (∀ t<actualTime,(R t).state≠stop) → (R actualTime).state=stop →
    ∀ j<2^u,∀ t<K*m,
      rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hr
        (stationarySlotOld (by decide : 0<2) ((R actualTime).tapeA (entry.headA+Int.ofNat (j*(K*m)+t))))))=decide (t=0) :=by
  intro base localSeed c raw U L e u m Bp B0 Bc q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
    rawFull oldFull seed R stop earlier hit
  let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
  let paid:=if e=0 then 2+s else u+u
  let endClock:=fun (first alloc : Nat)=>first+localPaid+(4*(L+L)+1+(k+1)*(m+m)+m+m)+paid+alloc
  obtain ⟨firstH,_,_,restH⟩:=texActualSelectedFullStartupOuterHomeReadyWithVisitsAndNavTiles hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
    entry k K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
    header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  obtain ⟨allocH,_,_,fieldsH⟩:=restH
  obtain ⟨firstH0,hitH0,_,_,_,_,_,_,_,_,_,_,tiles⟩:=fieldsH
  have firstH1 : ∀ t<endClock firstH allocH,(R t).state≠stop := firstH0
  have hitH1 : (R (endClock firstH allocH)).state=stop := hitH0
  have timeH:=texActualSelectedSameFirstStopClockMaterial (fun t=>(R t).state) stop
    (endClock firstH allocH) actualTime firstH1 hitH1 earlier hit
  intro j hj t ht
  have low : rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hr
        (stationarySlotOld (by decide : 0<2) ((R (endClock firstH allocH)).tapeA (entry.headA+Int.ofNat (j*(K*m)+t))))))=decide (t=0) :=(tiles j hj t ht).1
  rw [timeH] at low
  exact low

end TwoTapes.Physical.Preparation

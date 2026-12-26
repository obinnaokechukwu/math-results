module
public import WindowTexActualSelectedFullStartupOuterHomeReady
public import WindowTexActualSelectedOriginalQ0ThroughAllocatorArithmeticHighMaterial
public import WindowTexActualSelectedFullStartupOuterTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual entered outer physical configuration, interpreted in the
selected fixed startup bank's q0 mode. The zero-time local interface
below performs no synthetic parent step: the raw current tape is just
the exact projection of these same physical words. The measured
positive startup reaches its true allocator halt on one fixed outer
table and supplies the actual home-ready ruler and header charts. -/
theorem texActualSelectedFullStartupOuterArithmeticHighMaterial {q a b r p g : Nat} (hg : 0<g)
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
    (k K s : Nat) (positive : 0<s) (kPos : 0<K)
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
    let q50:=unaryCountCompleteAt s+L+L+L+L+1+2*s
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
    ∃ first,q50<first ∧ first≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
      extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
    let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let cut:=first+localPaid+(4*(L+L)+1+(k+1)*(m+m)+m+m)
    let paid:=if e=0 then 2+s else u+u
    let T:=texActualSelectedFullStartupOuterTable hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
    let R:=run T (texActualSelectedFullStartupOuterSeed k K localSeed)
    ∃ allocPaid,0<allocPaid ∧ allocPaid≤(K+11)*L ∧
    let endTime:=cut+paid+allocPaid
    let out:=R endTime
    (∀ t<endTime,(R t).state≠texActualSelectedFullStartupRawStop k K) ∧
    out.state=texActualSelectedFullStartupRawStop k K ∧
    rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hbody hret
      (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (Bc-2)))))=true := by
  intro base localSeed c raw U L e u m Bp B0 Bc q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  let zeroParent : Table 1 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
    fun q x y=>⟨q,x,y,.stay,.stay⟩
  let zeroStart : Configuration (1+116) (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
    ⟨phaseSpliceOldMode 116 (0:Fin 1),c.tapeA,c.tapeB,c.headA,c.headB⟩
  obtain ⟨first,late,clock,rest⟩ := texActualSelectedOriginalQ0ThroughAllocatorArithmeticHighMaterial ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
    zeroParent (0:Fin 1) zeroStart 0 k K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
    rfl header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  refine ⟨first,late,clock,?_⟩
  intro localPaid cut paid T R
  obtain ⟨allocPaid,pos,le,bound,earlier,mode,rawHigh⟩ := rest
  let Q:=run (texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K)
    (texActualSelectedFullStartupRawSeed k K c)
  have transport (t : Nat) : texActualSelectedOuterStartupProject hg (R t)=Q t :=
    (texActualSelectedFullStartupOuterRun hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K localSeed t).1
  have rawEarlier : ∀ t<cut+paid+allocPaid,(Q t).state≠texActualSelectedFullStartupRawStop k K := earlier
  have rawMode : (Q (cut+paid+allocPaid)).state=texActualSelectedFullStartupRawStop k K := mode
  have rawBit : rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hbody hret
    ((Q (cut+paid+allocPaid)).tapeB (Bc-2))))=true := rawHigh
  refine ⟨allocPaid,pos,le.trans bound,?_⟩
  intro endTime out
  refine ⟨?_,?_,?_⟩
  · intro t ht bad
    have eq:=congrArg Configuration.state (transport t)
    exact rawEarlier t ht (eq.symm.trans bad)
  · exact (congrArg Configuration.state (transport endTime)).trans rawMode
  · have eq:=congrArg (fun x=>x.tapeB (Bc-2)) (transport endTime)
    change stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (Bc-2))=
      (Q endTime).tapeB (Bc-2) at eq
    rw [eq]
    exact rawBit

end TwoTapes.Physical.Preparation

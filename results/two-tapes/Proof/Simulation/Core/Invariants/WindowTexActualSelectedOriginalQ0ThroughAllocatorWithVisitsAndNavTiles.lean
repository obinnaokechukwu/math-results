module
public import WindowTexActualSelectedOriginalQ0ThroughAllocatorWithHomeReadyChartsMaterial
public import WindowTexActualSelectedOriginalQ0ThroughArithmeticWithVisits
public import WindowTexActualSelectedAllocatorHomeCharts
public import WindowTexActualSelectedAllocatorMountedAtArithmeticFirstStop
public import WindowTexActualSelectedAllocatorAllPaidPrefixes
public import WindowTexActualSelectedAllocatorPaintedReadback
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual original q0 entry through the retained measured arithmetic
cut and selected cyclic allocator. The expanded fixed machine uses
the very same entered local seed; the allocator's lease is the full
physical frame, not the earlier length L scratch grant. -/
theorem texActualSelectedOriginalQ0ThroughAllocatorWithVisitsAndNavTiles {n a b r p : Nat}
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a)
    (hw : 0<UnitRulerB (ConsumedPackedB a)) (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (parent : Table n (TexFixedSecondFullA r (UnitRulerB (ConsumedPackedB a))) (TexFixedArithFullB p b))
    (gate : Fin n)
    (seed : Configuration (n+116) (TexFixedSecondFullA r (UnitRulerB (ConsumedPackedB a))) (TexFixedArithFullB p b))
    (start k K s : Nat) (positive : 0<s) (kPos : 0<K)
    (ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA : Int→Prop) :
    let base:=texFixedActualOriginalPrepared116Material ha hA hr hb hp hB hbody hret hs hinner
    let c:=run (phaseSpliceTable parent base gate (0:Fin 116)) seed start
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
    c.state=phaseSpliceOldMode 116 gate →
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
    let localSeed:=phaseSpliceView (0:Fin 116) c
    ∃ first,q50<first ∧ first≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
      extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
    let N:=146+(18+4*(k+1))+2+2+1+8
    let initial:=texWidthRepeatableOldView (p:=8)
      (texFixedActualOriginalExpandedSeedMaterial k (texFixedActualOriginalRefinedFin146Seed localSeed))
    let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let headerCut:=first+localPaid
    let placement:=4*(L+L)+1+(k+1)*(m+m)
    let cut:=headerCut+(placement+m+m)
    let T:=texActualSelectedExpandedArithmeticTable hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k
    let Q:=run T (phaseSpliceOldCfg 8 initial)
    let paid:=if e=0 then 2+s else u+u
    let final:=Q (cut+paid)
    let allocSeed:=phaseSpliceView (0:Fin 6) final
    let F := texFixedAllocatorLensWithAncestors h0 hc hb hp hB hbody hret
    let putFirst := texSelectedAllocatorNavPut ha0 hN hw ha hA hr true
    let putLater := texSelectedAllocatorNavPut ha0 hN hw ha hA hr false
    let oldA := texSelectedAllocatorProtectedA ha0 hN hw ha hA hr
    let lo := fun (w : Fin (8*(2*(p*(4*(4*(4*(4*(2*b))))))))) => rulerLowBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) w))
    let hi := fun (w : Fin (8*(2*(p*(4*(4*(4*(4*(2*b))))))))) => rulerHighBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) w))
    let ATable := texFrameSlotsCyclicTable K F putFirst putLater
      (fun w => lo (F.oldWord w)) (fun w => hi (F.oldWord w))
    let nominal := (2^u-1)*texFrameSlotsRuntimeMoreTicks K u m+texFrameSlotsRuntimeLastTicks K u m
    let endFrame := run ATable (texFrameSlotsCounterCfg K 0 allocSeed) nominal
    let entry:=texFrameSlotsCounterMode K (0:Fin 2) (0:Fin 6)
    let P:=phaseSpliceTable T ATable (phaseSpliceNewMode N (7:Fin 8)) entry
    let Full:=run P (phaseSpliceOldCfg (texFrameSlotsModeCount K) (phaseSpliceOldCfg 8 initial))
    ∃ allocPaid, 0<allocPaid ∧ allocPaid≤nominal ∧ nominal≤(K+11)*L ∧
    (∀ t≤cut+paid,Full t=phaseSpliceOldCfg (texFrameSlotsModeCount K) (Q t)) ∧
    (∀ t,0<t→t≤allocPaid→Full (cut+paid+t)=phaseSpliceNewCfg (N+8) (run ATable (texFrameSlotsCounterCfg K 0 allocSeed) t)) ∧
    (∀ t<cut+paid+allocPaid,(Full t).state≠phaseSpliceNewMode (N+8) (texFrameSlotsPaidStop K)) ∧
    Full (cut+paid+allocPaid)=phaseSpliceNewCfg (N+8) endFrame ∧
    endFrame.state=texFrameSlotsPaidStop K ∧
    endFrame.headA=c.headA+Int.ofNat (K*L-1) ∧
    endFrame.headB=texSlotKNavAnchor B0 m K ∧
    (∀ z,oldA (endFrame.tapeA z)=oldA (final.tapeA z)) ∧
    (∀ z,z<c.headA ∨ c.headA+Int.ofNat (K*L)≤z → endFrame.tapeA z=final.tapeA z) ∧
    (∀ z,F.oldWord (endFrame.tapeB z)=F.oldWord (final.tapeB z)) ∧
    (∀ z,(∀ i<u,z≠final.headB+Int.ofNat i) → endFrame.tapeB z=final.tapeB z) ∧
    TexFrameSlotsActualPaintedGuides K m putFirst putLater allocSeed (2^u) endFrame ∧
    (∀ t≤allocPaid,let x:=Full (cut+paid+t)
      ownsA x.headA ∧ ownsB x.headB ∧
      ∀ z,oldA (x.tapeA z)=oldA (final.tapeA z) ∧ F.oldWord (x.tapeB z)=F.oldWord (final.tapeB z)) ∧
    (∀ i<L,let w:=endFrame.tapeA (c.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) ∧
    (∀ i<m,let w:=endFrame.tapeA (c.headA+Int.ofNat i)
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hr w))=decide (i+1=m)) ∧
    (∀ i<m,unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (endFrame.tapeB (B0+Int.ofNat i)))=
      rulerTwoBits (decide (i=0)) (decide (i+1=m))) ∧
    (∀ i<s,(texChildHeaderPackedWriter hbody).first (unitRulerOld hret (endFrame.tapeB (c.headB+Int.ofNat i)))=decide (i=0)) ∧
    (∀ z,c.headA≤z → z≤c.headA+Int.ofNat (K*L-1) →
      texSelectedAllocatorRawOrigin ha0 (texSelectedAllocatorNavRead hN hw ha hA hr (endFrame.tapeA z))=decide (z=c.headA)) ∧
    (∀ t≤cut+paid+allocPaid,ownsA (Full t).headA ∧ ownsB (Full t).headB) ∧
    (∀ j<2^u,∀ t<K*m,
      let w:=endFrame.tapeA (c.headA+Int.ofNat (j*(K*m)+t))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hr w
      rulerLowBit (unitRulerBits nav)=decide (t=0) ∧
      rulerHighBit (unitRulerBits nav)=decide (t+1=K*m)) := by
  intro base c raw U L e u m Bp B0 Bc q50 atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant localSeed
  obtain ⟨first,late,clock,rest⟩ :=
    texActualSelectedOriginalQ0ThroughArithmeticWithVisits hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author
  refine ⟨first,late,clock,?_⟩
  intro N initial localPaid headerCut placement cut T Q paid final allocSeed F putFirst putLater oldA lo hi ATable nominal endFrame entry P Full
  obtain ⟨_,_,firstArith,atArith,headA,headB,_,chart,_,_,shortChart,longChart,shortAChart,headerChart,oldVisits⟩ := rest
  have headASeed : allocSeed.headA=c.headA := headA
  have headBSeed : allocSeed.headB=texSelectedArithReverseAddress (Bc-2) (u-1) := headB
  obtain ⟨arithOwn,_,high⟩ := texActualSelectedArithmeticBLeaseFromPlacement s k positive Bp ownsB scratchB arithB
    corridor deposit author
  change Bc-2=B0+Int.ofNat (m-1) at high
  have align : allocSeed.headB+Int.ofNat (u-1)=B0+Int.ofNat (m-1) := by
    rw [headBSeed]
    unfold texSelectedArithReverseAddress
    rw [high]
    omega
  have arithGrant : ∀ i<u,ownsB (allocSeed.headB+Int.ofNat i) ∧ arithB (allocSeed.headB+Int.ofNat i) := by
    intro i hi
    have addr : allocSeed.headB+Int.ofNat i=texSelectedArithReverseAddress (Bc-2) (u-1-i) := by
      rw [headBSeed]
      unfold texSelectedArithReverseAddress
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [addr]
    exact arithOwn (u-1-i) (by omega)
  have aGrant : ∀ i<K*L, ownsA (allocSeed.headA+Int.ofNat i) ∧ navA (allocSeed.headA+Int.ofNat i) := by
    intro i inside
    rw [headASeed]
    exact navGrant i inside
  have digits : ∀ i<u,F.digit (allocSeed.tapeB (allocSeed.headB+Int.ofNat i))=false :=
    fun i inside=>(chart i inside).1
  have marks : ∀ i<u,let w:=allocSeed.tapeB (allocSeed.headB+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u) :=
    fun i inside=>(chart i inside).2
  obtain ⟨allocPaid,pos,allocLe,allocBound,pre,post,firstAlloc,finish,mode,atA,atB,keepA,outA,keepB,outB,paint⟩ :=
    texActualSelectedAllocatorMountedAtArithmeticFirstStop ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret K s positive kPos
      T (phaseSpliceNewMode N (7:Fin 8)) (phaseSpliceOldCfg 8 initial) (cut+paid) B0 ownsA ownsB navA arithB
      atArith firstArith digits marks align aGrant (fun i inside=>(deposit i inside).1) arithGrant shortChart
  obtain ⟨allocVisits,allocFields⟩ := texActualSelectedAllocatorAllPaidPrefixes ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret
    K s positive kPos allocSeed rfl B0 ownsA ownsB navA arithB
    digits marks align aGrant (fun i inside=>(deposit i inside).1) arithGrant shortChart
  refine ⟨allocPaid,pos,allocLe,allocBound,pre,post,firstAlloc,finish,mode,?_,atB,keepA,?_,keepB,outB,paint,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact atA.trans (congrArg (fun z : Int=>z+Int.ofNat (K*L-1)) headASeed)
  · intro z outside
    apply outA
    rwa [headASeed]
  · intro t ht
    have within : t≤nominal := ht.trans allocLe
    have localVisit := allocVisits t within
    have localFields := allocFields t
    by_cases zero : t=0
    · subst t
      have oldEq : Full (cut+paid)=phaseSpliceOldCfg (texFrameSlotsModeCount K) final :=
        pre (cut+paid) (Nat.le_refl _)
      change ownsA (Full (cut+paid)).headA ∧ ownsB (Full (cut+paid)).headB ∧
        ∀ z,oldA ((Full (cut+paid)).tapeA z)=oldA (final.tapeA z) ∧
          F.oldWord ((Full (cut+paid)).tapeB z)=F.oldWord (final.tapeB z)
      rw [oldEq]
      exact ⟨localVisit.1,localVisit.2,localFields⟩
    · have eq : Full (cut+paid+t)=phaseSpliceNewCfg (N+8) (run ATable (texFrameSlotsCounterCfg K 0 allocSeed) t) :=
        post t (Nat.pos_of_ne_zero zero) ht
      change ownsA (Full (cut+paid+t)).headA ∧ ownsB (Full (cut+paid+t)).headB ∧ _
      rw [eq]
      exact ⟨localVisit.1,localVisit.2,localFields⟩

  · intro i hi
    let z:=c.headA+Int.ofNat i
    have equal : unitRulerBits (texPreparedChildRawA hA hr (endFrame.tapeA z))=
        unitRulerBits (texPreparedChildRawA hA hr (final.tapeA z)) :=
      (texActualSelectedAllocatorProtectedAFields ha0 hN hw ha hA hr _ _ (keepA z)).2.1
    change rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr (endFrame.tapeA z)))=_ ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr (endFrame.tapeA z)))=_
    rw [equal]
    have before := longChart i hi
    change rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr (final.tapeA (final.headA+Int.ofNat i))))=_ ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr (final.tapeA (final.headA+Int.ofNat i))))=_ at before
    rw [headA] at before
    exact before
  · intro i hi
    let z:=c.headA+Int.ofNat i
    have equal : unitRulerBits (texFixedSecondARead ha hA hr (endFrame.tapeA z))=
        unitRulerBits (texFixedSecondARead ha hA hr (final.tapeA z)) :=
      (texActualSelectedAllocatorProtectedAFields ha0 hN hw ha hA hr _ _ (keepA z)).2.2.1
    change rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr (endFrame.tapeA z)))=_ ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hr (endFrame.tapeA z)))=_
    rw [equal]
    have before := shortAChart i hi
    change rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr (final.tapeA (final.headA+Int.ofNat i))))=_ ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hr (final.tapeA (final.headA+Int.ofNat i))))=_ at before
    rw [headA] at before
    exact before
  · intro i hi
    let z:=B0+Int.ofNat i
    obtain ⟨_,_,_,_,_,_,_,ruler⟩ := texActualSelectedAllocatorProtectedBFields h0 hc hb hp hB hbody hret _ _ (keepB z)
    change unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (endFrame.tapeB z))=
      unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (final.tapeB z)) at ruler
    exact ruler.trans (shortChart i hi)
  · intro i hi
    let z:=c.headB+Int.ofNat i
    obtain ⟨_,_,_,flags,_,_,_,_⟩ := texActualSelectedAllocatorProtectedBFields h0 hc hb hp hB hbody hret _ _ (keepB z)
    exact (congrArg rulerLowBit flags).trans (headerChart i hi)
  · intro z low high
    have mp : 0<m := Nat.two_pow_pos _
    have lp : 0<L := Nat.two_pow_pos _
    obtain ⟨scale,_⟩ := texLiteralAllocatorWidthTimesSlots s
    have width : (2^u)*(K*m)=K*L := by
      calc
        (2^u)*(K*m)=K*((2^u)*m) := by ac_rfl
        _=K*L := congrArg (fun w : Nat=>K*w) scale
    have h := texActualSelectedAllocatorAHomeChart ha0 hN hw ha hA hr K m (2^u) L kPos mp lp width allocSeed endFrame paint
    rw [headASeed] at h
    exact h z low high
  · intro t ht
    by_cases early : t≤cut+paid
    · have eq : Full t=phaseSpliceOldCfg (texFrameSlotsModeCount K) (Q t) := pre t early
      rw [eq]
      exact oldVisits t early
    · have date : cut+paid+(t-(cut+paid))=t := by omega
      have remBound : t-(cut+paid)≤allocPaid := by omega
      have eq : Full (cut+paid+(t-(cut+paid)))=
          phaseSpliceNewCfg (N+8) (run ATable (texFrameSlotsCounterCfg K 0 allocSeed) (t-(cut+paid))) :=
        post (t-(cut+paid)) (by omega) remBound
      rw [date] at eq
      rw [eq]
      exact allocVisits (t-(cut+paid)) (remBound.trans allocLe)

  · intro j hj t ht
    have h:=texActualSelectedAllocatorPaintedReadback ha0 hN hw ha hA hr K m (2^u)
      allocSeed endFrame paint j hj t ht
    have low : rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hr
        (endFrame.tapeA (allocSeed.headA+Int.ofNat (j*(K*m)+t)))))=decide (t=0) := h.1
    have high : rulerHighBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hr
        (endFrame.tapeA (allocSeed.headA+Int.ofNat (j*(K*m)+t)))))=decide (t+1=K*m) := h.2.1
    rw [headASeed] at low high
    exact ⟨low,high⟩


end TwoTapes.Physical.Preparation

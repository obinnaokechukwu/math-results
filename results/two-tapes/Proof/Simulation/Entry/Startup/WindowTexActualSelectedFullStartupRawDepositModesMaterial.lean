module
public import WindowTexActualSelectedOriginalQ0ThroughArithmeticWithVisits
public import WindowTexActualSelectedOriginalQ0ThroughAllocatorWithVisitsAndNavTiles
public import WindowTexActualSelectedFullStartupRawTable
public import WindowTexActualSelectedOriginalQ0DepositProducingModesMaterial
public import WindowTexActualSplicePrefixRecoversFirstGateMaterial
public import WindowTexActualDepositModesThroughTwoReachedSplicesMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

private theorem texActualFirstClockUniqueMaterial {n a b : Nat}
    (R : Nat→Configuration n a b) (gate : Fin n) (x y : Nat)
    (ex : ∀ t<x,(R t).state≠gate) (hx : (R x).state=gate)
    (ey : ∀ t<y,(R t).state≠gate) (hy : (R y).state=gate) : x=y := by
  apply Nat.le_antisymm
  · by_contra h
    exact ex y (by omega) hy
  · by_contra h
    exact ey x (by omega) hx

theorem texActualSelectedFullStartupRawDepositModesMaterial {n a b r p : Nat}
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
    let lo := fun (w : Fin (8*(2*(p*(4*(4*(4*(4*(2*b))))))))) => rulerLowBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) w))
    let hi := fun (w : Fin (8*(2*(p*(4*(4*(4*(4*(2*b))))))))) => rulerHighBit (stationarySlotOld (by decide : 0<2) (stationarySlotPayload (by decide : 0<8) w))
    let ATable := texFrameSlotsCyclicTable K F putFirst putLater
      (fun w => lo (F.oldWord w)) (fun w => hi (F.oldWord w))
    let nominal := (2^u-1)*texFrameSlotsRuntimeMoreTicks K u m+texFrameSlotsRuntimeLastTicks K u m
    let endFrame := run ATable (texFrameSlotsCounterCfg K 0 allocSeed) nominal
    let entry:=texFrameSlotsCounterMode K (0:Fin 2) (0:Fin 6)
    let P:=phaseSpliceTable T ATable (phaseSpliceNewMode N (7:Fin 8)) entry
    let Full:=run P (phaseSpliceOldCfg (texFrameSlotsModeCount K) (phaseSpliceOldCfg 8 initial))
    let q:=146+(18+4*(k+1))
    let depositAt:=headerCut+placement
    ∃ allocPaid, 0<allocPaid ∧ allocPaid≤nominal ∧ nominal≤(K+11)*L ∧
    (∀ t<cut+paid+allocPaid,(Full t).state≠phaseSpliceNewMode (N+8) (texFrameSlotsPaidStop K)) ∧
    Full (cut+paid+allocPaid)=phaseSpliceNewCfg (N+8) endFrame ∧
    (Full (cut+paid+allocPaid)).state=texActualSelectedFullStartupRawStop k K ∧
    (Full 0).headB≤Bp ∧ (Full depositAt).headB=B0 ∧
    (∀ t≤depositAt,(Full t).state.val<q ∨
      (q+4≤(Full t).state.val ∧ (Full t).state.val<q+13)) ∧
    (∀ i<m,(Full (depositAt+i)).headB=B0+Int.ofNat i ∧
      (Full (depositAt+i+1)).state.val=(if i+1=m then q+1 else q)) ∧
    (∀ t,depositAt+m<t→t≤cut+paid+allocPaid→
      (q+2≤(Full t).state.val ∧ (Full t).state.val<q+4) ∨ q+13≤(Full t).state.val) := by
  intro base c raw U L e u m Bp B0 Bc q50 atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant localSeed
  obtain ⟨first,late,clock,rest⟩ :=
    texActualSelectedOriginalQ0ThroughAllocatorWithVisitsAndNavTiles ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      parent gate seed start k K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  refine ⟨first,late,clock,?_⟩
  intro N initial localPaid headerCut placement cut T Q paid final allocSeed F putFirst putLater lo hi ATable nominal endFrame entry P Full q depositAt
  obtain ⟨allocPaid,allocPos,allocLe,allocBound,preAlloc,postAlloc,firstAlloc,finish,mode,_⟩:=rest
  let W:=texFixedActualOriginalExpandedWidthTableMaterial hN hc hw ha hb hA hr hp hs hinner hB hbody hret base k
  let R:=run W initial
  let A:=texActualSelectedConcreteArithmeticBank hw ha hA hr h0 hc hb hp hB hbody hret
  let stopMode : Fin N:=⟨q+3,by dsimp [q,N]; omega⟩
  have tableEq : T=phaseSpliceTable W A stopMode (0:Fin 8) := rfl
  have allocPost (i : Nat) (pos : 0<i) (within : i≤allocPaid) :
      Full (cut+paid+i)=phaseSpliceNewCfg (N+8) (run ATable (texFrameSlotsCounterCfg K 0 allocSeed) i) :=
    postAlloc i pos within
  have atNew : N+8≤(Full (cut+paid+1)).state.val := by
    rw [allocPost 1 (by decide) (by omega)]
    change N+8≤N+8+_
    exact Nat.le_add_right _ _
  have allocFirst:=texActualSplicePrefixRecoversFirstGateMaterial T ATable
    (phaseSpliceNewMode N (7:Fin 8)) entry (phaseSpliceOldCfg 8 initial) (cut+paid) preAlloc atNew
  obtain ⟨firstA,_,_,arithRest⟩:=
    texActualSelectedOriginalQ0ThroughArithmeticWithVisits hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author
  let cutA:=firstA+localPaid+(placement+m+m)
  obtain ⟨preA,postA,earlyA,hitA,_⟩:=arithRest
  have earlierA : ∀ t<cutA+paid,(Q t).state≠phaseSpliceNewMode N (7:Fin 8) := earlyA
  have reachedA : (Q (cutA+paid)).state=phaseSpliceNewMode N (7:Fin 8) := hitA
  have equalA : cutA+paid=cut+paid := texActualFirstClockUniqueMaterial Q
    (phaseSpliceNewMode N (7:Fin 8)) (cutA+paid) (cut+paid) earlierA reachedA allocFirst.1 allocFirst.2
  have cutEq : cutA=cut := Nat.add_right_cancel equalA
  have preArith : ∀ t≤cut,Q t=phaseSpliceOldCfg 8 (R t) := by
    intro t ht
    have within : t≤cutA := by rw [cutEq]; exact ht
    exact preA t within
  have paidPositive : 0<paid := by
    obtain ⟨uPos,_,_,_,_,_⟩:=texActualSelectedArithmeticScale s positive
    change 0<u at uPos
    dsimp [paid]
    split <;> omega
  have arithHigh : ∀ t,cut<t→t≤cut+paid→N≤(Q t).state.val := by
    intro t low high
    let i:=t-cut
    have date : cut+i=t := by dsimp [i]; omega
    have pos : 0<i := by dsimp [i]; omega
    have within : i≤paid := by dsimp [i]; omega
    have eq:=postA i pos within
    change Q (cutA+i)=phaseSpliceNewCfg N (run A (phaseSpliceView 0 (R cutA)) i) at eq
    rw [cutEq,date] at eq
    rw [eq]
    exact Nat.le_add_right _ _
  have arithFirst := texActualSplicePrefixRecoversFirstGateMaterial W A stopMode (0:Fin 8) initial cut
    (by intro t ht; simpa only [←tableEq] using preArith t ht)
    (by simpa only [←tableEq] using arithHigh (cut+1) (by omega) (by omega))
  obtain ⟨firstW,_,_,rewRest⟩:=
    texFixedActualOriginalQ0ThroughDepositRewindWithVisits hN hc hw ha hb hA hr hp hs hinner hB hbody hret
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit
  let headerW:=firstW+localPaid
  let cutW:=headerW+(placement+m+m)
  obtain ⟨earlyW,hitW,earlyCutW,hitCutW,_⟩:=rewRest
  have firstWidth : ∀ t<cutW,(R t).state≠stopMode := by
    intro t ht bad
    exact earlyCutW t ht (congrArg Fin.val bad)
  have hitWidth : (R cutW).state=stopMode := Fin.ext hitCutW
  have cutWEqual : cutW=cut := texActualFirstClockUniqueMaterial R stopMode cutW cut
    firstWidth hitWidth arithFirst.1 arithFirst.2
  have headerEq : headerW=headerCut := Nat.add_right_cancel cutWEqual
  obtain ⟨firstD,_,_,depRest⟩:=
    texActualSelectedOriginalQ0DepositProducingModesMaterial hN hc hw ha hb hA hr hp hs hinner hB hbody hret
      parent gate seed start k s positive ownsA ownsB scratchA scratchB countLease stripeLease shelfLease
      atGate header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit
  let headerD:=firstD+localPaid
  obtain ⟨earlyD,hitD,_,rowsD,_,_,beforeD,afterD⟩:=depRest
  let headerStop : Fin N:=⟨145,by dsimp [N]; omega⟩
  have aEarly : ∀ t<headerW,(R t).state≠headerStop := by
    intro t ht bad
    exact earlyW t ht (congrArg Fin.val bad)
  have aHit : (R headerW).state=headerStop := Fin.ext hitW
  have dEarly : ∀ t<headerD,(R t).state≠headerStop := by
    intro t ht bad
    exact earlyD t ht (congrArg Fin.val bad)
  have dHit : (R headerD).state=headerStop := Fin.ext hitD
  have hEq : headerD=headerW := texActualFirstClockUniqueMaterial R headerStop headerD headerW
    dEarly dHit aEarly aHit
  have hD : headerD=headerCut := hEq.trans headerEq
  have rawBefore : ∀ t≤depositAt,(R t).state.val<q ∨
      (q+4≤(R t).state.val ∧ (R t).state.val<q+13) := by
    intro t ht
    exact beforeD t (by change t≤headerD+placement; rw [hD]; exact ht)
  have rawRows : ∀ i<m,(R (depositAt+i)).headB=B0+Int.ofNat i ∧
      (R (depositAt+i+1)).state.val=(if i+1=m then q+1 else q) := by
    intro i hi
    have h:=rowsD i hi
    change (R ((headerD+placement)+i)).headB=B0+Int.ofNat i ∧
      (R ((headerD+placement)+i+1)).state.val=(if i+1=m then q+1 else q) at h
    rw [hD] at h
    exact h
  have rawAfter : ∀ t,depositAt+m<t→q+2≤(R t).state.val ∧ (R t).state.val<q+4 := by
    intro t ht
    exact afterD t (by change headerD+placement+m<t; rw [hD]; exact ht)
  have allAlloc : ∀ t,cut+paid<t→t≤cut+paid+allocPaid→N+8≤(Full t).state.val := by
    intro t low high
    let i:=t-(cut+paid)
    have date : cut+paid+i=t := by dsimp [i]; omega
    have h:=allocPost i (by dsimp [i]; omega) (by dsimp [i]; omega)
    rw [date] at h
    rw [h]
    exact Nat.le_add_right _ _
  have beforeCut : depositAt+m≤cut := by
    change (headerCut+placement)+m≤headerCut+(placement+m+m)
    rw [Nat.add_assoc headerCut placement m]
    exact Nat.add_le_add_left (Nat.le_add_right (placement+m) m) headerCut
  have chart:=texActualDepositModesThroughTwoReachedSplicesMaterial R Q Full q depositAt m cut (cut+paid)
    (cut+paid+allocPaid) B0 rfl beforeCut
    (Nat.le_add_right _ _) rawBefore rawRows rawAfter preArith arithHigh preAlloc allAlloc
  refine ⟨allocPaid,allocPos,allocLe,allocBound,firstAlloc,finish,?_,?_,?_,chart⟩
  · have endEq : Full (cut+paid+allocPaid)=phaseSpliceNewCfg (N+8) endFrame := finish
    have h:=congrArg Configuration.state endEq
    exact h.trans (congrArg (phaseSpliceNewMode (N+8)) mode)
  · change c.headB≤Bp
    dsimp [Bp]
    have nn : 0≤Int.ofNat s := Int.ofNat_le.mpr (Nat.zero_le _)
    omega
  · have p:= (chart.2.1 0 (Nat.two_pow_pos e)).1
    change (Full (depositAt+0)).headB=B0+0 at p
    simpa only [Nat.add_zero,Int.add_zero] using p

end TwoTapes.Physical.Preparation

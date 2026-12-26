module
public import WindowTexActualEnlargedFullStartupRawPlacementChronologyMaterial
public import WindowTexActualSelectedFullStartupOuterTable
public import WindowTexActualSelectedStartupMirrorStampMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual selected outer echo run at physical blocks,
with both true placement short producer and deposit event clocks
transported from the single raw measured allocator witness.
The actual short-low read is the literal packed raw A projection;
logical guide count is separate and untouched. -/
theorem texActualEnlargedFullStartupOuterPlacementAndDepositModesMaterial {q a b r p g : Nat} (hg : 0<g)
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
    let T:=texActualSelectedFullStartupOuterTable hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
    let R:=run T (texActualSelectedFullStartupOuterSeed k K localSeed)
    let modeBase:=texActualSelectedMirrorDepositBase k
    let W:=Bp+Int.ofNat (4*L+1)
    let shortLow:=fun (w : Fin (2*TexSelectedAllocatorFullA r a))=>
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr (stationarySlotOld (by decide : 0<2) w)))
    ∃ total beginShort, let depositAt:=beginShort+(k+1)*(m+m)
    depositAt+m≤total ∧
    (∀ t<total,(R t).state≠texActualSelectedFullStartupRawStop k K) ∧
    (R total).state=texActualSelectedFullStartupRawStop k K ∧
    (∀ t≤beginShort,(R t).state.val<146+18 ∨ modeBase+4≤(R t).state.val) ∧
    (∀ j≤k,∀ i<m,let t:=beginShort+j*(m+m)+i
      (R t).headB=W+Int.ofNat (j*m+i) ∧
      shortLow ((R t).tapeA ((R t).headA))=decide (i=0) ∧
      (R (t+1)).state.val=146+18+4*j+(if i+1=m then 1 else 0)) ∧
    (∀ j≤k,∀ i<m,let v:=(R (beginShort+j*(m+m)+m+i+1)).state.val
      146+18+4*j+2≤v ∧ v≤146+18+4*j+3) ∧
    (R 0).headB≤Bp ∧ (R depositAt).headB=B0 ∧
    (∀ t≤depositAt,(R t).state.val<modeBase ∨
      (modeBase+4≤(R t).state.val ∧ (R t).state.val<modeBase+13)) ∧
    (∀ i<m,(R (depositAt+i)).headB=B0+Int.ofNat i ∧
      (R (depositAt+i+1)).state.val=if i+1=m then modeBase+1 else modeBase) ∧
    (∀ t,depositAt+m<t → t≤total →
      (modeBase+2≤(R t).state.val ∧ (R t).state.val<modeBase+4) ∨ modeBase+13≤(R t).state.val) := by
  intro base localSeed c raw U L e u m Bp B0 Bc _q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant T R modeBase W shortLow
  let zeroParent : Table 1 (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
    fun q x y=>⟨q,x,y,.stay,.stay⟩
  let zeroStart : Configuration (1+116) (TexSelectedAllocatorFullA r a) (TexFixedArithFullB p b) :=
    ⟨phaseSpliceOldMode 116 (0:Fin 1),c.tapeA,c.tapeB,c.headA,c.headB⟩
  obtain ⟨first,_late,_clock,rest⟩:=texActualEnlargedFullStartupRawPlacementChronologyMaterial ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner
    zeroParent (0:Fin 1) zeroStart 0 k K s positive kPos ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA
    rfl header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
  let placement:=4*(L+L)+1+(k+1)*(m+m)
  let cut:=first+localPaid+(placement+m+m)
  let paid:=if e=0 then 2+s else u+u
  let beginShort:=first+localPaid+4*(L+L)+1
  let depositAt:=beginShort+(k+1)*(m+m)
  obtain ⟨allocPaid,_pos,_le,_bound,earlier,_finish,rawHit,beforeShort,forwardShort,reverseShort,startB,atCut,pre,dep,post⟩:=rest
  let total:=cut+paid+allocPaid
  let Q:=run (texActualSelectedFullStartupRawTable ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K)
    (texActualSelectedFullStartupRawSeed k K c)
  have transport (t : Nat) : texActualSelectedOuterStartupProject hg (R t)=Q t :=
    (texActualSelectedFullStartupOuterRun hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K localSeed t).1
  have states (t : Nat) : (R t).state=(Q t).state := congrArg Configuration.state (transport t)
  have heads (t : Nat) : (R t).headB=(Q t).headB := congrArg Configuration.headB (transport t)
  have headsA (t : Nat) : (R t).headA=(Q t).headA := congrArg Configuration.headA (transport t)
  have rawA (t : Nat) (z : Int) : stationarySlotOld (by decide : 0<2) ((R t).tapeA z)=(Q t).tapeA z :=
    congrArg (fun x=>x.tapeA z) (transport t)
  have timeFit : depositAt+m≤total := by
    have beforeCut : depositAt+m≤cut := by
      have date : depositAt=first+localPaid+placement := by dsimp [depositAt,beginShort,placement]; omega
      rw [date]
      change (first+localPaid+placement)+m≤(first+localPaid)+(placement+m+m)
      rw [Nat.add_assoc (first+localPaid) placement m]
      exact Nat.add_le_add_left (Nat.le_add_right (placement+m) m) (first+localPaid)
    exact beforeCut.trans ((Nat.le_add_right cut paid).trans (Nat.le_add_right (cut+paid) allocPaid))
  have date : beginShort+(k+1)*(m+m)=first+localPaid+placement := by dsimp [beginShort,placement]; omega
  refine ⟨total,beginShort,timeFit,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht bad
    have rawEarlier : (Q t).state≠texActualSelectedFullStartupRawStop k K := earlier t ht
    exact rawEarlier ((states t).symm.trans bad)
  · exact (states total).trans rawHit
  · intro t ht
    rw [states]
    exact beforeShort t ht
  · intro j hj i hi t
    obtain ⟨_,hB,low,mode⟩:=forwardShort j hj i hi
    refine ⟨(heads t).trans hB,?_,(congrArg Fin.val (states (t+1))).trans mode⟩
    unfold shortLow
    rw [rawA,headsA]
    exact low
  · intro j hj i hi
    dsimp only
    rw [states]
    exact reverseShort j hj i hi
  · rw [heads]
    exact startB
  · rw [heads,date]
    exact atCut
  · intro t ht
    rw [states]
    exact pre t (by rw [date] at ht; exact ht)
  · intro i hi
    rw [heads,states,date]
    exact dep i hi
  · intro t lo hi
    rw [states]
    exact post t (by rw [date] at lo; exact lo) hi

end TwoTapes.Physical.Preparation

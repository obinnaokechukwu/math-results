module
public import WindowTexActualSelectedFullStartupOuterAtRightCorner
public import WindowTexActualSelectedFullStartupOuterHomeReadyWithVisitsAndNavTiles
public import WindowTexActualSelectedAHomeRightCornerMeasured
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual fixed outer selected startup followed by the genuine A-home
and physical right-corner bank. The only additional B visit is the
explicitly granted caller/right-corner cell Bc−1; no new Bp chart is
assumed. Both physical raw tapes are held by the true home/corner rows. -/
theorem texActualSelectedFullStartupOuterAtRightCornerWithVisitsAndNavTiles {q a b r p g : Nat} (hg : 0<g)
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
    ownsB (Bc-1) →
    ∃ first,q50<first ∧ first≤q50+literalScaleClock s (unaryHalvingDepth s)+2*s+1+
      extraTrimClock (s-(unaryHalvingDepth s)/5) ∧
    let localPaid:=(if e=0 then 0 else s+(s-e+s))+(1+(if e=0 then 0 else unaryCountCompleteAt e)+m+(m+m)+s)
    let cut:=first+localPaid+(4*(L+L)+1+(k+1)*(m+m)+m+m)
    let paid:=if e=0 then 2+s else u+u
    let T:=texActualSelectedFullStartupOuterTable hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k K
    let init:=texActualSelectedFullStartupOuterSeed k K localSeed
    let R:=run T init
    let home:=fun w : Fin (2*TexSelectedAllocatorFullA r a)=>
      texSelectedAllocatorRawOrigin ha0 (texSelectedAllocatorNavRead hN hw ha hA hr (stationarySlotOld (by decide : 0<2) w))
    let high:=fun w : Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b)=>
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hbody hret (stationarySlotOld (texEpochRecordGuidePos hg) w)))
    let H:=texActualSelectedAHomeRightCornerBank home high
    let M:=texActualSelectedFullStartupRawModeCount k K
    let J:=phaseSpliceTable T H (texActualSelectedFullStartupRawStop k K) (0:Fin (2+3))
    let Full:=run J (phaseSpliceOldCfg (2+3) init)
    ∃ allocPaid,0<allocPaid ∧ allocPaid≤(K+11)*L ∧
    let endTime:=cut+paid+allocPaid
    let homePaid:=K*L+((if K%2=0 then 1 else m)+1)
    let total:=endTime+homePaid
    let stop:=phaseSpliceNewMode M (phaseSpliceNewMode 2 (2:Fin 3))
    let out:=Full total
    (∀ t<total,(Full t).state≠stop) ∧ out.state=stop ∧
    out.headA=entry.headA ∧ out.headB=Bc-1 ∧
    (∀ t≤endTime,Full t=phaseSpliceOldCfg (2+3) (R t)) ∧
    (∀ t≤homePaid,let x:=Full (endTime+t)
      x.tapeA=(R endTime).tapeA ∧ x.tapeB=(R endTime).tapeB ∧ ownsA x.headA ∧ ownsB x.headB) ∧
    (∀ t≤total,∀ z,stationarySlotPayload (by decide : 0<2) ((Full t).tapeA z)=stationarySlotPayload (by decide : 0<2) (entry.tapeA z) ∧
      stationarySlotPayload (texEpochRecordGuidePos hg) ((Full t).tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (entry.tapeB z)) ∧
    (∀ i<L,let w:=stationarySlotOld (by decide : 0<2) (out.tapeA (out.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))=decide (i+1=L)) ∧
    (∀ i<m,let w:=stationarySlotOld (by decide : 0<2) (out.tapeA (out.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hr w))=decide (i+1=m)) ∧
    (∀ i<s,(texChildHeaderPackedWriter hbody).first (unitRulerOld hret (stationarySlotOld (texEpochRecordGuidePos hg) (out.tapeB (entry.headB+Int.ofNat i))))=decide (i=0)) ∧
    (∀ t≤total,ownsA (Full t).headA ∧ ownsB (Full t).headB) ∧
    (∀ j<2^u,∀ t<K*m,
      let w:=stationarySlotOld (by decide : 0<2) (out.tapeA (entry.headA+Int.ofNat (j*(K*m)+t)))
      let nav:=texSelectedAllocatorNavRead hN hw ha hA hr w
      rulerLowBit (unitRulerBits nav)=decide (t=0) ∧
      rulerHighBit (unitRulerBits nav)=decide (t+1=K*m)) := by
  intro base localSeed c raw U L e u m Bp B0 Bc q50 header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant cornerOwn
  obtain ⟨first,late,clock,rest⟩ := texActualSelectedFullStartupOuterHomeReadyWithVisitsAndNavTiles hg ha0 hN hw ha hA hr h0 hc hb hp hB hbody hret hs hinner entry k K s positive kPos
    ownsA ownsB scratchA scratchB countLease stripeLease shelfLease arithB navA header frameA frameB countGrant stripeGrant shelfGrant trimGrant corridor deposit author navGrant
  refine ⟨first,late,clock,?_⟩
  intro localPaid cut paid T init R home high H M J Full
  obtain ⟨allocPaid,ap,ab,earlier,mode,atA,atB,payload,_,long,short,bshort,firstHeader,unique,allVisits,navTiles⟩ := rest
  refine ⟨allocPaid,ap,ab,?_⟩
  intro endTime homePaid total stop out
  let allocOut:=R endTime
  let hsSeed:=phaseSpliceView (0:Fin 2) allocOut
  have hit : allocOut.state=texActualSelectedFullStartupRawStop k K := mode
  have before : ∀ t<endTime,(R t).state≠texActualSelectedFullStartupRawStop k K := earlier
  have homeAtA : hsSeed.headA=entry.headA+Int.ofNat (K*L-1) := atA
  have homeAtB : hsSeed.headB=texSlotKNavAnchor B0 m K := atB
  have mp : 0<m := Nat.two_pow_pos _
  have lp : 0<L := Nat.two_pow_pos _
  have lenPos : 0<K*L := Nat.mul_pos kPos lp
  have align : B0+Int.ofNat (m-1)=Bc-2 :=
    (texActualSelectedArithmeticBLeaseFromPlacement s k positive Bp ownsB scratchB arithB corridor deposit author).2.2.symm
  have homeChart : ∀ i<K*L,home (hsSeed.tapeA (entry.headA+Int.ofNat i))=decide (i=0) := by
    intro i hi
    have nonneg : 0≤Int.ofNat i := Int.natCast_nonneg _
    have cap : Int.ofNat i≤Int.ofNat (K*L-1) := Int.ofNat_le.mpr (by omega)
    have h := unique (entry.headA+Int.ofNat i) (by omega) (by
      change entry.headA+Int.ofNat i≤entry.headA+Int.ofNat (K*L-1)
      omega)
    change home (hsSeed.tapeA (entry.headA+Int.ofNat i))=decide (entry.headA+Int.ofNat i=entry.headA) at h
    have eq : entry.headA+Int.ofNat i=entry.headA ↔ i=0 := by simp only [Int.ofNat_eq_natCast]; omega
    exact h.trans (decide_eq_decide.mpr eq)
  have bChart : ∀ i<m,high (hsSeed.tapeB (B0+Int.ofNat i))=decide (i+1=m) := by
    intro i hi
    exact (congrArg rulerHighBit (bshort i hi)).trans (rulerTwoBitsRead (decide (i=0)) (decide (i+1=m))).2
  have aLease : ∀ i<K*L,ownsA (entry.headA+Int.ofNat i) := fun i hi=>(navGrant i hi).1
  have bGrant : ∀ z,B0≤z→z≤Bc-1 → ownsB z := by
    intro z low high
    by_cases corner : z=Bc-1
    · rwa [corner]
    · let i:=(z-B0).toNat
      have cast : Int.ofNat i=z-B0 := Int.toNat_of_nonneg (by omega)
      have ih : i<m := by
        have castBound : Int.ofNat i≤Int.ofNat (m-1) := by
          rw [cast]
          omega
        have bound := Int.ofNat_le.mp castBound
        omega
      have addr : B0+Int.ofNat i=z := by rw [cast]; omega
      rw [←addr]
      exact (deposit i ih).1
  obtain ⟨localRun,echo⟩ := texActualSelectedAHomeRightCornerMeasured home high hsSeed rfl
    (K*L) m K lenPos mp entry.headA B0 Bc homeAtA homeAtB align homeChart bChart ownsA ownsB aLease bGrant
  have entryEq : phaseSpliceView (0:Fin (2+3)) allocOut=phaseSpliceOldCfg 3 hsSeed := rfl
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst T H (texActualSelectedFullStartupRawStop k K) (0:Fin (2+3)) init endTime hit before
  have later (t : Nat) (pos : 0<t) : Full (endTime+t)=phaseSpliceNewCfg M (run H (phaseSpliceOldCfg 3 hsSeed) t) := by
    have e:=post (t-1)
    rw [show t-1+1=t by omega] at e
    change Full (endTime+t)=phaseSpliceNewCfg M (run H (phaseSpliceView (0:Fin (2+3)) allocOut) t) at e
    rw [entryEq] at e
    exact e
  have hp : 0<homePaid := by dsimp [homePaid]; omega
  have finalEq : out=phaseSpliceNewCfg M (run H (phaseSpliceOldCfg 3 hsSeed) homePaid) := later homePaid hp
  have exactEnd : out=⟨stop,allocOut.tapeA,allocOut.tapeB,entry.headA,Bc-1⟩ :=
    finalEq.trans (congrArg (phaseSpliceNewCfg M) localRun.2.1)
  have beforeAll : ∀ t<total,(Full t).state≠stop := by
    intro t ht bad
    by_cases early : t≤endTime
    · have eq : Full t=phaseSpliceOldCfg (2+3) (R t) := pre t early
      rw [eq] at bad
      have value:=congrArg Fin.val bad
      change (R t).state.val=M+(phaseSpliceNewMode 2 (2:Fin 3)).val at value
      have cap:=(R t).state.isLt
      omega
    · have eq : Full t=phaseSpliceNewCfg M (run H (phaseSpliceOldCfg 3 hsSeed) (t-endTime)) := by
        calc
          Full t=Full (endTime+(t-endTime)) := congrArg Full (by omega)
          _=_ := later _ (by omega)
      rw [eq] at bad
      have h : (run H (phaseSpliceOldCfg 3 hsSeed) (t-endTime)).state=phaseSpliceNewMode 2 (2:Fin 3) :=
        Fin.ext (Nat.add_left_cancel (congrArg Fin.val bad))
      exact localRun.1 (t-endTime) (by change t<endTime+homePaid at ht; omega) h
  have localFields : ∀ t≤homePaid,let x:=Full (endTime+t)
      x.tapeA=allocOut.tapeA ∧ x.tapeB=allocOut.tapeB ∧ ownsA x.headA ∧ ownsB x.headB := by
    intro t ht
    by_cases zero : t=0
    · subst t
      have eq : Full endTime=phaseSpliceOldCfg (2+3) allocOut := pre _ (Nat.le_refl _)
      change (Full endTime).tapeA=allocOut.tapeA ∧ (Full endTime).tapeB=allocOut.tapeB ∧ ownsA (Full endTime).headA ∧ ownsB (Full endTime).headB
      rw [eq]
      exact ⟨rfl,rfl,(localRun.2.2 0 (Nat.zero_le _)).1,(localRun.2.2 0 (Nat.zero_le _)).2⟩
    · change (Full (endTime+t)).tapeA=allocOut.tapeA ∧ (Full (endTime+t)).tapeB=allocOut.tapeB ∧ ownsA (Full (endTime+t)).headA ∧ ownsB (Full (endTime+t)).headB
      rw [later t (Nat.pos_of_ne_zero zero)]
      exact ⟨(echo t).1,(echo t).2,(localRun.2.2 t ht).1,(localRun.2.2 t ht).2⟩
  refine ⟨beforeAll,congrArg (fun x=>x.state) exactEnd,congrArg (fun x=>x.headA) exactEnd,congrArg (fun x=>x.headB) exactEnd,pre,localFields,?_,?_,?_,?_,?_,?_⟩
  · intro t ht z
    by_cases early : t≤endTime
    · have eq : Full t=phaseSpliceOldCfg (2+3) (R t) := pre t early
      rw [eq]
      exact payload t early z
    · have date : endTime+(t-endTime)=t := by omega
      have h:=localFields (t-endTime) (by change t≤endTime+homePaid at ht; omega)
      rw [date] at h
      rw [h.1,h.2.1]
      exact payload endTime (Nat.le_refl _) z
  · intro i hi
    rw [exactEnd]
    exact long i hi
  · intro i hi
    rw [exactEnd]
    exact short i hi
  · intro i hi
    rw [exactEnd]
    exact firstHeader i hi
  · intro t ht
    by_cases early : t≤endTime
    · have eq : Full t=phaseSpliceOldCfg (2+3) (R t) := pre t early
      rw [eq]
      exact allVisits t early
    · have date : endTime+(t-endTime)=t := by omega
      have remBound : t-endTime≤homePaid := by change t≤endTime+homePaid at ht; omega
      have h:=localFields (t-endTime) remBound
      rw [date] at h
      exact ⟨h.2.2.1,h.2.2.2⟩

  · intro j hj t ht
    rw [exactEnd]
    exact navTiles j hj t ht


end TwoTapes.Physical.Preparation

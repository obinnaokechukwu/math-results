module
public import WindowTexActualFirstReturnCueLocalBankMeasuredMaterial
public import WindowTexActualFirstReturnCueWriteHomesHeaderRawExteriorMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Same actual fixed physical run, exposing raw B word equality
strictly outside the real indexed tuple-writing interval, including
inside the newly authored cue station. Outer cues may change. -/
theorem texActualFirstReturnCueLocalBankRawExteriorMeasuredMaterial {a b p h k g : Nat}
    (hk : 0<k) (G : (Fin (k+1)→Bool)≃Fin h) (hg : 0<h) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (ha0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB (ConsumedPackedB a))))
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (E : Fin p≃(Fin k→Fin g×Bool))
    (token first last : Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b))→Bool)
    (mark : Fin (TexOriginalSharedFrameB p (TexFixedArithRaw b))→Fin k→Bool)
    (recordEnd : Fin (TexOriginalSharedFrameB p (TexFixedArithRaw b))→Bool)
    (c : Configuration 3 (2*TexSelectedAllocatorFullA p a) (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)))
    (entry : c.state=0)
    (Bp : Int) (s e stationN center d : Nat) (positive : 0<s) (left : Bp≤c.headB-2)
    (headerRoom : Bp+Int.ofNat s≤c.headB) (radius : d≤center)
    (rightRoom : Bp+Int.ofNat s+Int.ofNat center+Int.ofNat d≤c.headB-2)
    (np : 0<stationN) (centerFit : center<stationN) (rightStation : center+d<stationN) :
    let gr:=texEpochRecordGuidePos hg
    let bp:=fun w=>decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr w=1)
    let low:=fun w : Fin (2*TexSelectedAllocatorFullA p a)=>rulerLowBit (unitRulerBits (texSelectedAllocatorNavRead hN hw ha hA hp
      (stationarySlotOld (by decide : 0<2) w)))
    let n:=2*d+1
    let Dleft:=Bp+Int.ofNat s+Int.ofNat center-Int.ofNat d
    let Dhigh:=Dleft+Int.ofNat (2*d)
    (∀ i<e,token (c.tapeB (c.headB+Int.ofNat i))=true ∧ first (c.tapeB (c.headB+Int.ofNat i))=decide (i=0) ∧
      last (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=e)) →
    (e=0→token (c.tapeB c.headB)=false) →
    (∀ i<n,texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB (c.headB+Int.ofNat e+Int.ofNat i))=(if i+1=n then 1 else 0)) →
    (∀ i<n,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0)) →
    (∀ z,Bp≤z→z≤c.headB-2→bp (c.tapeB z)=decide (z=Bp)) →
    (∀ i<s,token (c.tapeB (Bp+Int.ofNat i))=true ∧ last (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s)) →
    (∀ i<stationN,recordEnd (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat s+Int.ofNat i)))=decide (i+1=stationN)) →
    (∀ i<stationN,∀ j,mark (stationarySlotOld gr (c.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j=decide (i=center)) →
    ∀ (ownsA ownsB writesA writesB : Int→Prop),
    ownsA c.headA → ownsB c.headB →
    (∀ i<n,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i)) →
    (∀ i≤e,ownsB (c.headB+Int.ofNat i)) →
    (∀ i<n,ownsB (c.headB+Int.ofNat e+Int.ofNat i)) →
    (∀ z,c.headA≤z→z≤c.headA+Int.ofNat (2*d) → ownsA z) →
    (∀ z,Bp≤z→z≤c.headB → ownsB z) →
    (∀ i<stationN,ownsB (Bp+Int.ofNat s+Int.ofNat i) ∧ writesB (Bp+Int.ofNat s+Int.ofNat i)) →
    (∀ i<n,writesB (Dleft+Int.ofNat i)) →
    let stage:=texActualFirstReturnStageAndRewindTableMaterial (a:=a) hp hd hh hr gr token last low
    let tail:=texActualFirstReturnCueWriteHomesHeaderTableMaterial (a:=a) hk G hg hp hd hh hr E bp token last mark recordEnd low
    let rev:=texActualFirstReturnPositiveHeaderReverseTableMaterial (a:=2*TexSelectedAllocatorFullA p a) first
    let tl:Fin 24:=0
    let z:=phaseSpliceTable stage tail (phaseSpliceNewMode 4 (1:Fin 2)) tl
    let pos:=phaseSpliceTable (phaseSpliceTable stage rev (phaseSpliceNewMode 4 (1:Fin 2)) (phaseSpliceOldMode 2 (0:Fin 2))) tail (phaseSpliceNewMode 6 (phaseSpliceNewMode 2 (1:Fin 2))) tl
    let T:=texActualFirstReturnTokenBranchesTableMaterial token z pos (0:Fin 30) (0:Fin 34)
    let start:=phaseSpliceOldCfg 34 (phaseSpliceOldCfg 30 c)
    let stagePaid:=(if e=0 then 1 else e)+n+n
    let destPaid:=((2+((c.headB-2-Bp).toNat+1)+s)+(stationN+(stationN-center)))+(n+n)
    let homePaid:=n+((Dhigh-Bp).toNat+1)+s
    let tailPaid:=destPaid+n+homePaid
    let paid:=1+(stagePaid+(if e=0 then 0 else 1+e)+tailPaid)
    let out:=run T start paid
    let zStop:=phaseSpliceOldMode 34 (phaseSpliceNewMode 3 (phaseSpliceNewMode 6 (phaseSpliceNewMode 18 (phaseSpliceNewMode 4 (1:Fin 2)))))
    let pStop:=phaseSpliceNewMode (3+30) (phaseSpliceNewMode (6+4) (phaseSpliceNewMode 18 (phaseSpliceNewMode 4 (1:Fin 2))))
    TexOriginalMeasuredWriteBank T start paid out ownsA ownsB ∧
    out.state=(if e=0 then zStop else pStop) ∧
    (∀ t<paid,(run T start t).state≠zStop ∧ (run T start t).state≠pStop) ∧
    out.headA=c.headA ∧ out.headB=Bp+Int.ofNat s ∧
    (∀ i<n,texActualFirstReturnBDataMaterial hp hd hh hr gr (out.tapeB (Dleft+Int.ofNat i))=
      texActualFirstReturnBDataMaterial hp hd hh hr gr (c.tapeB (c.headB+Int.ofNat e+Int.ofNat i))) ∧
    (∀ i<stationN,∀ j : Fin k,texEpochLaneGuideRead G hg (out.tapeB (Bp+Int.ofNat s+Int.ofNat i)) j.castSucc=decide (i=center)) ∧
    (∀ i<stationN,texEpochLaneGuideRead G hg (out.tapeB (Bp+Int.ofNat s+Int.ofNat i)) (Fin.last k)=false) ∧
    (∀ z,texEpochRecordLeftRead hg (out.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      texActualFirstReturnBEndMaterial hd hh hr gr (out.tapeB z)=texActualFirstReturnBEndMaterial hd hh hr gr (c.tapeB z) ∧
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (out.tapeB z)).2=(texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2 ∧
      bp (out.tapeB z)=bp (c.tapeB z)) ∧
    (∀ z,¬writesB z → out.tapeB z=c.tapeB z) ∧
    (∀ z,(∀ i<stationN,z≠Bp+Int.ofNat s+Int.ofNat i) → out.tapeB z=c.tapeB z) ∧
    (∀ z,texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (out.tapeA z))=
      texSelectedAllocatorNavRead hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
      texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (out.tapeA z))=
      texSelectedStartupDeepA ha0 hN hw ha hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z))) ∧
    (∀ z,stationarySlotPayload (by decide : 0<2) (out.tapeA z)=stationarySlotPayload (by decide : 0<2) (c.tapeA z)) ∧
    (∀ z,(out.tapeA z≠c.tapeA z) → writesA z) ∧
    (∀ z,texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) (out.tapeA z))=texFixedSecondARead ha hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z))) ∧
    (∀ z,(∀ i<n,z≠Dleft+Int.ofNat i) → stationarySlotOld gr (out.tapeB z)=stationarySlotOld gr (c.tapeB z)) := by
  intro gr bp low n Dleft Dhigh childHeader zeroToken childRecord lowChart guide header endChart markChart ownsA ownsB writesA writesB
    parkA parkB stageLease headerLease recordLease leaseA leaseB stationLease grant stage tail rev tl z pos T start stagePaid destPaid homePaid tailPaid paid out zStop pStop
  let A:=2*TexSelectedAllocatorFullA p a
  let D:=TexEpochRecordGuideSize h*TexOriginalSharedFrameB p (TexFixedArithRaw b)
  let seed2 : Configuration 2 A D:=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
  let stageSeed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 seed2)
  let stageOut:=run stage stageSeed stagePaid
  obtain ⟨stageRun,stageStop,stageHome,stageB,stageTapeB,stageData,stageEdge,stageFields,stageOuter,stageGrant,stageShort⟩:=
    texActualFirstReturnStageAndRewindWithShortMeasuredMaterial hp ha0 hN hw ha hA hd hh hr gr token last seed2 rfl e n
      (by dsimp [n]; omega) (fun i hi=>⟨(childHeader i hi).1,(childHeader i hi).2.2⟩)
      zeroToken childRecord lowChart ownsA ownsB writesA stageLease parkA headerLease recordLease
  let tailSeed3 : Configuration 3 A D:=⟨0,stageOut.tapeA,stageOut.tapeB,c.headA,c.headB⟩
  let tailSeed:=phaseSpliceOldCfg ((2+2)+2) (phaseSpliceOldCfg 2
    (phaseSpliceOldCfg (3+2) (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 tailSeed3)))))
  let tailOut:=run tail tailSeed tailPaid
  have heldB : stageOut.tapeB=c.tapeB := stageTapeB
  have heldLow (i : Nat) (hi : i<n) : low (stageOut.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    have eq : low (stageOut.tapeA (c.headA+Int.ofNat i))=low (c.tapeA (c.headA+Int.ofNat i)) :=
      congrArg (fun v=>rulerLowBit (unitRulerBits v)) (stageFields (c.headA+Int.ofNat i)).1
    rw [eq]
    exact lowChart i hi
  let allowed:=fun z : Int=>writesB z ∧ ∃ i<stationN,z=Bp+Int.ofNat s+Int.ofNat i
  have stationAllowed (i : Nat) (hi : i<stationN) :
      ownsB (Bp+Int.ofNat s+Int.ofNat i) ∧ allowed (Bp+Int.ofNat s+Int.ofNat i) :=
    ⟨(stationLease i hi).1, (stationLease i hi).2, i,hi,rfl⟩
  have tupleAllowed (i : Nat) (hi : i<n) : allowed (Dleft+Int.ofNat i) := by
    let j:=center-d+i
    have within : j<stationN := by dsimp [n] at hi; dsimp [j]; omega
    have coord : Dleft+Int.ofNat i=Bp+Int.ofNat s+Int.ofNat j := by
      change Bp+Int.ofNat s+Int.ofNat center-Int.ofNat d+Int.ofNat i=Bp+Int.ofNat s+Int.ofNat (center-d+i)
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_sub radius]
      omega
    exact ⟨grant i hi,j,within,coord⟩
  obtain ⟨tailRun,tailStop,tailA,tailB,tailTapeA,tailData,tailCues,tailExtra,tailFields,tailOutside,tailRawExterior⟩:=
    texActualFirstReturnCueWriteHomesHeaderRawExteriorMeasuredMaterial hk G hg h0 hc hb hp hB hd hh hr E token last mark recordEnd low tailSeed3 rfl
      Bp s stationN center d positive np centerFit left headerRoom radius rightRoom rightStation
      (fun z lo hi=>by change bp (stageOut.tapeB z)=_; rw [heldB]; exact guide z lo hi)
      (fun i hi=>by change token (stageOut.tapeB (Bp+Int.ofNat i))=_ ∧ last (stageOut.tapeB (Bp+Int.ofNat i))=_; rw [heldB]; exact header i hi)
      (fun i hi=>by change recordEnd (stationarySlotOld gr (stageOut.tapeB (Bp+Int.ofNat s+Int.ofNat i)))=_; rw [heldB]; exact endChart i hi)
      (fun i hi j=>by change mark (stationarySlotOld gr (stageOut.tapeB (Bp+Int.ofNat s+Int.ofNat i))) j=_; rw [heldB]; exact markChart i hi j)
      stageEdge heldLow ownsA ownsB allowed leaseA leaseB stationAllowed tupleAllowed
  have reversed (ep : 0<e) :
      TexOriginalMeasuredWriteBank rev (phaseSpliceView (phaseSpliceOldMode 2 (0:Fin 2)) stageOut)
        (1+e) ⟨phaseSpliceNewMode 2 (1:Fin 2),stageOut.tapeA,stageOut.tapeB,c.headA,c.headB⟩ ownsA ownsB := by
    let revSeed : Configuration 2 A D:=⟨0,stageOut.tapeA,stageOut.tapeB,stageOut.headA,stageOut.headB⟩
    have coordinate (z : Int) (lo : c.headB≤z) (hi : z≤stageOut.headB) :
        let i:=(z-c.headB).toNat
        c.headB+Int.ofNat i=z ∧ i≤e := by
      intro i
      have cast : Int.ofNat i=z-c.headB := Int.toNat_of_nonneg (by omega)
      have top : Int.ofNat i≤Int.ofNat e := by
        have posB : stageOut.headB=c.headB+Int.ofNat e := stageB
        rw [posB] at hi
        omega
      exact ⟨by omega,Int.ofNat_le.mp top⟩
    have firstChart (z : Int) (lo : c.headB≤z) (hi : z<revSeed.headB) :
        first (revSeed.tapeB z)=decide (z=c.headB) := by
      change z<stageOut.headB at hi
      let i:=(z-c.headB).toNat
      obtain ⟨atZ,_cap⟩:=coordinate z lo hi.le
      change c.headB+Int.ofNat i=z at atZ
      have strictI : i<e := by
        have pose : stageOut.headB=c.headB+Int.ofNat e := stageB
        rw [←atZ,pose] at hi
        have bound : Int.ofNat i<Int.ofNat e := by omega
        exact Int.ofNat_lt.mp bound
      have raw:=(childHeader i strictI).2.1
      rw [atZ] at raw
      have eq : (i=0)↔z=c.headB := by
        constructor
        · intro z0
          rw [z0] at atZ
          change c.headB+0=z at atZ
          omega
        · intro home
          dsimp [i]
          rw [home]
          simp
      change first (stageOut.tapeB z)=_
      rw [heldB]
      exact raw.trans (decide_eq_decide.mpr eq)
    have revLease (z : Int) (lo : c.headB≤z) (hi : z≤revSeed.headB) : ownsB z := by
      obtain ⟨atZ,cap⟩:=coordinate z lo hi
      rw [←atZ]
      exact headerLease _ cap
    have atA : revSeed.headA=c.headA := stageHome
    have atB : revSeed.headB=c.headB+Int.ofNat e := stageB
    have actual:=texActualFirstReturnPositiveHeaderReverseMeasuredMaterial first revSeed rfl c.headB e ep atB firstChart
      ownsA ownsB (by rw [atA]; exact parkA) revLease
    have done : run rev (phaseSpliceOldCfg 2 revSeed) (1+e)=
        ⟨phaseSpliceNewMode 2 1,stageOut.tapeA,stageOut.tapeB,c.headA,c.headB⟩ := by
      have h := actual.2.1
      change run rev (phaseSpliceOldCfg 2 revSeed) (1+e)=_ at h
      rw [atA] at h
      exact h
    exact ⟨actual.1,done,actual.2.2⟩
  have posToken (ep : 0<e) : token (c.tapeB c.headB)=true := by
    have h:=(childHeader 0 ep).1
    change token (c.tapeB (c.headB+0))=true at h
    rw [Int.add_zero] at h
    exact h
  have zeroPose (ez : e=0) : stageOut.headB=c.headB := by
    have h : stageOut.headB=c.headB+Int.ofNat e := stageB
    rw [ez] at h
    change stageOut.headB=c.headB+0 at h
    rw [Int.add_zero] at h
    exact h
  have positiveTail : 0<tailPaid := by
    change 0<destPaid+n+homePaid
    have hn : 0<n := Nat.zero_lt_succ (2*d)
    exact hn.trans_le ((Nat.le_add_left n destPaid).trans (Nat.le_add_right (destPaid+n) homePaid))
  have stageRun' : TexOriginalMeasuredWriteBank stage stageSeed stagePaid stageOut ownsA ownsB := stageRun
  have tailRun' : TexOriginalMeasuredWriteBank tail tailSeed tailPaid tailOut ownsA ownsB := tailRun
  have assembled:=texActualFirstReturnLocalBranchAssemblyGeneralMaterial token stage rev tail tl c entry stageSeed stageOut rfl stageStop
    tailOut e stagePaid tailPaid positiveTail posToken zeroToken ownsA ownsB parkA parkB
    stageRun' zeroPose stageHome reversed tailRun'
  let zOut:=phaseSpliceNewCfg 6 tailOut
  let pOut:=phaseSpliceNewCfg (6+4) tailOut
  let totalOut:=if e=0 then phaseSpliceOldCfg 34 (phaseSpliceNewCfg 3 zOut) else phaseSpliceNewCfg (3+30) pOut
  have whole : TexOriginalMeasuredWriteBank T start paid totalOut ownsA ownsB := assembled.1
  have endpoint : out=totalOut := whole.atStop
  have rawA : out.tapeA=stageOut.tapeA := by
    rw [endpoint]
    change totalOut.tapeA=stageOut.tapeA
    unfold totalOut
    split <;> exact tailTapeA
  have rawB : out.tapeB=tailOut.tapeB := by
    rw [endpoint]
    change totalOut.tapeB=tailOut.tapeB
    unfold totalOut
    split <;> rfl
  refine ⟨endpoint.symm ▸ whole,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [endpoint]
    unfold totalOut
    by_cases ez : e=0
    · simp only [ite_eq_left ez]
      change phaseSpliceOldMode 34 (phaseSpliceNewMode 3 (phaseSpliceNewMode 6 tailOut.state))=_
      exact congrArg (fun t : Fin 24=>phaseSpliceOldMode 34 (phaseSpliceNewMode 3 (phaseSpliceNewMode 6 t))) tailStop
    · simp only [ite_eq_right ez]
      change phaseSpliceNewMode (3+30) (phaseSpliceNewMode (6+4) tailOut.state)=_
      exact congrArg (fun t : Fin 24=>phaseSpliceNewMode (3+30) (phaseSpliceNewMode (6+4) t)) tailStop
  · intro t ht
    have bothEarly:=assembled.2 t ht
    change (run T start t).state≠phaseSpliceOldMode 34 (phaseSpliceNewMode 3 (phaseSpliceNewMode 6 tailOut.state)) ∧
      (run T start t).state≠phaseSpliceNewMode (3+30) (phaseSpliceNewMode (6+4) tailOut.state) at bothEarly
    rw [tailStop] at bothEarly
    exact bothEarly
  · rw [endpoint]
    unfold totalOut
    split <;> exact tailA
  · rw [endpoint]
    unfold totalOut
    split <;> exact tailB
  · intro i hi
    rw [rawB]
    exact (tailData i hi).trans (stageData i hi)
  · intro i hi j
    rw [rawB]
    exact tailCues i hi j
  · intro i hi
    rw [rawB]
    exact tailExtra i hi
  · intro z
    rw [rawB]
    have h:=tailFields z
    change texEpochRecordLeftRead hg (tailOut.tapeB z)=texEpochRecordLeftRead hg (stageOut.tapeB z) ∧
      texActualFirstReturnBEndMaterial hd hh hr gr (tailOut.tapeB z)=texActualFirstReturnBEndMaterial hd hh hr gr (stageOut.tapeB z) ∧
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (tailOut.tapeB z)).2=(texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (stageOut.tapeB z)).2 ∧
      bp (tailOut.tapeB z)=bp (stageOut.tapeB z) at h
    rw [heldB] at h
    exact h
  · intro z off
    rw [rawB]
    exact (tailOutside z (fun h=>off h.1)).trans (congrFun heldB z)
  · intro z off
    rw [rawB]
    have no : ¬allowed z := by
      intro h
      obtain ⟨i,hi,eq⟩:=h.2
      exact off i hi eq
    exact (tailOutside z no).trans (congrFun heldB z)
  · intro z
    rw [rawA]
    exact stageFields z
  · intro z
    rw [rawA]
    exact stageOuter z
  · intro z diff
    apply stageGrant z
    intro eq
    exact diff ((congrFun rawA z).trans eq)
  · intro z
    rw [rawA]
    exact stageShort z

  · intro z off
    rw [rawB]
    exact (tailRawExterior z off).trans (congrArg (fun tape=>stationarySlotOld gr (tape z)) heldB)

end TwoTapes.Physical.Preparation

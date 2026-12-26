module
public import WindowTexOriginalActualSuccessfulShiftLaneTable
public import WindowTexOriginalActualFitStickySplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual prepared header/body equality from the native protected
temporary-slot projection. This is the real raw child datum below
the selected payload field and external cap, not the old alias. -/
theorem texActualShiftPreparedRawProtectedMaterial {p a : Nat}
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (u v : Fin (TexActualSuccessShiftA p a))
    (held : texEpochIncomingSlotProtected hp u=texEpochIncomingSlotProtected hp v) :
    texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) u)=
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) v) := by
  have header (z : Fin (TexActualSuccessShiftA p a)) :
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) z)=
        texHeaderBody hA (stationarySlotOld (by decide : 0<2)
          (texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp z).1) := by
    change texHeaderBody hA (texOriginalDirectDonorField hp (stationarySlotOld (by decide : 0<2) z))=_
    rw [texActualDetectorIncomingProtectedHeader hp z]
  rw [header u,header v,held]

/-- Physical tail23: actual retained and saved suffix capture,
then the literal complete stage deposit and A-home. The two
empty/nonempty terminals launch the exact same final bank.
The actual stage contents, not a supplied shifted chart,
determine every resulting selected W glyph and head mark. -/
theorem texOriginalActualSuccessfulShiftTail {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1)→Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k)
    (slotLow : Fin (TexActualSuccessShiftA p a)→Bool)
    (lowFactor : ∀ x y,stationarySlotOld (by decide : 0<2) x=stationarySlotOld (by decide : 0<2) y→slotLow x=slotLow y)
    (lowProtected : ∀ x y,texEpochIncomingSlotProtected hp x=texEpochIncomingSlotProtected hp y→slotLow x=slotLow y)
    (hA : 0<TexActualDetectorDeepRawA a)
    (c : Configuration 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (Aj W : Int) (m used : Nat) (mp : 0<m) (fit : used≤m)
    (atNear : c.headA=Aj+Int.ofNat m) (atRetained : c.headB=W+Int.ofNat used)
    (cap : ∀ i≤6*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=0∨i=6*m))
    (lowChart : ∀ i≤7*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (wallChart : ∀ z,W≤z→z≤W+Int.ofNat (8*m)→texEpochLaneGuideRead D hg (c.tapeB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m)))
    (leftChart : ∀ z,W≤z→z≤W+Int.ofNat (6*m)→texEpochRecordLeftRead hg (c.tapeB z)=decide (z=W))
    (savedLeft : ∀ i≤m+1,texEpochRecordLeftRead hg (c.tapeB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1))
    (ownsA ownsB writesA writesB : Int→Prop)
    (aLease : ∀ i≤7*m,ownsA (Aj+Int.ofNat i))
    (stageGrant : ∀ i≤6*m,writesA (Aj+Int.ofNat (m+i)))
    (bLease : ∀ z,W≤z→z≤W+Int.ofNat (8*m)→ ownsB z)
    (wGrant : ∀ i≤6*m,writesB (W+Int.ofNat i)) :
    let wall:=fun w=>texEpochLaneGuideRead D hg w (Fin.last k)
    let suffix:=texOriginalActualShiftStageSuffixTable hp hd hh hr hg E lane wall
    let stageCross:=texOriginalActualStageLeaveFar (a:=TexActualSuccessShiftA p a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let stageSeek:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
      (texEpochSlotOneWindowCap (p:=p) (a:=a)) .left .stay false
    let erase:=texOriginalActualStageNearErase (p:=p) (a:=a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)
    let stageReturn:=phaseSpliceTable (phaseSpliceTable stageCross stageSeek (1:Fin 2) (0:Fin 2)) erase (3:Fin 4) (0:Fin 2)
    let windowReturn:=phaseSpliceTable
      (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) wall)
      (taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) (texEpochRecordLeftRead hg))
      (1:Fin 2) (0:Fin 2)
    let prepare:=phaseSpliceTable stageReturn windowReturn (5:Fin 6) (0:Fin 4)
    let deposit:=texEpochInitialWindowDepositSignedTable (a:=a) hp hd hh hr E lane hg false
    let write:=phaseSpliceTable prepare deposit (9:Fin 10) (0:Fin 2)
    let final:=phaseSpliceTable write (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) slotLow .left .stay false) (11:Fin 12) (0:Fin 2)
    let T:=texOriginalActualFitStickySplice suffix final (4:Fin 9) (8:Fin 9) (0:Fin 14) (0:Fin 14)
    let seed9:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c))
    let seed:=phaseSpliceOldCfg 14 seed9
    let span:=6*m-used
    let sPaid:=(span+1)+(m+2)+used
    let S:=W+Int.ofNat (7*m+1)
    let fPaid:=(1+6*m+1)+((S+Int.ofNat (used-1)-(W+Int.ofNat (6*m))).toNat+1+(6*m+1))+(6*m+1)+(7*m+1)
    let paid:=sPaid+fPaid
    let R:=run T seed
    let y:=R paid
    TexOriginalMeasuredWriteBank T seed paid y ownsA ownsB ∧ y.state=22 ∧ y.headA=Aj ∧ y.headB=W+Int.ofNat (6*m) ∧
    (∀ i≤6*m,texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (y.tapeB (W+Int.ofNat i))) lane=
      if i≤span then texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (c.tapeB (W+Int.ofNat (used+i)))) lane
      else ((texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (c.tapeB (S+Int.ofNat (i-(span+1))))) lane).1,false)) ∧
    (∀ j≠lane,∀ z,texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)) j=
      texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)) j) ∧
    (∀ z,stationarySlotPayload (texEpochRecordGuidePos hg) (y.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z)) ∧
    (∀ z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z))) ∧
    (∀ z,z<W∨W+Int.ofNat (6*m)<z→y.tapeB z=c.tapeB z) ∧
    (∀ i<m,y.tapeA (Aj+Int.ofNat i)=c.tapeA (Aj+Int.ofNat i)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) ∧
    (∀ z,texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (y.tapeA z))=
      texPreparedChildRawA hA hp (stationarySlotOld (by decide : 0<2) (c.tapeA z))) ∧
    paid≤34*m+9 := by
  intro wall suffix stageCross stageSeek erase stageReturn windowReturn prepare deposit write final T seed9 seed span sPaid S fPaid paid R y
  have castAdd (u v : Nat) : Int.ofNat (u+v)=Int.ofNat u+Int.ofNat v := rfl
  have ownSpan (i : Nat) (hi : i≤8*m) : ownsB (W+Int.ofNat i) := by
    apply bLease
    · change W≤W+(i:Int)
      omega
    · change W+(i:Int)≤W+((8*m:Nat):Int)
      omega
  have wallLower : W≤W+Int.ofNat (6*m) := by
    change W≤W+((6*m:Nat):Int)
    omega
  have sWall(i : Nat) (hi : i≤span) : wall (c.tapeB (c.headB+Int.ofNat i))=decide (i=span) := by
    rw [atRetained,Int.add_assoc,←castAdd]
    have lower : W≤W+Int.ofNat (used+i) := by
      change W≤W+((used+i:Nat):Int)
      omega
    have upper : W+Int.ofNat (used+i)≤W+Int.ofNat (8*m) := by
      change W+((used+i:Nat):Int)≤W+((8*m:Nat):Int)
      dsimp [span] at hi
      omega
    exact (wallChart _ lower upper).trans (decide_eq_decide.mpr (by dsimp [span] at *; omega))
  let stageWrites:=fun z=>∃ i≤6*m,z=Aj+Int.ofNat (m+i)
  have lease (i : Nat) (hi : i≤6*m) : ownsA (c.headA+Int.ofNat i) ∧ stageWrites (c.headA+Int.ofNat i) := by
    rw [atNear,Int.add_assoc,←castAdd]
    exact ⟨aLease _ (by omega),⟨i,hi,rfl⟩⟩
  obtain ⟨sEarly,sMode,sA,sB,sTape,sData,sCap,sKeep,sOther,sOff,sVisit,sBoth⟩:=
    texOriginalActualShiftStageSuffixMeasured hp hd hh hr hg E lane wall c entry W m used mp fit atRetained cap sWall savedLeft
      ownsA ownsB stageWrites lease ownSpan
  let st:=run suffix seed9 sPaid
  have stA:st.headA=Aj+Int.ofNat (7*m) := by
    rw [sA,atNear]
    change Aj+(m:Int)+((6*m:Nat):Int)=Aj+((7*m:Nat):Int)
    omega
  have stB:st.headB=S+Int.ofNat (used-1):=sB
  let x:=phaseSpliceView (0:Fin 2) st
  have xB : x.headB=S+Int.ofNat (used-1) := stB
  have xRawB : x.tapeB=c.tapeB := sTape
  have xLow : ∀ i≤7*m,slotLow (x.tapeA (Aj+Int.ofNat i))=decide (i=0) :=
    fun i hi=>(lowProtected _ _ (sKeep _)).trans (lowChart i hi)
  have xCap : ∀ i≤6*m,texEpochSlotOneWindowCap (x.tapeA (Aj+Int.ofNat (m+i)))=decide (i=0∨i=6*m) := by
    intro i hi; rw [castAdd,←Int.add_assoc,←atNear]; exact sCap i hi
  have range : W+Int.ofNat (6*m)≤x.headB∧x.headB≤W+Int.ofNat (8*m) := by
    change W+Int.ofNat (6*m)≤st.headB∧st.headB≤W+Int.ofNat (8*m)
    rw [stB]; dsimp [S]
    have a:used-1≤m-1:=Nat.sub_le_sub_right fit 1
    change W+((6*m:Nat):Int)≤W+((7*m+1:Nat):Int)+((used-1:Nat):Int) ∧
      W+((7*m+1:Nat):Int)+((used-1:Nat):Int)≤W+((8*m:Nat):Int)
    omega
  obtain ⟨fEarly,fMode,fA,fB,fData,fOther,fGuide,fControl,fOffB,fRawA,fOffA,fVisit,fBound⟩:=
    texOriginalActualShiftDepositsAndReanchors D hg hp hd hh hr E lane slotLow lowFactor x rfl Aj W m mp stA xCap xLow range
      (fun z lo hi=>by change texEpochLaneGuideRead D hg (st.tapeB z) _=_; rw [sTape]; exact wallChart z (wallLower.trans lo) (hi.trans range.2))
      (fun z lo hi=>by change texEpochRecordLeftRead hg (st.tapeB z)=_; rw [sTape]; exact leftChart z lo hi)
      ownsA ownsB writesA writesB aLease (fun z lo hi=>bLease z lo (hi.trans range.2))
      (by simpa only [Nat.add_zero] using stageGrant 0 (Nat.zero_le _))
      (fun i hi=>⟨ownSpan i (by omega),wGrant i hi⟩)
  rw [xB] at fEarly fMode fA fB fData fOther fGuide fControl fOffB fRawA fOffA fVisit fBound
  let fs:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 4 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 x))))
  have sameSeed : fs=phaseSpliceView (0:Fin 14) st:=rfl
  have hit:st.state=4∨st.state=8:=by rw [sMode]; split <;> simp
  have join:=texOriginalActualFitStickySpliceAtFirst suffix final (4:Fin 9) (8:Fin 9) (0:Fin 14) (0:Fin 14) seed9 sPaid hit sBoth
  have route : phaseSpliceView (if st.state=4 then (0:Fin 14) else 0) st=fs:=by rw [ite_self,sameSeed]
  have beforeRun (t : Nat) (ht : t≤sPaid) : R t=phaseSpliceOldCfg 14 (run suffix seed9 t) := join.1 t ht
  have afterRun (i : Nat) : R (sPaid+(i+1))=phaseSpliceNewCfg 9 (run final fs (i+1)) := by
    have h:=join.2 i
    rw [route] at h
    exact h
  let out:=run final fs fPaid
  have fClock:0<fPaid:=by dsimp [fPaid]; omega
  have actual : y=phaseSpliceNewCfg 9 out:=by
    have h:=join.2 (fPaid-1)
    rw [show fPaid-1+1=fPaid by omega,route] at h
    exact h
  have fMode' : out.state=13 := fMode
  have terminal:y.state=22:=by
    rw [actual]
    change phaseSpliceNewMode 9 out.state=22
    exact congrArg (phaseSpliceNewMode 9) fMode'
  have visits : ∀ t≤paid,ownsA (R t).headA∧ownsB (R t).headB := by
    intro t ht
    by_cases before:t≤sPaid
    · rw [beforeRun t before]; exact sVisit t before
    · have time:t=sPaid+(t-sPaid-1+1):=by omega
      rw [time,afterRun _]
      exact fVisit _ (by dsimp [paid] at ht; omega)
  refine ⟨⟨?_,rfl,visits⟩,terminal,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change ∀ t<paid,(R t).state≠y.state
    rw [terminal]
    intro t ht bad
    by_cases before:t≤sPaid
    · rw [beforeRun t before] at bad
      have v:=congrArg Fin.val bad
      change (run suffix seed9 t).state.val=22 at v
      have h:=(run suffix seed9 t).state.isLt; omega
    · have time:t=sPaid+(t-sPaid-1+1):=by omega
      rw [time,afterRun _] at bad
      have v:=congrArg Fin.val bad
      change 9+(run final fs (t-sPaid-1+1)).state.val=22 at v
      have typed : 9+(run final fs (t-sPaid-1+1)).state.val=9+13 := v
      have badMode : (run final fs (t-sPaid-1+1)).state=13 := Fin.ext (Nat.add_left_cancel typed)
      exact fEarly _ (by dsimp [paid] at ht; omega) badMode
  · rw [actual]; exact fA
  · rw [actual]; exact fB
  · intro i hi
    rw [actual]
    have h:=fData i hi
    refine h.trans ?_
    have d:=sData i hi
    rw [atNear,atRetained] at d
    have aAddr : Aj+Int.ofNat m+Int.ofNat i=Aj+Int.ofNat (m+i) := by
      rw [Int.add_assoc,←castAdd]
    have bAddr : W+Int.ofNat used+Int.ofNat i=W+Int.ofNat (used+i) := by
      rw [Int.add_assoc,←castAdd]
    rw [aAddr,bAddr] at d
    exact d
  · intro j hj z; rw [actual]; exact (fOther j hj z).trans (by rw [xRawB])
  · intro z; rw [actual]; exact (fGuide z).trans (congrArg (stationarySlotPayload (texEpochRecordGuidePos hg)) (congrFun sTape z))
  · intro z; rw [actual]; exact (fControl z).trans (by rw [xRawB])
  · intro z away; rw [actual]; exact (fOffB z away).trans (congrFun sTape z)
  · intro i hi; rw [actual]
    exact (fOffA _ (by change Aj+(i:Int)≠Aj+(m:Int); omega)).trans
      (sOff _ (by rintro ⟨l,_,eq⟩; change Aj+(i:Int)=Aj+((m+l:Nat):Int) at eq; omega))
  · intro j hj z; rw [actual]
    exact (texOriginalActualStageDatumFromOldA hp E j _ _ (fRawA z)).trans (sOther j hj z)
  · intro v; rw [actual]
    exact (congrArg (texPreparedChildRawA hA hp) (fRawA v)).trans
      (texActualShiftPreparedRawProtectedMaterial hA hp _ _ (sKeep v))
  · change fPaid≤27*m+6 at fBound
    dsimp [paid,sPaid,span]
    omega

end TwoTapes.Physical.Preparation

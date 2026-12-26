module
public import WindowTexOriginalActualMovingFindsSiblingHeader
public import WindowTexActualMovingReinstallHeaderBranchMaterial
public import WindowTexOriginalActualMovingReturnCodeAuthor
public import WindowTexOriginalMeasuredWriteBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual local W-high to child record start, on the real
current carrier. Seek the authentic caller edge, write code2,
then reinstall the already-author-authenticated local child
header. Both positive/zero terminals are physical, never
chosen by an external numerical length. -/
theorem texActualMovingHeaderAndCodeCallerRawBodyMaterial {p a b k r : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r)
    (guide : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) → Bool)
    (c : Configuration 2 a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (entry : c.state=0)
    (W Bc : Int) (m n e : Nat) (atWall : c.headB=W+Int.ofNat (6*m))
    (layout : Bc=W+Int.ofNat ((n+2)*m)) (room : c.headB≤Bc-1)
    (guideChart : ∀ z,c.headB≤z → z≤Bc-1 → guide (c.tapeB z)=decide (z=Bc-1))
    (header : let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
      (∀ i<e,let w:=c.tapeB (Bc+Int.ofNat i);
        H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
      (e=0 → H.token (c.tapeB Bc)=false))
    (ownsA ownsB writesB : Int → Prop) (park : ownsA c.headA)
    (corridor : ∀ z,c.headB≤z → z≤Bc → ownsB z) (codeGrant : writesB (Bc-1))
    (headerLease : ∀ i≤e,ownsB (Bc+Int.ofNat i)) (headerGrant : ∀ i<max e 1,writesB (Bc+Int.ofNat i)) :
    let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
    let seek:=phaseSpliceTable (texOriginalActualShiftChildRightSeek (a:=a) guide)
      (texOriginalActualMovingCrossToChild (a:=a) (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (1:Fin 2) (0:Fin 2)
    let code:=texOriginalActualMovingReturnCodeTable (a:=a) hr D hg
    let reheader:=texActualMovingReinstallHeaderBranchTableMaterial (a:=a) hd hr D hg
    let first:=phaseSpliceTable seek code (phaseSpliceNewMode 2 (1:Fin 2)) (0:Fin 3)
    let T:=phaseSpliceTable first reheader (phaseSpliceNewMode 4 (2:Fin 3)) (0:Fin 3)
    let d:=((Bc-1)-c.headB).toNat+1+1
    let paid:=d+2+max e 1
    let R:=run T (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c)))
    let y:=R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 7 (1:Fin 3) ∧ (R t).state≠phaseSpliceNewMode 7 (2:Fin 3)) ∧
    y.state=phaseSpliceNewMode 7 (if e=0 then 2 else 1:Fin 3) ∧ y.headA=c.headA ∧ y.headB=Bc+Int.ofNat e ∧ y.tapeA=c.tapeA ∧
    unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (Bc-1)))=(2:Fin 4) ∧
    (∀ j,texEpochLaneGuideRead D hg (y.tapeB (Bc-1)) j=false) ∧
    (∀ i<e,let w:=y.tapeB (Bc+Int.ofNat i); H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
    (e=0 → H.token (y.tapeB Bc)=false) ∧
    (∀ i<max e 1,∀ j,texEpochLaneGuideRead D hg (y.tapeB (Bc+Int.ofNat i)) j=false) ∧
    (∀ z,z<Bc-1 → y.tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    d≤(n+2)*m+2 ∧
    unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (Bc-1)))=
      unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bc-1))) :=by
  intro H seek code reheader first T d paid R y
  obtain ⟨seekRun,seekCap⟩:=texOriginalActualMovingFindsSiblingHeader guide c entry W Bc m n atWall layout room guideChart ownsA ownsB park corridor
  let x : Configuration 4 a _:=⟨phaseSpliceNewMode 2 (1:Fin 2),c.tapeA,c.tapeB,c.headA,Bc⟩
  have seekMeasured : TexOriginalMeasuredWriteBank seek (phaseSpliceOldCfg 2 c) d x ownsA ownsB :=
    ⟨seekRun.1,seekRun.2.1,seekRun.2.2⟩
  let z:=phaseSpliceView (0:Fin 3) x
  obtain ⟨codeEarly,codeMode,codeA,codeB,codeTA,codeOff,opcode,codeBody,codeZero,_,codeVisits,_⟩ :=
    texOriginalActualMovingReturnCodeAuthorMeasured hr D hg z rfl Bc rfl ownsA ownsB writesB park
      (corridor Bc (by omega) le_rfl) (corridor (Bc-1) room (by omega)) codeGrant
  let codeStop:=run code z 2
  have codeMeasured : TexOriginalMeasuredWriteBank code z 2 codeStop ownsA ownsB := by
    refine ⟨?_,rfl,codeVisits⟩
    rw [show codeStop.state=2 from codeMode]
    exact codeEarly
  have firstRun:=texOriginalMeasuredWriteBankAppend seek code (phaseSpliceOldCfg 2 c) x (0:Fin 3) codeStop d 2 (by decide)
    ownsA ownsB seekMeasured codeMeasured
  let oldStop:=phaseSpliceNewCfg 4 codeStop
  let inlet:=phaseSpliceView (0:Fin 3) oldStop
  have hChart : (∀ i<e,let w:=inlet.tapeB (Bc+Int.ofNat i)
      H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
      (e=0 → H.token (inlet.tapeB Bc)=false) := by
    refine ⟨?_,?_⟩
    · intro i hi
      have away:Bc+Int.ofNat i≠Bc-1:=by
        have nn:0≤Int.ofNat i:=Int.natCast_nonneg i
        omega
      have eq:inlet.tapeB (Bc+Int.ofNat i)=c.tapeB (Bc+Int.ofNat i):=codeOff _ away
      change H.token (inlet.tapeB (Bc+Int.ofNat i))=true ∧
        H.first (inlet.tapeB (Bc+Int.ofNat i))=decide (i=0) ∧
        H.last (inlet.tapeB (Bc+Int.ofNat i))=decide (i+1=e)
      rw [eq]
      exact header.1 i hi
    · intro ez
      change H.token (codeStop.tapeB Bc)=false
      rw [codeOff _ (by omega)]; exact header.2 ez
  obtain ⟨headEarly,headMode,headA,headB,headTA,headerNow,zeroNow,_,guidesNow,_,headOff,headVisits⟩ :=
    texActualMovingReinstallHeaderBranchMeasuredMaterial hd hr D hg inlet rfl Bc e codeB hChart ownsA ownsB writesB
      (by change ownsA codeStop.headA; rw [codeA]; exact park) headerLease headerGrant
  let headStop:=run reheader inlet (max e 1)
  have headerMeasured : TexOriginalMeasuredWriteBank reheader inlet (max e 1) headStop ownsA ownsB := by
    refine ⟨?_,rfl,headVisits⟩
    rw [show headStop.state=(if e=0 then 2 else 1) from headMode]
    intro t ht; rw [headEarly t ht]
    by_cases ez:e=0 <;> simp [ez]
  have joined:=texOriginalMeasuredWriteBankAppend first reheader (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c))
    oldStop (0:Fin 3) headStop (d+2) (max e 1) (by omega) ownsA ownsB firstRun headerMeasured
  have gate : oldStop.state=phaseSpliceNewMode 4 (2:Fin 3) := congrArg (phaseSpliceNewMode 4) codeMode
  rw [gate] at joined
  have endExact : y=phaseSpliceNewCfg 7 headStop := joined.atStop
  obtain ⟨pre,post⟩ := runPhaseSpliceAtFirst first reheader (phaseSpliceNewMode 4 (2:Fin 3)) (0:Fin 3)
    (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c)) (d+2)
    ((congrArg Configuration.state firstRun.atStop).trans gate)
    (by rw [←gate]; exact firstRun.first)
  have headerPrefix (t : Nat) (ht : t<paid) : (R t).state≠phaseSpliceNewMode 7 (1:Fin 3) ∧ (R t).state≠phaseSpliceNewMode 7 (2:Fin 3) := by
    by_cases before : t≤d+2
    · have earlier:R t=phaseSpliceOldCfg 3 (run first (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c)) t):=pre t before
      rw [earlier]
      constructor <;> intro eq <;>
        have v := congrArg Fin.val eq <;>
        have lim := (run first (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c)) t).state.isLt <;>
        dsimp [phaseSpliceOldCfg,phaseSpliceOldMode,phaseSpliceNewMode] at v <;> omega
    · let i:=t-(d+2)
      have il : i<max e 1 := by dsimp [i,paid] at *; omega
      have firstEnd:run first (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 2 c)) (d+2)=oldStop:=firstRun.atStop
      have h:=post (i-1)
      rw [firstEnd,show i-1+1=i by omega] at h
      have after:R (d+2+i)=phaseSpliceNewCfg 7 (run reheader inlet i):=h
      rw [show t=d+2+i by dsimp [i]; omega,after]
      change (phaseSpliceNewCfg 7 (run reheader inlet i)).state≠_ ∧ _
      rw [show (phaseSpliceNewCfg 7 (run reheader inlet i)).state=phaseSpliceNewMode 7 0 from congrArg (phaseSpliceNewMode 7) (headEarly i il)]
      constructor <;> intro eq <;> have v:=congrArg Fin.val eq <;> dsimp [phaseSpliceNewMode] at v <;> omega
  have codeAway (i : Nat) (hi : i<max e 1) : Bc-1≠Bc+Int.ofNat i := by have nn:0≤Int.ofNat i:=Int.natCast_nonneg i; omega
  have callerEq : headStop.tapeB (Bc-1)=codeStop.tapeB (Bc-1) := headOff _ codeAway
  refine ⟨headerPrefix,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,joined.visits,seekCap,?_⟩
  · rw [endExact]; exact congrArg (phaseSpliceNewMode 7) headMode
  · rw [endExact]; exact headA.trans codeA
  · rw [endExact]; exact headB
  · rw [endExact]; exact headTA.trans codeTA
  · rw [endExact]
    change unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) (headStop.tapeB (Bc-1)))=_
    rw [callerEq]
    exact opcode
  · intro j; rw [endExact]
    change texEpochLaneGuideRead D hg (headStop.tapeB (Bc-1)) j=false
    rw [callerEq]
    exact codeZero j
  · intro i hi; rw [endExact]; exact headerNow i hi
  · intro ez; rw [endExact]; exact zeroNow ez
  · intro i hi j; rw [endExact]; exact guidesNow i hi j
  · intro z hz; rw [endExact]
    have h : ∀ i<max e 1,z≠Bc+Int.ofNat i := by intro i hi eq; have nn:0≤Int.ofNat i:=Int.natCast_nonneg i; omega
    exact (headOff z h).trans (codeOff z (by omega))
  · rw [endExact]
    change unitRulerOld hr (stationarySlotOld (texEpochRecordGuidePos hg) (headStop.tapeB (Bc-1)))=_
    rw [callerEq]
    exact codeBody

end TwoTapes.Physical.Preparation

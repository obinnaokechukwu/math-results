module
public import WindowTexActualMovingHeaderLetterPreservedMaterial
public import WindowTexActualMovingReadbackAfterHeaderTableMaterial
public import WindowTexActualMovingReturnedReadbackMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingHeaderReadbackLocalFieldsMaterial {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (c : Configuration 3 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) (entry : c.state=0)
    (Bc : Int) (e m : Nat) (atBc : c.headB=Bc)
    (header : let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
      (∀ i<e,let w:=c.tapeB (Bc+Int.ofNat i);
        H.token w=true ∧ H.first w=decide (i=0) ∧ H.last w=decide (i+1=e)) ∧
      (e=0 → H.token (c.tapeB Bc)=false))
    (cap : ∀ i≤4*m,stationarySlotPayload (by decide : 0<2) (c.tapeA (c.headA+Int.ofNat i))=
      (if i=4*m then (1:Fin 2) else 0))
    (ownsA ownsB writesA writesB : Int → Prop) (park : ownsA c.headA)
    (headerLease : ∀ i≤e,ownsB (Bc+Int.ofNat i)) (headerGrant : ∀ i<max e 1,writesB (Bc+Int.ofNat i))
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i) ∧ writesA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤4*m,ownsB (Bc+Int.ofNat e+Int.ofNat i)) :
    let head:=texActualMovingReinstallHeaderBranchTableMaterial (a:=TexActualSuccessShiftA p a) hd hr D hg
    let d:=max e 1
    let x:=phaseSpliceView (0:Fin 2) (run head c d)
    let copy:=texActualMovingReturnedReadbackTableMaterial (a:=a) hp hd hh hr hg D
    let n:=4*m+1
    let y:=run copy x n
    y.state=1 ∧ y.headA=c.headA+Int.ofNat (4*m) ∧ y.headB=Bc+Int.ofNat e+Int.ofNat (4*m) ∧
    (∀ i≤4*m,∀ j,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) j=
      texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bc+Int.ofNat e+Int.ofNat i))) j) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ z,(∀ i≤4*m,z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧
    (∀ z,z<Bc → y.tapeB z=c.tapeB z) ∧
    (∀ z,Bc≤z → z≤Bc+Int.ofNat e+Int.ofNat (4*m)→∀ j,texEpochLaneGuideRead D hg (y.tapeB z) j=false) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,texActualMovingHeaderLetterMaterial hd hr hg (y.tapeB z)=texActualMovingHeaderLetterMaterial hd hr hg (c.tapeB z)) := by
  intro head d x copy n y
  obtain ⟨_,_,headA,headB,headTape,_,_,_,headZero,headLeft,headOff,_⟩ :=
    texActualMovingReinstallHeaderBranchMeasuredMaterial hd hr D hg c entry Bc e atBc header ownsA ownsB writesB park headerLease headerGrant
  have xA : x.headA=c.headA := headA
  have xB : x.headB=Bc+Int.ofNat e := headB
  have xTape : x.tapeA=c.tapeA := headTape
  have capNow (i : Nat) (hi : i≤4*m) : stationarySlotPayload (by decide : 0<2) (x.tapeA (x.headA+Int.ofNat i))=
      if i=4*m then (1:Fin 2) else 0 := by rw [xA,xTape]; exact cap i hi
  obtain ⟨_,readMode,readA,readB,readData,readKeep,readOff,readRaw,readZero,readLeft,readOutside,_,_⟩ :=
    texActualMovingReturnedReadbackMeasuredMaterial hp hd hh hr hg D E x rfl m capNow ownsA ownsB writesA
      (fun i hi=>by rw [xA]; exact leaseA i hi) (fun i hi=>by rw [xB]; exact leaseB i hi)
  refine ⟨readMode,readA.trans (congrArg (fun z=>z+Int.ofNat (4*m)) xA),
    readB.trans (congrArg (fun z=>z+Int.ofNat (4*m)) xB),?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi j
    rw [←xA]
    have h:=readData i hi j
    rw [xB] at h
    exact h.trans ((texOriginalActualMovingHeaderEveryPrefixKeepsBody hp hd hh hr D hg E c d (Bc+Int.ofNat e+Int.ofNat i)).1 j)
  · intro z
    have exactWord : texEpochIncomingSlotProtected hp (x.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z) :=
      congrArg (texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp) (congrFun xTape z)
    exact (readKeep z).trans exactWord
  · intro z away
    exact (readOff z (fun i hi=>by rw [xA]; exact away i hi)).trans (congrFun xTape z)
  · intro z lo
    have off : ∀ i<n,z≠x.headB+Int.ofNat i := by
      intro i hi eq
      rw [xB] at eq
      have ee : 0≤Int.ofNat e := Int.natCast_nonneg _
      have ii : 0≤Int.ofNat i := Int.natCast_nonneg _
      omega
    have h:=readOutside n le_rfl z off
    exact h.trans (headOff z (fun i hi eq=>by have nn:0≤Int.ofNat i:=Int.natCast_nonneg i; omega))
  · intro z lo hi j
    by_cases inHead : z<Bc+Int.ofNat e
    · let i:=(z-Bc).toNat
      have cast : Int.ofNat i=z-Bc := Int.toNat_of_nonneg (by omega)
      have lim : i<e := Int.ofNat_lt.mp (show Int.ofNat i<Int.ofNat e by rw [cast]; omega)
      have pose : z=Bc+Int.ofNat i := by omega
      have off : ∀ l<n,z≠x.headB+Int.ofNat l := by
        intro l hl eq
        rw [xB] at eq
        have nn:0≤Int.ofNat l:=Int.natCast_nonneg _
        omega
      have h : y.tapeB z=x.tapeB z := readOutside n le_rfl z off
      rw [h,pose]
      exact headZero i (lim.trans_le (Nat.le_max_left e 1)) j
    · let i:=(z-(Bc+Int.ofNat e)).toNat
      have cast : Int.ofNat i=z-(Bc+Int.ofNat e) := Int.toNat_of_nonneg (by omega)
      have lim : i≤4*m := Int.ofNat_le.mp (show Int.ofNat i≤Int.ofNat (4*m) by rw [cast]; omega)
      have pose : z=x.headB+Int.ofNat i := by rw [xB]; omega
      rw [pose]
      exact readZero i lim j
  · intro z
    exact (readLeft n le_rfl z).trans (headLeft z)
  · intro z
    have held: stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB z)=
        stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z) := readRaw n le_rfl z
    have same : texActualMovingHeaderLetterMaterial hd hr hg (y.tapeB z)=
        texActualMovingHeaderLetterMaterial hd hr hg (x.tapeB z) := by
      unfold texActualMovingHeaderLetterMaterial
      rw [texActualLateMovingFullHeaderLetterMaterial,texActualLateMovingFullHeaderLetterMaterial,held]
    exact same.trans (texActualMovingHeaderEveryPrefixKeepsLetterMaterial hd hr D hg c d z)

end TwoTapes.Physical.Preparation

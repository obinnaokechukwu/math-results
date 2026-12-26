module
public import WindowTexActualMovingWholeChildPutMaterial
import Lean.Elab.Tactic.Omega
public import WindowTexOriginalActualMovingDepositRewindsRecord
public import WindowTexOriginalMeasuredWriteBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact actual 4m+1 physical child record deposit. The finite
control is stopped by the real active slot cap, not numerical
m; all columns, record guides and raw exterior are certified. -/
theorem texOriginalActualMovingWholeChildDeposit {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (m : Nat)
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=4*m))
    (low : ∀ i≤4*m,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesB : Int → Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤4*m,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let T:=texOriginalActualMovingWholeChildDepositTable hp hd hh hr hg D E slotLow
    let R:=run T c
    let paid:=4*m+1
    let A:=fun i=>c.headA+Int.ofNat i
    let B:=fun i=>c.headB+Int.ofNat i
    let _write:=fun i=>texOriginalActualMovingWholeChildPut hp hd hh hr hg D E slotLow (c.tapeA (A i)) (c.tapeB (B i))
    let y:=R paid
    (∀ t<paid,(R t).state=0) ∧ y.state=1 ∧ y.headA=A (4*m) ∧ y.headB=B (4*m) ∧ y.tapeA=c.tapeA ∧
    (∀ i≤4*m,∀ j,texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (B i))) j=
      texEpochIncomingSlotDatum hp E (c.tapeA (A i)) j) ∧
    (∀ i≤4*m,texEpochRecordLeftRead hg (y.tapeB (B i))=decide (i=0)) ∧
    (∀ i≤4*m,∀ j,texEpochLaneGuideRead D hg (y.tapeB (B i)) j=false) ∧
    (∀ i≤4*m,stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (B i))))))=if i=4*m then (1:Fin 2) else 0) ∧
    (∀ i≤4*m,let raw:=stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (B i));
      let old:=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (B i));
      unitRulerBits raw=unitRulerBits old ∧ unitRulerBits (unitRulerOld hr raw)=unitRulerBits (unitRulerOld hr old) ∧
      unitRulerBits (unitRulerOld hh (unitRulerOld hr raw))=unitRulerBits (unitRulerOld hh (unitRulerOld hr old))) ∧
    (∀ t≤paid,∀ z,(∀ i<t,z≠B i) → (R t).tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro T R paid A B write y
  have echo {n : Nat} (f : Int → Fin n) (z : Int) : overwrite f z (f z)=f := by
    funext i; by_cases eq : i=z <;> simp [overwrite,eq]
  have all (t : Nat) (ht : t≤paid) :
      (R t).state=(if t=paid then 1 else 0) ∧ (R t).headA=A (min t (4*m)) ∧
      (R t).headB=B (min t (4*m)) ∧ (R t).tapeA=c.tapeA ∧
      (∀ i<t,(R t).tapeB (B i)=write i) ∧
      (∀ z,(∀ i<t,z≠B i) → (R t).tapeB z=c.tapeB z) := by
    induction t with
    | zero =>
      have no : (0:Nat)≠paid := by dsimp [paid]; omega
      refine ⟨?_,?_,?_,rfl,?_,fun _ _=>rfl⟩
      · rw [ite_eq_right no]
        change c.state=0
        exact entry
      · change c.headA=c.headA+0
        rw [Int.add_zero]
      · change c.headB=c.headB+0
        rw [Int.add_zero]
      · intro i bad; omega
    | succ t ih =>
      have lt : t<paid := by omega
      have capT : t≤4*m := by dsimp [paid] at lt; omega
      obtain ⟨mode,a,b,ta,copied,outside⟩ := ih lt.le
      rw [ite_eq_right (Nat.ne_of_lt lt)] at mode
      rw [Nat.min_eq_left capT] at a b
      have old : (R t).tapeB (B t)=c.tapeB (B t) :=
        outside _ (fun i hi eq=>by dsimp [B] at eq; omega)
      have row : T (R t).state ((R t).tapeA (R t).headA) ((R t).tapeB (R t).headB)=
          ⟨if t+1=paid then 1 else 0,c.tapeA (A t),write t,
            if t+1=paid then .stay else .right,if t+1=paid then .stay else .right⟩ := by
        rw [mode,a,b,ta,old]
        have endEq : (t=4*m)↔t+1=paid := by dsimp [paid]; omega
        have marker:texEpochSlotOneWindowCap (c.tapeA (A t))=decide (t+1=paid):=
          (cap t capT).trans (decide_eq_decide.mpr endEq)
        unfold T texOriginalActualMovingWholeChildDepositTable
        rw [ite_eq_left rfl]
        dsimp only
        rw [marker]
        simp only [decide_eq_true_eq]
        rfl
      have next : R (t+1)=⟨if t+1=paid then 1 else 0,c.tapeA,overwrite (R t).tapeB (B t) (write t),
          A (min (t+1) (4*m)),B (min (t+1) (4*m))⟩ := by
        change step T (R t)=_
        unfold step
        dsimp only
        rw [row,a,b,ta,echo]
        by_cases last : t+1=paid
        · have e : t=4*m := by dsimp [paid] at last; omega
          rw [ite_eq_left last,ite_eq_left last,e,Nat.min_eq_right (by omega)]
          simp [Motion.delta]
        · have le : t+1≤4*m := by dsimp [paid] at *; omega
          rw [ite_eq_right last,ite_eq_right last,Nat.min_eq_left le]
          simp [A,B,Motion.delta,Int.add_assoc]
      rw [next]
      refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
      · intro i hi
        by_cases here : i=t
        · subst i; exact ite_eq_left rfl
        · have ne : B i≠B t := by intro eq; dsimp [B] at eq; omega
          change overwrite (R t).tapeB (B t) (write t) (B i)=write i
          rw [overwrite,ite_eq_right ne]; exact copied i (by omega)
      · intro z away
        change overwrite (R t).tapeB (B t) (write t) z=c.tapeB z
        rw [overwrite,ite_eq_right (away t (Nat.lt_succ_self _))]
        exact outside z (fun i hi=>away i (by omega))
  have stop := all paid le_rfl
  have word (i : Nat) (hi : i≤4*m) : y.tapeB (B i)=write i := stop.2.2.2.2.1 i (by dsimp [paid]; omega)
  have field (i : Nat) := texOriginalActualMovingWholeChildPutFields hp hd hh hr hg D E slotLow (c.tapeA (A i)) (c.tapeB (B i))
  refine ⟨?_,?_,?_,?_,stop.2.2.2.1,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht; exact (all t ht.le).1.trans (ite_eq_right (Nat.ne_of_lt ht))
  · exact stop.1.trans (ite_eq_left rfl)
  · simpa only [Nat.min_eq_right (by dsimp [paid]; omega : 4*m≤paid)] using stop.2.1
  · simpa only [Nat.min_eq_right (by dsimp [paid]; omega : 4*m≤paid)] using stop.2.2.1
  · intro i hi j; rw [word i hi]; exact (field i).1 j
  · intro i hi; rw [word i hi]; exact (field i).2.1.trans (low i hi)
  · intro i hi j; rw [word i hi]; exact (field i).2.2.1 j
  · intro i hi; rw [word i hi,(field i).2.2.2.1,cap i hi]; by_cases e:i=4*m <;> simp [e]
  · intro i hi; rw [word i hi]; exact (field i).2.2.2.2
  · intro t ht; exact (all t ht).2.2.2.2.2
  · intro t ht
    have h:=all t ht
    rw [h.2.1,h.2.2.1]
    exact ⟨leaseA _ (Nat.min_le_right _ _),(leaseB _ (Nat.min_le_right _ _)).1⟩

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual whole child record deposit and genuine record rewind.
This is the exact common prefix of positive and zero entries.
The end is C, not an inferred Bc. -/
theorem texOriginalActualMovingChildDepositAndRecordReturn {p a b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (D : (Fin (k+1) → Bool)≃Fin r) (E : Fin p≃TexOriginalLogicalRecord k g)
    (slotLow : Fin (TexActualSuccessShiftA p a) → Bool)
    (c : Configuration 2 (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry : c.state=0) (m : Nat)
    (cap : ∀ i≤4*m,texEpochSlotOneWindowCap (c.tapeA (c.headA+Int.ofNat i))=decide (i=4*m))
    (low : ∀ i≤4*m,slotLow (c.tapeA (c.headA+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesB : Int → Prop)
    (leaseA : ∀ i≤4*m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤4*m,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let copy:=texOriginalActualMovingWholeChildDepositTable hp hd hh hr hg D E slotLow
    let A:=signedRulerDriveTable (b:=TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) slotLow .left .stay false
    let B:=taggedSeekTable .b .reverse (fun _ : Fin (TexActualSuccessShiftA p a)=>false) (texEpochRecordLeftRead hg)
    let rewind:=phaseSpliceTable A B (1:Fin 2) (0:Fin 2)
    let T:=phaseSpliceTable copy rewind (1:Fin 2) (0:Fin 4)
    let n:=4*m+1
    let x:=run copy c n
    let paid:=n+(n+n)
    let R:=run T (phaseSpliceOldCfg 4 c)
    let y:=R paid
    (∀ t<paid,(R t).state≠phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2))) ∧
    y=⟨phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2)),c.tapeA,x.tapeB,c.headA,c.headB⟩ ∧
    (∀ i≤4*m,∀ j,texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (c.headB+Int.ofNat i))) j=
      texEpochIncomingSlotDatum hp E (c.tapeA (c.headA+Int.ofNat i)) j) ∧
    (∀ i≤4*m,texEpochRecordLeftRead hg (y.tapeB (c.headB+Int.ofNat i))=decide (i=0)) ∧
    (∀ i≤4*m,∀ j,texEpochLaneGuideRead D hg (y.tapeB (c.headB+Int.ofNat i)) j=false) ∧
    (∀ i≤4*m,stationaryTaggedSlotLast (unitRulerOld hd (unitRulerOld hh (unitRulerOld hr
      (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (c.headB+Int.ofNat i))))))=if i=4*m then (1:Fin 2) else 0) ∧
    (∀ i≤4*m,let raw:=stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (c.headB+Int.ofNat i));
      let old:=stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (c.headB+Int.ofNat i));
      unitRulerBits raw=unitRulerBits old ∧ unitRulerBits (unitRulerOld hr raw)=unitRulerBits (unitRulerOld hr old) ∧
      unitRulerBits (unitRulerOld hh (unitRulerOld hr raw))=unitRulerBits (unitRulerOld hh (unitRulerOld hr old))) ∧
    (∀ z,(∀ i≤4*m,z≠c.headB+Int.ofNat i) → y.tapeB z=c.tapeB z) ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro copy A B rewind T n x paid R y
  obtain ⟨hFirst,hState,hA,hB,hTape,columns,record,guides,ends,fields,outside,visits⟩ :=
    texOriginalActualMovingWholeChildDeposit hp hd hh hr hg D E slotLow c entry m cap low ownsA ownsB writesB leaseA leaseB
  have first : TexOriginalMeasuredWriteBank copy c n x ownsA ownsB := by
    refine ⟨?_,rfl,visits⟩
    rw [show x.state=1 from hState]
    intro t ht; rw [hFirst t ht]; decide
  let inlet:=phaseSpliceView (0:Fin 2) x
  have slotNow (i : Nat) (hi : i≤4*m) : slotLow (inlet.tapeA (c.headA+Int.ofNat i))=decide (i=0) := by
    rw [show inlet.tapeA=c.tapeA from hTape]; exact low i hi
  have second := texOriginalActualMovingDepositRewindsRecord hg slotLow inlet rfl c.headA c.headB m hA hB slotNow record
    ownsA ownsB leaseA (fun i hi=>(leaseB i hi).1)
  let finish : Configuration 4 (TexActualSuccessShiftA p a) _ :=
    ⟨phaseSpliceNewMode 2 (1:Fin 2),x.tapeA,x.tapeB,c.headA,c.headB⟩
  have secondMeasured : TexOriginalMeasuredWriteBank rewind (phaseSpliceView (0:Fin 4) x) (n+n) finish ownsA ownsB :=
    ⟨second.1,second.2.1,second.2.2⟩
  have joined:=texOriginalMeasuredWriteBankAppend copy rewind c x (0:Fin 4) finish n (n+n) (by dsimp [n]; omega)
    ownsA ownsB first secondMeasured
  rw [show x.state=1 from hState] at joined
  have endExact : y=phaseSpliceNewCfg 2 finish := joined.atStop
  refine ⟨joined.first,?_,?_,?_,?_,?_,?_,?_,joined.visits⟩
  · rw [endExact]; exact congrArg (fun tape=> (⟨phaseSpliceNewMode 2 (phaseSpliceNewMode 2 (1:Fin 2)),tape,x.tapeB,c.headA,c.headB⟩ :
      Configuration 6 (TexActualSuccessShiftA p a) _)) hTape
  · intro i hi j; rw [endExact]; exact columns i hi j
  · intro i hi; rw [endExact]; exact record i hi
  · intro i hi j; rw [endExact]; exact guides i hi j
  · intro i hi; rw [endExact]; exact ends i hi
  · intro i hi; rw [endExact]; exact fields i hi
  · intro z away; rw [endExact]; exact outside n le_rfl z (fun i hi=>away i (by dsimp [n] at hi; omega))

end TwoTapes.Physical.Preparation

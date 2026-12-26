module
public import WindowTexParentFirstDirectReturnAuthor
public import WindowTexActualEpochLaneGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original caller's moving return instruction is literal
code 2. These are the same two paid physical strokes as the
native first-direct author, but the reserved distinct code and
actual external alignment-guide retirement are performed at
the actual caller cell. No change to the underlying header. -/
def texOriginalActualMovingReturnCodePut {b k r : Nat} (hb : 0<b)
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*UnitRulerB b)) :
    Fin (TexEpochRecordGuideSize r*UnitRulerB b) :=
  texEpochLaneGuidePutAll D hg
    (stationarySlotWord (stationarySlotPayload (texEpochRecordGuidePos hg) w)
      (texPutParentReturnCode hb (stationarySlotOld (texEpochRecordGuidePos hg) w) (2:Fin 4)))
    (fun _=>false)

theorem texOriginalActualMovingReturnCodeFields {b k r : Nat} (hb : 0<b)
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r)
    (w : Fin (TexEpochRecordGuideSize r*UnitRulerB b)) :
    let out:=texOriginalActualMovingReturnCodePut hb D hg w
    unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) out)=(2:Fin 4) ∧
    unitRulerOld hb (stationarySlotOld (texEpochRecordGuidePos hg) out)=
      unitRulerOld hb (stationarySlotOld (texEpochRecordGuidePos hg) w) ∧
    (∀ j,texEpochLaneGuideRead D hg out j=false) ∧
    texEpochRecordLeftRead hg out=texEpochRecordLeftRead hg w := by
  intro out
  let old:=stationarySlotOld (texEpochRecordGuidePos hg) w
  let updated:=texPutParentReturnCode hb old (2:Fin 4)
  let raw:=stationarySlotWord (stationarySlotPayload (texEpochRecordGuidePos hg) w) updated
  have fields:=texEpochLaneGuidePutAllFields D hg raw (fun _=>false)
  have read : stationarySlotOld (texEpochRecordGuidePos hg) out=updated :=
    fields.2.2.1.trans (stationarySlotOld_word _ _ _)
  have code:=texParentReturnCodeCodec hb old (2:Fin 4)
  refine ⟨?_,?_,fields.1,?_⟩
  · rw [read]; exact code.2
  · rw [read]; exact code.1
  · exact fields.2.1.trans (by unfold raw texEpochRecordLeftRead; rw [stationarySlotPayload_word])

def texOriginalActualMovingReturnCodeTable {a b k r : Nat} (hb : 0<b)
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r) :
    Table 3 a (TexEpochRecordGuideSize r*UnitRulerB b) := fun q x y=>
  if q=0 then ⟨1,x,y,.stay,.left⟩ else
  if q=1 then ⟨2,x,texOriginalActualMovingReturnCodePut hb D hg y,.stay,.right⟩ else
  ⟨q,x,y,.stay,.stay⟩

theorem texOriginalActualMovingReturnCodeAuthorMeasured {a b k r : Nat} (hb : 0<b)
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r)
    (c : Configuration 3 a (TexEpochRecordGuideSize r*UnitRulerB b)) (entry : c.state=0)
    (Bc : Int) (atChild : c.headB=Bc)
    (ownsA ownsB writeReturn : Int → Prop) (park : ownsA c.headA) (childOwn : ownsB Bc) (callerOwn : ownsB (Bc-1))
    (grant : writeReturn (Bc-1)) :
    let T:=texOriginalActualMovingReturnCodeTable (a:=a) hb D hg
    let R:=run T c
    let y:=R 2
    (∀ t<2,(R t).state≠(2:Fin 3)) ∧
    y.state=2 ∧ y.headA=c.headA ∧ y.headB=Bc ∧ y.tapeA=c.tapeA ∧
    (∀ z,z≠Bc-1 → y.tapeB z=c.tapeB z) ∧
    unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (Bc-1)))=(2:Fin 4) ∧
    unitRulerOld hb (stationarySlotOld (texEpochRecordGuidePos hg) (y.tapeB (Bc-1)))=
      unitRulerOld hb (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB (Bc-1))) ∧
    (∀ j,texEpochLaneGuideRead D hg (y.tapeB (Bc-1)) j=false) ∧
    (∀ z,texEpochRecordLeftRead hg (y.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ t≤2,ownsA (R t).headA ∧ ownsB (R t).headB) ∧ writeReturn (R 1).headB := by
  intro T R y
  have echo {n : Nat} (tape : Int → Fin n) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i; by_cases eq : i=z <;> simp [overwrite,eq]
  have first : R 1=⟨1,c.tapeA,c.tapeB,c.headA,Bc-1⟩ := by
    change step T c=_
    unfold step
    dsimp only
    have row : T c.state (c.tapeA c.headA) (c.tapeB c.headB)=⟨1,c.tapeA c.headA,c.tapeB c.headB,.stay,.left⟩ := by rw [entry]; rfl
    rw [row,echo,echo,atChild]
    simp only [Motion.delta,Int.add_zero]
    rw [show Bc+(-1)=Bc-1 by omega]
  let put:=texOriginalActualMovingReturnCodePut hb D hg (c.tapeB (Bc-1))
  have second : y=⟨2,c.tapeA,overwrite c.tapeB (Bc-1) put,c.headA,Bc⟩ := by
    change step T (R 1)=_
    rw [first]
    change (⟨2,overwrite c.tapeA c.headA (c.tapeA c.headA),overwrite c.tapeB (Bc-1) put,c.headA+0,Bc-1+1⟩ :
      Configuration 3 a (TexEpochRecordGuideSize r*UnitRulerB b))=_
    rw [echo,Int.add_zero,show Bc-1+1=Bc by omega]
  have fields:=texOriginalActualMovingReturnCodeFields hb D hg (c.tapeB (Bc-1))
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht; have h:t=0∨t=1 := by omega
    rcases h with h|h
    · subst t; change c.state≠2; rw [entry]; decide
    · subst t; rw [first]; change (1:Fin 3)≠2; decide
  · rw [second]
  · rw [second]
  · rw [second]
  · rw [second]
  · intro z away; rw [second]; exact ite_eq_right away
  · rw [second]; change unitRulerBits (stationarySlotOld (texEpochRecordGuidePos hg) (overwrite c.tapeB (Bc-1) put (Bc-1)))=_
    rw [overwrite,ite_eq_left rfl]; exact fields.1
  · rw [second]; change unitRulerOld hb (stationarySlotOld (texEpochRecordGuidePos hg) (overwrite c.tapeB (Bc-1) put (Bc-1)))=_
    rw [overwrite,ite_eq_left rfl]; exact fields.2.1
  · intro j; rw [second]; change texEpochLaneGuideRead D hg (overwrite c.tapeB (Bc-1) put (Bc-1)) j=false
    rw [overwrite,ite_eq_left rfl]; exact fields.2.2.1 j
  · intro z; rw [second]
    change texEpochRecordLeftRead hg (overwrite c.tapeB (Bc-1) put z)=texEpochRecordLeftRead hg (c.tapeB z)
    by_cases here : z=Bc-1
    · subst z; rw [overwrite,ite_eq_left rfl]; exact fields.2.2.2
    · rw [overwrite,ite_eq_right here]
  · intro t ht
    have h:t=0∨t=1∨t=2 := by omega
    rcases h with h|h|h
    · subst t; exact ⟨park,by change ownsB c.headB; rw [atChild]; exact childOwn⟩
    · subst t; rw [first]; exact ⟨park,callerOwn⟩
    · subst t; rw [show R 2=y from rfl,second]; exact ⟨park,childOwn⟩
  · rw [first]; exact grant

end TwoTapes.Physical.Preparation

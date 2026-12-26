module
public import WindowTexActualAllMovingWritebackTableMaterial
public import WindowTexOriginalActualEmittedRuntimeMeasured
public import WindowTexActualMovingStageObserversMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualMovingWritebackLanePaid (j m K L n:Nat) (A1 D0 W trail:Int)
    (reverse:Bool) (counts:Nat→Nat):Nat :=
  let S:=W+Int.ofNat (8*m+1+j)
  let C:=texOriginalActualEmittedCount counts n
  let edgeAt:=texWindowTemplateBAddress reverse trail C
  let readPaid:=m+m+(m+m)+(j+1)+1
  let prePaid:=(S-W).toNat+1+1+(4*L+1)+((trail-D0).toNat+1)+(1+K*m)
  let emitPaid:=n*(K*m+3)+1
  let aPaid:=(A1+Int.ofNat ((1+n)*(K*m))-A1).toNat+1+1+((W-(edgeAt+1)).toNat+1)
  let rPaid:=(6*m+1)+(6*m+1)+((6*m+1)+1+((D0+Int.ofNat (4*L)-edgeAt).toNat+1))+(6*m+1)
  let fPaid:=6*m+1+1+((W-(edgeAt+1)).toNat+1)
  readPaid+(prePaid+emitPaid+(1+aPaid+rPaid+(6*m+1+1)+fPaid+(6*m+1)))


/-- Exact physical all-moving writeback prefix, on the reached
same fixed controller image. Completed lanes have actual emitted/
retained fields, pending lanes untouched, raw exterior and protected
source fields survive. -/
def TexActualAllMovingWritebackPrefixMaterial {p a b k g r q : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (reverse : Fin k → Bool)
    (A1 D0 W : Int) (trail:Fin k → Int) (L K m n:Nat) (counts : Fin k → Nat → Nat)
    (c : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (j : Nat) (x : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) : Prop :=
  let word:=fun w j=>texActualDetectorRawBLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg) w) j
  let Emit:=fun (j:Fin k) (i t:Nat)=>texWindowTemplateBAddress (reverse j) (trail j) (texOriginalActualEmittedCount (counts j) i+t)
  let Remain:=fun (j:Fin k) (i:Nat)=>texWindowTemplateBAddress (reverse j) (texWindowTemplateBAddress (reverse j) (trail j) (texOriginalActualEmittedCount (counts j) n)) i
  x.state.val=0∧x.headA=A1∧x.headB=W+Int.ofNat (6*m)∧
    (∀lane:Fin k,lane.val<j → ∀i<n,∀t<counts lane i,word (x.tapeB (Emit lane i t)) lane=
      ((texEpochIncomingSlotDatum hp E (c.tapeA (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) lane).1,false))∧
    (∀lane:Fin k,lane.val<j → ∀i≤6*m,word (x.tapeB (Remain lane i)) lane=word (c.tapeB (W+Int.ofNat i)) lane)∧
    (∀lane:Fin k,j≤lane.val → ∀z,word (x.tapeB z) lane=word (c.tapeB z) lane)∧
    (∀z,z<D0∨D0+Int.ofNat (4*L)<z → x.tapeB z=c.tapeB z)∧
    (∀z,stationarySlotPayload (texEpochRecordGuidePos hg) (x.tapeB z)=stationarySlotPayload (texEpochRecordGuidePos hg) (c.tapeB z))∧
    (∀z,texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (x.tapeB z))=
      texEpochMirrorRawControl hp hd hh hr (stationarySlotOld (texEpochRecordGuidePos hg) (c.tapeB z)))∧
    (∀z,texEpochIncomingSlotProtected hp (x.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z))∧
    (∀z,(∀i≤6*m,z≠A1+Int.ofNat i) → x.tapeA z=c.tapeA z)

theorem texActualAllMovingWritebackPrefixInitialMaterial {p a b k g r q : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<r)
    (E : Fin p≃TexOriginalLogicalRecord k g) (reverse : Fin k → Bool)
    (A1 D0 W : Int) (trail:Fin k → Int) (L K m n:Nat) (counts : Fin k → Nat → Nat)
    (c : Configuration q (TexActualSuccessShiftA p a) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (entry:c.state.val=0) (atA:c.headA=A1) (atWall:c.headB=W+Int.ofNat (6*m)) :
    TexActualAllMovingWritebackPrefixMaterial hp hd hh hr hg E reverse A1 D0 W trail L K m n counts c 0 c := by
  exact ⟨entry,atA,atWall,fun _ bad=>False.elim (Nat.not_lt_zero _ bad),fun _ bad=>False.elim (Nat.not_lt_zero _ bad),
    fun _ _ _=>rfl,fun _ _=>rfl,fun _=>rfl,fun _=>rfl,fun _=>rfl,fun _ _=>rfl⟩

end TwoTapes.Physical.Preparation

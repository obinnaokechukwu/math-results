module
public import WindowTexOriginalActualMovingHeaderRowsKeep
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal observed child header letter, including token and both
end bits. This is read from the current raw physical header. -/
def texActualMovingHeaderLetterMaterial {p b r : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r) (w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) : Bool × Bool × Bool :=
  let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
  (H.token w,H.first w,H.last w)

theorem texActualMovingHeaderEveryPrefixKeepsLetterMaterial {a p b k r : Nat}
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (D : (Fin (k+1) → Bool)≃Fin r) (hg : 0<r)
    (c : Configuration 3 a (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b)) :
    let T:=texActualMovingReinstallHeaderBranchTableMaterial (a:=a) hd hr D hg
    ∀ t z,texActualMovingHeaderLetterMaterial hd hr hg ((run T c t).tapeB z)=
      texActualMovingHeaderLetterMaterial hd hr hg (c.tapeB z) := by
  intro T t
  induction t with
  | zero => intro z; rfl
  | succ t ih =>
    intro z
    let x:=run T c t
    let row:=T x.state (x.tapeA x.headA) (x.tapeB x.headB)
    have letter : texActualMovingHeaderLetterMaterial hd hr hg row.writeB=
        texActualMovingHeaderLetterMaterial hd hr hg (x.tapeB x.headB) := by
      let H:=texActualLateMovingFullHeaderWriterMaterial hd hr (texEpochRecordGuidePos hg)
      let w:=x.tapeB x.headB
      by_cases active:x.state=0
      · have actual : row.writeB=texEpochLaneGuidePutAll D hg (if H.token w then H.put w (H.first w) (H.last w) else w) (fun _=>false) := by
          unfold row T texActualMovingReinstallHeaderBranchTableMaterial
          rw [ite_eq_left active]
          by_cases token:H.token w=true <;> simp [H,w,token]
        rw [actual]
        exact (texOriginalActualMovingReinstallHeaderLetter hd hr D hg w).1
      · have actual : row.writeB=w := by unfold row T texActualMovingReinstallHeaderBranchTableMaterial; simp [active,w]
        rw [actual]
    change texActualMovingHeaderLetterMaterial hd hr hg (overwrite x.tapeB x.headB row.writeB z)=_
    by_cases here:z=x.headB
    · subst z
      rw [overwrite,ite_eq_left rfl]
      exact letter.trans (ih x.headB)
    · rw [overwrite,ite_eq_right here]
      exact ih z


end TwoTapes.Physical.Preparation

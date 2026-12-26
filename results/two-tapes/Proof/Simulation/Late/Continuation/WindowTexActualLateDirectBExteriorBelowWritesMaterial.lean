module
public import WindowTexActualR6MovingFitShiftSeamMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The parent's raw B words strictly below the actual code-cell
boundary are unchanged during any real local run whose scanned B
writes either echo or occur at/above that boundary. No assertion is
made about the actual child header and record cells. -/
theorem texActualLateDirectBExteriorBelowWritesMaterial {Q a b:Nat}
    (T:Table Q a b) (c:Configuration Q a b) (paid:Nat) (cutoff:Int)
    (writes:∀ t<paid,let y:=run T c t
      cutoff≤y.headB ∨ (T y.state (y.tapeA y.headA) (y.tapeB y.headB)).writeB=y.tapeB y.headB):
    ∀ t≤paid,∀ z,z<cutoff → (run T c t).tapeB z=c.tapeB z := by
  intro t
  induction t with
  | zero => exact fun _ _ _=>rfl
  | succ t ih =>
    intro ht z hz
    let y:=run T c t
    let row:=T y.state (y.tapeA y.headA) (y.tapeB y.headB)
    change overwrite y.tapeB y.headB row.writeB z=c.tapeB z
    have held:cutoff≤y.headB ∨ row.writeB=y.tapeB y.headB:=writes t (by omega)
    by_cases atHead:z=y.headB
    · rcases held with below|echo
      · have upper:y.headB<cutoff:=atHead ▸ hz
        exact False.elim ((not_lt_of_ge below) upper)
      · have eq:row.writeB=y.tapeB y.headB:=echo
        rw [overwrite,ite_eq_left atHead,eq,←atHead]
        exact ih (by omega) z hz
    · rw [overwrite,ite_eq_right atHead]
      exact ih (by omega) z hz

/-- A real adjacent pair of measured physical phases preserves the
same parent raw B interval across the exact actual reached seam. -/
theorem texActualLateDirectBExteriorBelowJoinMaterial {Q a b:Nat}
    (T:Table Q a b) (c mid:Configuration Q a b) (m n:Nat) (cutoff:Int)
    (seam:run T c m=mid)
    (first:∀ t≤m,∀ z,z<cutoff → (run T c t).tapeB z=c.tapeB z)
    (second:∀ t≤n,∀ z,z<cutoff → (run T mid t).tapeB z=mid.tapeB z) :
    ∀ t≤m+n,∀ z,z<cutoff → (run T c t).tapeB z=c.tapeB z := by
  intro t ht z hz
  by_cases early:t≤m
  · exact first t early z hz
  · let d:=t-m
    have date:m+d=t := by dsimp [d]; omega
    have cap:d≤n := by dsimp [d]; omega
    have endFirst:=first m le_rfl z hz
    rw [seam] at endFirst
    rw [←date,texActualMovingRunAddMaterial,seam]
    exact (second d cap z hz).trans endFirst

end TwoTapes.Physical.Preparation

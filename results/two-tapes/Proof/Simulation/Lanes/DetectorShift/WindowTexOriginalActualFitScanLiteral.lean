module
public import WindowTexOriginalActualAuthorsWindowFitBoundaries
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Six live modes encode before/in/after and whether the
actual logical head was encountered inside the closed test
interval. The two terminal modes are literal fail6/pass7.
Both marked endpoints are inclusive, including when the
head lies exactly on either. Only actual physical symbols
drive the state; neither m nor numerical virtual head is
part of the finite table. -/
def texOriginalActualFitLiteralMode (region : Nat) (yes : Bool) : Fin 8 :=
  Fin.ofNat 8 (2*region+(if yes then 1 else 0))

def texOriginalActualFitLiteralRows {a b : Nat}
    (endpoint head wall : Fin b→Bool) : Table 8 a b :=
  fun q x y=>if q.val<6 then
    let region:=q.val/2
    let already:=decide (q.val%2=1)
    let inside:=decide (region=1 ∨ (region=0 ∧ endpoint y=true))
    let found:=already || (inside && head y)
    let nextRegion:=if endpoint y then min 2 (region+1) else region
    ⟨if wall y then (if found then 7 else 6) else texOriginalActualFitLiteralMode nextRegion found,
      x,y,.stay,if wall y then .stay else .right⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalActualFitLiteralModeReads (region : Nat) (h : region≤2) (yes : Bool) :
    let q:=texOriginalActualFitLiteralMode region yes
    q.val<6 ∧ q.val/2=region ∧ decide (q.val%2=1)=yes := by
  intro q
  have bit : (if yes then 1 else 0:Nat)≤1 := by cases yes <;> decide
  have eq : q.val=2*region+(if yes then 1 else 0) := by
    change (2*region+(if yes then 1 else 0))%8=_
    exact Nat.mod_eq_of_lt (by omega)
  rw [eq]
  cases yes <;> simp <;> omega

/-- Exact measured physical fit test on the real authored window
boundaries, the genuine returned logical head marker, and the
bounded W-high. No shifts and no writes of any physical field
occur. All 6m+1 cells are actually visited, even after a hit. -/
theorem texOriginalActualFitLiteralScan {a b : Nat}
    (endpoint head wall : Fin b→Bool) (c : Configuration 8 a b) (entry : c.state=0)
    (m used h : Nat) (mp : 0<m) (fit : used≤m) (headBound : h≤6*m)
    (bounds : ∀ i≤6*m,endpoint (c.tapeB (c.headB+Int.ofNat i))=decide (i=2*m+used∨i=4*m+used))
    (mark : ∀ i≤6*m,head (c.tapeB (c.headB+Int.ofNat i))=decide (i=h))
    (right : ∀ i≤6*m,wall (c.tapeB (c.headB+Int.ofNat i))=decide (i=6*m))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤6*m,ownsB (c.headB+Int.ofNat i)) :
    let T:=texOriginalActualFitLiteralRows (a:=a) endpoint head wall
    let R:=run T c
    let paid:=6*m+1
    let y:=R paid
    (∀ t<paid,(R t).state.val<6) ∧
    y.state=(if 2*m+used≤h ∧ h≤4*m+used then (7:Fin 8) else 6) ∧
    y.headA=c.headA ∧ y.headB=c.headB+Int.ofNat (6*m) ∧ y.tapeA=c.tapeA ∧ y.tapeB=c.tapeB ∧
    (∀ t≤paid,ownsA (R t).headA ∧ ownsB (R t).headB) := by
  intro T R paid y
  have controls : ∀ (q : Fin 8) (e h w : Bool),
      (texOriginalActualFitLiteralRows (a:=1) (b:=1) (fun _=>e) (fun _=>h) (fun _=>w) q 0 0).state=
        (texOriginalWindowFitRows (a:=1) (b:=1) (fun _=>e) (fun _=>h) (fun _=>w) q 0 0).state := by
    decide
  have equal : texOriginalActualFitLiteralRows (a:=a) endpoint head wall=
      texOriginalWindowFitRows (a:=a) endpoint head wall := by
    funext q x y
    have checked := controls q (endpoint y) (head y) (wall y)
    by_cases live : q.val<6
    · unfold texOriginalActualFitLiteralRows texOriginalWindowFitRows at checked ⊢
      rw [ite_eq_left live,dite_eq_left live] at checked ⊢
      exact congrArg (fun nextState : Fin 8 => (⟨nextState,x,y,.stay,if wall y then .stay else .right⟩ : Instruction 8 a b)) checked
    · unfold texOriginalActualFitLiteralRows texOriginalWindowFitRows
      rw [ite_eq_right live,dite_eq_right live]
  have measured:=texOriginalActualWindowLaneFitMeasured endpoint head wall c entry m used h mp fit headBound
    bounds mark right ownsA ownsB park lease
  rw [←equal] at measured
  simpa only [texOriginalWindowFitFinished,decide_eq_true_eq] using measured

end TwoTapes.Physical.Preparation

module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalActualFitFailed : Fin 90 := 88
def texOriginalActualFitPassed : Fin 90 := 89
def texOriginalActualFitStickyLaunch (failed : Bool) : Fin 90 := if failed then 44 else 0

/-- Two fixed copies of each actual 44-mode lane test. A sticky
failure is only a control bit; both tracks run the same actual
physical instructions. Local terminal42 and terminal43 are
retagged only on the producing row. No earlier terminal is
reachable. This is independent of runtime sibling arity. -/
def texOriginalActualFitStickyMode (failed : Bool) (q : Fin 44) : Fin 90 :=
  if q=42 then texOriginalActualFitFailed else
  if q=43 then if failed then texOriginalActualFitFailed else texOriginalActualFitPassed
  else ⟨(if failed then 44 else 0)+q.val,by have b:=q.isLt; cases failed <;> simp <;> omega⟩

def texOriginalActualFitStickyLane (raw : Table 44 a b) : Table 90 a b :=
  fun q x y=>if live : q.val<88 then
    let failed:=decide (44≤q.val)
    let j : Fin 44 := ⟨q.val%44, Nat.mod_lt _ (by decide)⟩
    let row:=raw j x y
    ⟨texOriginalActualFitStickyMode failed row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalActualFitStickyLiveRow {a b : Nat} (raw : Table 44 a b) (failed : Bool)
    (q : Fin 44) (live : q.val<42) (x : Fin a) (y : Fin b) :
    let r:=raw q x y
    texOriginalActualFitStickyLane raw (texOriginalActualFitStickyMode failed q) x y=
      ⟨texOriginalActualFitStickyMode failed r.state,r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
  intro r
  have h42 : q≠42 := by intro eq; rw [eq] at live; omega
  have h43 : q≠43 := by intro eq; rw [eq] at live; omega
  have val : (texOriginalActualFitStickyMode failed q).val=(if failed then 44 else 0)+q.val := by
    simp [texOriginalActualFitStickyMode,h42,h43]
  have bound : (texOriginalActualFitStickyMode failed q).val<88 := by
    rw [val]; cases failed <;> simp <;> omega
  have bit : decide (44≤(texOriginalActualFitStickyMode failed q).val)=failed := by
    rw [val]; cases failed <;> simp
  have index : (⟨(texOriginalActualFitStickyMode failed q).val%44,Nat.mod_lt _ (by decide)⟩ : Fin 44)=q := by
    apply Fin.ext; rw [val]; cases failed <;> simp
  unfold texOriginalActualFitStickyLane
  rw [dite_eq_left bound]
  dsimp only
  rw [bit,index]

/-- Genuine paid replay through either sticky coordinate on the
same fixed lane table. The terminal state records the logical
OR of previous failure and the actual local test failure. -/
theorem texOriginalActualFitStickyLaneReplay {a b : Nat} (raw : Table 44 a b) (failed : Bool)
    (c : Configuration 44 a b) (entry : c.state=0) (paid : Nat)
    (early : ∀ t<paid,(run raw c t).state.val<42)
    (fit : Bool) (hit : (run raw c paid).state=if fit then (43:Fin 44) else 42) :
    let T:=texOriginalActualFitStickyLane raw
    let embed:=fun x : Configuration 44 a b=>
      (⟨texOriginalActualFitStickyMode failed x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ : Configuration 90 a b)
    let R:=run T (embed c)
    (∀ t≤paid,R t=embed (run raw c t)) ∧
    (∀ t<paid,(R t).state≠texOriginalActualFitFailed ∧ (R t).state≠texOriginalActualFitPassed) ∧
    (R paid).state=(if failed || !fit then texOriginalActualFitFailed else texOriginalActualFitPassed) ∧
    (embed c).state=texOriginalActualFitStickyLaunch failed := by
  intro T embed R
  have replay (t : Nat) (ht : t≤paid) : R t=embed (run raw c t) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have before : t<paid := by omega
      change step T (R t)=embed (step raw (run raw c t))
      rw [ih before.le]
      have row := texOriginalActualFitStickyLiveRow raw failed (run raw c t).state
        (early t before) ((run raw c t).tapeA (run raw c t).headA)
        ((run raw c t).tapeB (run raw c t).headB)
      dsimp only at row
      unfold step T embed
      dsimp only
      rw [row]
  refine ⟨replay,?_,?_,?_⟩
  · intro t ht
    rw [replay t ht.le]
    have h:=early t ht
    have p : (run raw c t).state≠42 := by intro eq; rw [eq] at h; omega
    have q : (run raw c t).state≠43 := by intro eq; rw [eq] at h; omega
    constructor <;> intro eq <;> have v:=congrArg Fin.val eq <;>
      dsimp [embed,texOriginalActualFitStickyMode,texOriginalActualFitFailed,texOriginalActualFitPassed] at v <;>
      rw [ite_eq_right p,ite_eq_right q] at v <;> cases failed <;> simp at v <;> omega
  · rw [replay paid le_rfl]
    change texOriginalActualFitStickyMode failed (run raw c paid).state=_
    rw [hit]
    cases fit <;> cases failed <;> decide
  · change texOriginalActualFitStickyMode failed c.state=_
    rw [entry]
    cases failed <;> decide

end TwoTapes.Physical.Preparation

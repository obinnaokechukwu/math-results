module
public import WindowTexOriginalDirectSuffixOneLaneFromRestoredChart
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Last actual lane position returns to D and therefore starts at
the next lane's real marked-head mode 5. Only once all k lanes are
staged does the fixed controller emit its common prepared-record
terminal. The installed state cardinal is independent of call size
and recursion depth. -/
def texOriginalFailedDirectLaneImage {k : Nat} (i : Fin k) (q : Fin 11) : Fin (11*k+1) :=
  if q.val=10 then
    if next : i.val+1<k then ⟨11*(i.val+1)+5,by omega⟩
    else Fin.last (11*k)
  else ⟨11*i.val+q.val,by have l := i.isLt; have h := q.isLt; omega⟩

def texOriginalFailedDirectSerialTable {k a b : Nat} (lane : Fin k → Table 11 a b) :
    Table (11*k+1) a b :=
  fun q x y =>
    if live : q.val<11*k then
      let i : Fin k := ⟨q.val/11,(Nat.div_lt_iff_lt_mul (by decide : 0<11)).2
        (by simpa only [Nat.mul_comm] using live)⟩
      let r := lane i ⟨q.val%11,Nat.mod_lt _ (by decide)⟩ x y
      ⟨texOriginalFailedDirectLaneImage i r.state,r.writeA,r.writeB,r.moveA,r.moveB⟩
    else ⟨q,x,y,.stay,.stay⟩

def texOriginalFailedDirectSerialCfg {k a b : Nat} (i : Fin k) (c : Configuration 11 a b) :
    Configuration (11*k+1) a b :=
  ⟨texOriginalFailedDirectLaneImage i c.state,c.tapeA,c.tapeB,c.headA,c.headB⟩

theorem texOriginalFailedDirectSerialActualRow {k a b : Nat} (lane : Fin k → Table 11 a b)
    (i : Fin k) (q : Fin 11) (notDone : q≠10) (x : Fin a) (y : Fin b) :
    let r := lane i q x y
    texOriginalFailedDirectSerialTable lane (texOriginalFailedDirectLaneImage i q) x y=
      ⟨texOriginalFailedDirectLaneImage i r.state,r.writeA,r.writeB,r.moveA,r.moveB⟩ := by
  intro r
  have scalar : q.val≠10 := fun h=>notDone (Fin.ext h)
  have val : (texOriginalFailedDirectLaneImage i q).val=11*i.val+q.val := by
    unfold texOriginalFailedDirectLaneImage
    rw [ite_eq_right scalar]
  have live : (texOriginalFailedDirectLaneImage i q).val<11*k := by
    rw [val]
    have iBound := i.isLt
    have qBound := q.isLt
    omega
  have iEq : (texOriginalFailedDirectLaneImage i q).val/11=i.val := by
    rw [val]
    have h := q.isLt
    omega
  have qEq : (texOriginalFailedDirectLaneImage i q).val%11=q.val := by
    rw [val]
    have h := q.isLt
    omega
  unfold texOriginalFailedDirectSerialTable
  rw [dite_eq_left live]
  have pair : (⟨(texOriginalFailedDirectLaneImage i q).val/11,by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0<11)).2
      simpa only [Nat.mul_comm] using live⟩ : Fin k)=i := Fin.ext iEq
  have mode : (⟨(texOriginalFailedDirectLaneImage i q).val%11,Nat.mod_lt _ (by decide)⟩ :
      Fin 11)=q := Fin.ext qEq
  rw [pair,mode]

theorem texOriginalFailedDirectSerialActualLaneRun {k a b : Nat} (lane : Fin k → Table 11 a b)
    (i : Fin k) (c : Configuration 11 a b) (paid : Nat)
    (first : ∀ t<paid,(run (lane i) c t).state≠10) :
    ∀ t≤paid,run (texOriginalFailedDirectSerialTable lane) (texOriginalFailedDirectSerialCfg i c) t=
      texOriginalFailedDirectSerialCfg i (run (lane i) c t) := by
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    let x := run (lane i) c t
    have row := texOriginalFailedDirectSerialActualRow lane i x.state (first t (by omega))
      (x.tapeA x.headA) (x.tapeB x.headB)
    change step (texOriginalFailedDirectSerialTable lane)
      (run (texOriginalFailedDirectSerialTable lane) (texOriginalFailedDirectSerialCfg i c) t)=
      texOriginalFailedDirectSerialCfg i (step (lane i) x)
    rw [ih (by omega)]
    let z:=texOriginalFailedDirectSerialCfg i x
    let r:=lane i x.state (x.tapeA x.headA) (x.tapeB x.headB)
    change step (texOriginalFailedDirectSerialTable lane) z=_
    unfold step
    change (⟨_,_,_,_,_⟩ : Configuration (11*k+1) a b)=_
    have actualRow : texOriginalFailedDirectSerialTable lane z.state (z.tapeA z.headA) (z.tapeB z.headB)=
        ⟨texOriginalFailedDirectLaneImage i r.state,r.writeA,r.writeB,r.moveA,r.moveB⟩ := row
    rw [actualRow]
    rfl

end TwoTapes.Physical.Preparation

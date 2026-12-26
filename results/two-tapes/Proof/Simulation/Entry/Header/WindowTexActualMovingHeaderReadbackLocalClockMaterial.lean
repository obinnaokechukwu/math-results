module
public import WindowTexActualEitherTerminalMeasuredJoinGrantMaterial
public import WindowTexActualMovingReadbackAfterHeaderTableMaterial
public import WindowTexActualMovingReturnedReadbackMeasuredMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

theorem texActualMovingHeaderReadbackLocalClockMaterial {p a b k g r : Nat}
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
    (leaseB : ∀ i≤4*m,ownsB (Bc+Int.ofNat e+Int.ofNat i))
    (recordGrant : ∀ i≤4*m,writesB (Bc+Int.ofNat e+Int.ofNat i)) :
    let head:=texActualMovingReinstallHeaderBranchTableMaterial (a:=TexActualSuccessShiftA p a) hd hr D hg
    let d:=max e 1
    let x:=phaseSpliceView (0:Fin 2) (run head c d)
    let copy:=texActualMovingReturnedReadbackTableMaterial (a:=a) hp hd hh hr hg D
    let n:=4*m+1
    let T:=texActualMovingReadbackAfterHeaderTableMaterial (a:=a) hp hd hh hr hg D
    let R:=run T (phaseSpliceOldCfg 2 c)
    (∀ t<d+n,(R t).state≠phaseSpliceNewMode 3 (1:Fin 2)) ∧
    R (d+n)=phaseSpliceNewCfg 3 (run copy x n) ∧
    (∀ t≤d+n,ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    ∀ i<n,writesB (R (d+i)).headB := by
  intro head d x copy n T R
  obtain ⟨headEarly,headMode,headA,headB,headTape,_,_,_,_,_,_,headVisits⟩ :=
    texActualMovingReinstallHeaderBranchMeasuredMaterial hd hr D hg c entry Bc e atBc header ownsA ownsB writesB park headerLease headerGrant
  have xA : x.headA=c.headA := headA
  have xB : x.headB=Bc+Int.ofNat e := headB
  have xTape : x.tapeA=c.tapeA := headTape
  have capNow (i : Nat) (hi : i≤4*m) : stationarySlotPayload (by decide : 0<2) (x.tapeA (x.headA+Int.ofNat i))=
      if i=4*m then (1:Fin 2) else 0 := by rw [xA,xTape]; exact cap i hi
  obtain ⟨readEarly,_,_,_,_,_,_,_,_,_,_,readVisits,readHeads⟩ :=
    texActualMovingReturnedReadbackMeasuredMaterial hp hd hh hr hg D E x rfl m capNow ownsA ownsB writesA
      (fun i hi=>by rw [xA]; exact leaseA i hi) (fun i hi=>by rw [xB]; exact leaseB i hi)
  have hit : (run head c d).state=(1:Fin 3) ∨ (run head c d).state=(2:Fin 3) := by
    rw [headMode]
    by_cases eq:e=0 <;> simp [eq]
  have early (t : Nat) (ht : t<d) : (run head c t).state≠(1:Fin 3) ∧ (run head c t).state≠(2:Fin 3) := by
    rw [headEarly t ht]; decide
  have grants (i : Nat) (hi : i<n) : writesB (run copy x i).headB := by
    have le : i≤4*m := by dsimp [n] at hi; omega
    have pose : (run copy x i).headB=x.headB+Int.ofNat i :=
      (readHeads i hi.le).2.trans (congrArg (fun j:Nat=>x.headB+Int.ofNat j) (Nat.min_eq_left le))
    rw [pose,xB]
    exact recordGrant i le
  exact texActualEitherTerminalMeasuredJoinGrantMaterial head copy (1:Fin 3) (2:Fin 3) 0 1 c d n
    (by dsimp [n]; omega) ownsA ownsB writesB hit early headVisits
    (fun t ht=>by rw [readEarly t ht]; decide) readVisits grants

end TwoTapes.Physical.Preparation

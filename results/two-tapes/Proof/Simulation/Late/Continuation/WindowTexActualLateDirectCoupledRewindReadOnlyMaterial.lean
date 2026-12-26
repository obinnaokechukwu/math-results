module
public import WindowTexOriginalLateDirectReadbackCoupledRewind
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The existing actual coupled rewind already gives both tapes,
heads and every visited address. Repackage its measured first stop
as a read-only bank, without any extra transition. -/
theorem texActualLateDirectCoupledRewindReadOnlyMaterial {a b:Nat} (low:Fin a→Bool)
    (c:Configuration 2 a b) (entry:c.state=0) (Aj C:Int) (w:Nat)
    (aHigh:c.headA=Aj+Int.ofNat w) (bHigh:c.headB=C+Int.ofNat w)
    (lows:∀ i≤w,low (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (ownsA ownsB:Int→Prop) (aLease:∀ i≤w,ownsA (Aj+Int.ofNat i)) (bLease:∀ i≤w,ownsB (C+Int.ofNat i)) :
    ReadOnlyBankRun (texOriginalLateDirectCoupledRewind low) c (w+1) 1 Aj C ownsA ownsB := by
  have measured:=texOriginalLateDirectCoupledRewindMeasured low c entry Aj C w aHigh bHigh lows ownsA ownsB aLease bLease
  refine ⟨?_,?_,?_⟩
  · intro t cap
    rw [(measured t cap.le).1,ite_eq_right (Nat.ne_of_lt cap)]
    decide
  · obtain ⟨mode,ha,hb,ta,tb,_,_⟩:=measured (w+1) le_rfl
    rw [ite_eq_left rfl] at mode
    rw [show w-(w+1)=0 by omega] at ha hb
    change (run (texOriginalLateDirectCoupledRewind low) c (w+1)).headA=Aj+0 at ha
    change (run (texOriginalLateDirectCoupledRewind low) c (w+1)).headB=C+0 at hb
    rw [Int.add_zero] at ha hb
    let y:=run (texOriginalLateDirectCoupledRewind low) c (w+1)
    have eta:y=⟨y.state,y.tapeA,y.tapeB,y.headA,y.headB⟩ := by cases y; rfl
    calc
      y=⟨y.state,y.tapeA,y.tapeB,y.headA,y.headB⟩ := eta
      _=⟨1,c.tapeA,c.tapeB,Aj,C⟩ := by
        change y.state=1 at mode
        change y.tapeA=c.tapeA at ta
        change y.tapeB=c.tapeB at tb
        change y.headA=Aj at ha
        change y.headB=C at hb
        rw [mode,ta,tb,ha,hb]
  · intro t cap
    exact (measured t cap).2.2.2.2.2

end TwoTapes.Physical.Preparation

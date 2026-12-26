module
public import WindowTexActualLateDirectCoupledRewindReadOnlyMaterial
public import WindowTexOriginalLateDirectHeaderBackThroughParentEdge
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega
public import WindowTexActualLateCompactParentAfterCallerSkipMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual positive returned-record reverse path, ending on caller
opcode Bc-1 rather than assuming the parent guide there. -/
theorem texActualLatePositiveReadbackToCallerEdgeMaterial {a b:Nat}
    (low:Fin a→Bool) (childFirst:Fin b→Bool)
    (c:Configuration 2 a b) (entry:c.state=0) (Aj Bc:Int) (w e:Nat) (ep:0<e)
    (aHigh:c.headA=Aj+Int.ofNat w) (bHigh:c.headB=Bc+Int.ofNat e+Int.ofNat w)
    (lows:∀ i≤w,low (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (childChart:∀ i<e,childFirst (c.tapeB (Bc+Int.ofNat i))=decide (i=0))
    (ownsA ownsB:Int→Prop) (aLease:∀ i≤w,ownsA (Aj+Int.ofNat i))
    (recordLease:∀ i≤w,ownsB (Bc+Int.ofNat e+Int.ofNat i))
    (childLease:∀ i≤e,ownsB (Bc+Int.ofNat i)) (opcodeLease:ownsB (Bc-1)) :
    let rewind:=texOriginalLateDirectCoupledRewind (b:=b) low
    let back:=texOriginalLateDirectChildHeaderBack (a:=a) childFirst
    let edge:=phaseSpliceTable rewind back (1:Fin 2) (0:Fin 3)
    ReadOnlyBankRun edge (phaseSpliceOldCfg 3 c) ((w+1)+(e+1))
      (phaseSpliceNewMode 2 (2:Fin 3)) Aj (Bc-1) ownsA ownsB := by
  intro rewind back edge
  let C:=Bc+Int.ofNat e
  have first:=texActualLateDirectCoupledRewindReadOnlyMaterial low c entry Aj C w aHigh bHigh lows ownsA ownsB aLease recordLease
  have park : ownsA Aj := by
    have h:=aLease 0 (Nat.zero_le _)
    change ownsA (Aj+0) at h
    rw [Int.add_zero] at h
    exact h
  let x:Configuration 3 a b:=⟨0,c.tapeA,c.tapeB,Aj,C⟩
  have two:=texOriginalLateDirectChildHeaderBackMeasured childFirst x Aj Bc e ep rfl rfl rfl
    childChart ownsA ownsB park childLease opcodeLease
  have second : ReadOnlyBankRun back x (e+1) 2 Aj (Bc-1) ownsA ownsB := by
    refine ⟨?_,?_,?_⟩
    · intro t cap
      rw [(two t cap.le).1,ite_eq_right (Nat.ne_of_lt cap)]
      by_cases zero:t=0 <;> simp [zero]
    · obtain ⟨mode,ha,hb,ta,tb,_,_⟩:=two (e+1) le_rfl
      have st : (run back x (e+1)).state=2 := by
        change (run back x (e+1)).state=_ at mode
        rw [ite_eq_right (Nat.succ_ne_zero e),ite_eq_left rfl] at mode
        exact mode
      have endB : (run back x (e+1)).headB=Bc-1 := by
        change (run back x (e+1)).headB=Bc+Int.ofNat e-Int.ofNat (e+1) at hb
        rw [hb,show Int.ofNat (e+1)=Int.ofNat e+1 from Int.natCast_add_one e]
        omega
      let y:=run back x (e+1)
      have eta:y=⟨y.state,y.tapeA,y.tapeB,y.headA,y.headB⟩ := by cases y; rfl
      calc
        y=⟨y.state,y.tapeA,y.tapeB,y.headA,y.headB⟩ := eta
        _=⟨2,c.tapeA,c.tapeB,Aj,Bc-1⟩ := by
          change y.state=2 at st
          change y.tapeA=c.tapeA at ta
          change y.tapeB=c.tapeB at tb
          change y.headA=Aj at ha
          change y.headB=Bc-1 at endB
          rw [st,ta,tb,ha,endB]
    · intro t cap
      exact (two t cap).2.2.2.2.2
  exact readOnlyBankAppend rewind back c (w+1) (e+1) 1 0 2 Aj C Aj (Bc-1)
    ownsA ownsB first second (Nat.succ_pos _)

/-- The actual zero branch pays exactly one reverse step from
Bc to the caller opcode. It must retag local back mode1, not the
positive child-header terminal mode2. -/
theorem texActualLateZeroReadbackToCallerEdgeMaterial {a b:Nat}
    (low:Fin a→Bool) (childFirst:Fin b→Bool)
    (c:Configuration 2 a b) (entry:c.state=0) (Aj Bc:Int) (w:Nat)
    (aHigh:c.headA=Aj+Int.ofNat w) (bHigh:c.headB=Bc+Int.ofNat w)
    (lows:∀ i≤w,low (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (ownsA ownsB:Int→Prop) (aLease:∀ i≤w,ownsA (Aj+Int.ofNat i))
    (recordLease:∀ i≤w,ownsB (Bc+Int.ofNat i)) (opcodeLease:ownsB (Bc-1)) :
    let rewind:=texOriginalLateDirectCoupledRewind (b:=b) low
    let back:=texOriginalLateDirectChildHeaderBack (a:=a) childFirst
    let edge:=phaseSpliceTable rewind back (1:Fin 2) (0:Fin 3)
    ReadOnlyBankRun edge (phaseSpliceOldCfg 3 c) ((w+1)+1)
      (phaseSpliceNewMode 2 (1:Fin 3)) Aj (Bc-1) ownsA ownsB := by
  intro rewind back edge
  have first:=texActualLateDirectCoupledRewindReadOnlyMaterial low c entry Aj Bc w aHigh bHigh lows ownsA ownsB aLease recordLease
  have park : ownsA Aj := by
    have h:=aLease 0 (Nat.zero_le _)
    change ownsA (Aj+0) at h
    rw [Int.add_zero] at h
    exact h
  have parkB : ownsB Bc := by
    have h:=recordLease 0 (Nat.zero_le _)
    change ownsB (Bc+0) at h
    rw [Int.add_zero] at h
    exact h
  let x:Configuration 3 a b:=⟨0,c.tapeA,c.tapeB,Aj,Bc⟩
  have leave : run back x 1=⟨1,c.tapeA,c.tapeB,Aj,Bc-1⟩ := by
    have echo {v:Nat} (f:Int→Fin v) (z:Int) : overwrite f z (f z)=f := by
      funext i
      by_cases eq:i=z <;> simp [overwrite,eq]
    change step back x=_
    unfold step
    dsimp only [back,texOriginalLateDirectChildHeaderBack,x]
    rw [ite_eq_left rfl,echo,echo]
    change (⟨1,c.tapeA,c.tapeB,Aj+0,Bc+(-1)⟩ : Configuration 3 a b)=⟨1,c.tapeA,c.tapeB,Aj,Bc-1⟩
    rw [Int.add_zero,Int.sub_eq_add_neg]
  have second : ReadOnlyBankRun back x 1 1 Aj (Bc-1) ownsA ownsB := by
    refine ⟨?_,leave,?_⟩
    · intro t cap
      have eq:t=0 := by omega
      subst t
      change (0:Fin 3)≠1
      decide
    · intro t cap
      rcases (show t=0∨t=1 by omega) with rfl|rfl
      · exact ⟨park,parkB⟩
      · rw [leave]
        exact ⟨park,opcodeLease⟩
  exact readOnlyBankAppend rewind back c (w+1) 1 1 0 1 Aj Bc Aj (Bc-1)
    ownsA ownsB first second (by decide)

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The complete literal positive compact reverse suffix. Actual
header-back reaches Bc-1, caller skip moves once to Bc-2, then the
true parent header brings both heads to stationary source. -/
theorem texActualLatePositiveCompactReadbackReturnMaterial {a b:Nat}
    (low:Fin a→Bool) (childFirst parentHome parentLast:Fin b→Bool)
    (c:Configuration 2 a b) (entry:c.state=0) (Aj Bp Bc:Int) (w e s:Nat) (ep:0<e) (sp:0<s)
    (aHigh:c.headA=Aj+Int.ofNat w) (bHigh:c.headB=Bc+Int.ofNat e+Int.ofNat w)
    (lows:∀ i≤w,low (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (childChart:∀ i<e,childFirst (c.tapeB (Bc+Int.ofNat i))=decide (i=0))
    (parentSpan:Bp≤Bc-2)
    (homeChart:∀ z,Bp≤z → z≤Bc-2 → parentHome (c.tapeB z)=decide (z=Bp))
    (header:∀ i<s,parentLast (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (ownsA ownsB:Int→Prop) (aLease:∀ i≤w,ownsA (Aj+Int.ofNat i))
    (recordLease:∀ i≤w,ownsB (Bc+Int.ofNat e+Int.ofNat i))
    (childLease:∀ i≤e,ownsB (Bc+Int.ofNat i)) (opcodeLease:ownsB (Bc-1))
    (parentLease:∀ z,Bp≤z → z≤Bc-2 → ownsB z) (parentRead:∀ i≤s,ownsB (Bp+Int.ofNat i)) :
    let rewind:=texOriginalLateDirectCoupledRewind (b:=b) low
    let back:=texOriginalLateDirectChildHeaderBack (a:=a) childFirst
    let edge:=phaseSpliceTable rewind back (1:Fin 2) (0:Fin 3)
    let inlet:=texDirectSuffixStationaryInletTable (a:=a) parentHome parentLast
    let T:=texOriginalCallerSkipSplice edge inlet (phaseSpliceNewMode 2 (2:Fin 3)) (0:Fin 3)
    ReadOnlyBankRun T (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 3 c))
      (((w+1)+(e+1))+1+((Bc-2-Bp).toNat+1+s)) (phaseSpliceNewMode 5 (2:Fin 3)) Aj (Bp+Int.ofNat s) ownsA ownsB := by
  intro rewind back edge inlet T
  have measured:=texActualLatePositiveReadbackToCallerEdgeMaterial low childFirst c entry Aj Bc w e ep
    aHigh bHigh lows childChart ownsA ownsB aLease recordLease childLease opcodeLease
  have park:ownsA Aj := by
    have h:=aLease 0 (Nat.zero_le _)
    change ownsA (Aj+0) at h
    rw [Int.add_zero] at h
    exact h
  exact texActualLateCompactParentAfterCallerSkipMaterial edge (phaseSpliceNewMode 2 (2:Fin 3)) (phaseSpliceOldCfg 3 c)
    ((w+1)+(e+1)) Aj Bp Bc s sp parentHome parentLast parentSpan homeChart header ownsA ownsB park parentLease parentRead measured

/-- Zero scale bypasses the child header but pays the same physical
caller skip; no synthetic positive header tick or terminal mode2. -/
theorem texActualLateZeroCompactReadbackReturnMaterial {a b:Nat}
    (low:Fin a→Bool) (childFirst parentHome parentLast:Fin b→Bool)
    (c:Configuration 2 a b) (entry:c.state=0) (Aj Bp Bc:Int) (w s:Nat) (sp:0<s)
    (aHigh:c.headA=Aj+Int.ofNat w) (bHigh:c.headB=Bc+Int.ofNat w)
    (lows:∀ i≤w,low (c.tapeA (Aj+Int.ofNat i))=decide (i=0))
    (parentSpan:Bp≤Bc-2)
    (homeChart:∀ z,Bp≤z → z≤Bc-2 → parentHome (c.tapeB z)=decide (z=Bp))
    (header:∀ i<s,parentLast (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (ownsA ownsB:Int→Prop) (aLease:∀ i≤w,ownsA (Aj+Int.ofNat i))
    (recordLease:∀ i≤w,ownsB (Bc+Int.ofNat i)) (opcodeLease:ownsB (Bc-1))
    (parentLease:∀ z,Bp≤z → z≤Bc-2 → ownsB z) (parentRead:∀ i≤s,ownsB (Bp+Int.ofNat i)) :
    let rewind:=texOriginalLateDirectCoupledRewind (b:=b) low
    let back:=texOriginalLateDirectChildHeaderBack (a:=a) childFirst
    let edge:=phaseSpliceTable rewind back (1:Fin 2) (0:Fin 3)
    let inlet:=texDirectSuffixStationaryInletTable (a:=a) parentHome parentLast
    let T:=texOriginalCallerSkipSplice edge inlet (phaseSpliceNewMode 2 (1:Fin 3)) (0:Fin 3)
    ReadOnlyBankRun T (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 3 c))
      (((w+1)+1)+1+((Bc-2-Bp).toNat+1+s)) (phaseSpliceNewMode 5 (2:Fin 3)) Aj (Bp+Int.ofNat s) ownsA ownsB := by
  intro rewind back edge inlet T
  have measured:=texActualLateZeroReadbackToCallerEdgeMaterial low childFirst c entry Aj Bc w
    aHigh bHigh lows ownsA ownsB aLease recordLease opcodeLease
  have park:ownsA Aj := by
    have h:=aLease 0 (Nat.zero_le _)
    change ownsA (Aj+0) at h
    rw [Int.add_zero] at h
    exact h
  exact texActualLateCompactParentAfterCallerSkipMaterial edge (phaseSpliceNewMode 2 (1:Fin 3)) (phaseSpliceOldCfg 3 c)
    ((w+1)+1) Aj Bp Bc s sp parentHome parentLast parentSpan homeChart header ownsA ownsB park parentLease parentRead measured

end TwoTapes.Physical.Preparation

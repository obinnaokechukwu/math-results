module
public import WindowTexActualEpochInitialWindowGuidePair
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact physical old-word row projection for a bank with the
once-fixed independent B guide factor. A is unchanged by this view.
This is a row property of concrete installed tables, not a new
machine semantics. -/
def TexEpochGuideRowsProject {q a b r : Nat} (hr : 0<r)
    (old : Table q a b) (actual : Table q a (TexEpochRecordGuideSize r*b)) : Prop :=
  ∀ q x y, let w := actual q x y
    old q x (stationarySlotOld (texEpochRecordGuidePos hr) y)=
      ⟨w.state,w.writeA,stationarySlotOld (texEpochRecordGuidePos hr) w.writeB,w.moveA,w.moveB⟩

theorem texEpochGuideRowsProjectSplice {n m a b r : Nat} (hr : 0<r)
    (old1 : Table n a b) (old2 : Table m a b)
    (new1 : Table n a (TexEpochRecordGuideSize r*b))
    (new2 : Table m a (TexEpochRecordGuideSize r*b))
    (gate : Fin n) (launch : Fin m)
    (h1 : TexEpochGuideRowsProject hr old1 new1)
    (h2 : TexEpochGuideRowsProject hr old2 new2) :
    TexEpochGuideRowsProject hr (phaseSpliceTable old1 old2 gate launch)
      (phaseSpliceTable new1 new2 gate launch) := by
  intro q x y
  unfold phaseSpliceTable
  split
  · dsimp only
    split
    · have h := h2 launch x y
      rw [h]
    · have h := h1 ⟨q.val,by assumption⟩ x y
      rw [h]
  · dsimp only
    have h := h2 ⟨q.val-n,by have bound:=q.isLt; omega⟩ x y
    rw [h]

theorem texEpochGuideSignedEchoProjects {a b r : Nat} (hr : 0<r)
    (mark : Fin a→Bool) (ma mb : Motion) (advance : Bool) :
    TexEpochGuideRowsProject hr (signedRulerDriveTable (b:=b) mark ma mb advance)
      (signedRulerDriveTable (b:=TexEpochRecordGuideSize r*b) mark ma mb advance) := by
  intro q x y
  by_cases active : q=0
  · by_cases final : mark x=true <;> simp [signedRulerDriveTable,active,final]
  · simp [signedRulerDriveTable,active]

/-- The real swapped author rows have literally the old signed
drive's state, head motions and old writes, including the final
cell's paid advance. Only the outer chosen guide differs. -/
theorem texEpochGuidePaintProjects {a b k r : Nat}
    (D : (Fin (k+1)→Bool) ≃ Fin r) (hr : 0<r) (phase : Fin 4)
    (lo hi : Fin a→Bool) (lastPass : Bool) :
    TexEpochGuideRowsProject hr
      (signedRulerDriveTable (b:=b) hi .right .right (!lastPass))
      (rulerSwapTable (texSlotNavPaintPassTable
        (texEpochInitialWindowGuidePut D hr phase) lo hi .right true lastPass)) := by
  intro q x y
  have held (l h : Bool) :
      stationarySlotOld (texEpochRecordGuidePos hr) (texEpochInitialWindowGuidePut D hr phase y l h)=
      stationarySlotOld (texEpochRecordGuidePos hr) y :=
    (texEpochInitialWindowGuidePutFields D hr phase y l h).2.2
  by_cases active : q=0
  · cases lastPass <;> by_cases final : hi x=true <;>
      simp [rulerSwapTable,texSlotNavPaintPassTable,signedRulerDriveTable,active,final,held]
  · simp [rulerSwapTable,texSlotNavPaintPassTable,signedRulerDriveTable,active]

theorem texEpochGuidePairProjects {a b k r : Nat}
    (D : (Fin (k+1)→Bool) ≃ Fin r) (hr : 0<r) (phase : Fin 4)
    (lo hi : Fin a→Bool) (lastPass : Bool) :
    TexEpochGuideRowsProject hr
      (signedRulerSweepPair (b:=b) lo hi .right .stay (!lastPass) false)
      (texEpochInitialWindowGuidePair (b:=b) D hr phase lo hi lastPass) := by
  unfold signedRulerSweepPair texEpochInitialWindowGuidePair
  apply texEpochGuideRowsProjectSplice
  · exact texEpochGuidePaintProjects D hr phase lo hi lastPass
  · exact texEpochGuideSignedEchoProjects hr lo .left .stay false

/-- These phase choices are finite controller constants, not
runtime addresses. The seventh short stroke starts at W+6m. -/
def texEpochWindowStrokePhase (j : Nat) : Fin 4 :=
  if j=0 then 0 else if j=1 then 1 else if j=6 then 2 else 3

def texEpochGuidedForwardPairs {a b k r : Nat}
    (D : (Fin (k+1)→Bool) ≃ Fin r) (hr : 0<r) (lo hi : Fin a→Bool) :
    (n : Nat)→Table (4*(n+1)) a (TexEpochRecordGuideSize r*b)
  | 0 => texEpochInitialWindowGuidePair D hr (texEpochWindowStrokePhase 0) lo hi false
  | n+1 => phaseSpliceTable (texEpochGuidedForwardPairs D hr lo hi n)
      (texEpochInitialWindowGuidePair D hr (texEpochWindowStrokePhase (n+1)) lo hi false)
      ⟨4*(n+1)-1, Nat.sub_lt (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos n)) (by decide : 0<1)⟩ (0:Fin 4)

def texEpochGuidedLocalPlacement {a b k r : Nat}
    (D : (Fin (k+1)→Bool) ≃ Fin r) (hr : 0<r) (lo hi : Fin a→Bool) :
    (n : Nat)→Table (4*(n+1)) a (TexEpochRecordGuideSize r*b)
  | 0 => texEpochInitialWindowGuidePair D hr (texEpochWindowStrokePhase 0) lo hi true
  | n+1 => phaseSpliceTable (texEpochGuidedForwardPairs D hr lo hi n)
      (texEpochInitialWindowGuidePair D hr (texEpochWindowStrokePhase (n+1)) lo hi true)
      ⟨4*(n+1)-1, Nat.sub_lt (Nat.mul_pos (by decide : 0<4) (Nat.succ_pos n)) (by decide : 0<1)⟩ (0:Fin 4)

theorem texEpochGuidedForwardPairsProject {a b k r : Nat}
    (D : (Fin (k+1)→Bool) ≃ Fin r) (hr : 0<r) (lo hi : Fin a→Bool) (n : Nat) :
    TexEpochGuideRowsProject hr (texFixedForwardPairs (b:=b) lo hi n)
      (texEpochGuidedForwardPairs D hr lo hi n) := by
  induction n with
  | zero => exact texEpochGuidePairProjects D hr (texEpochWindowStrokePhase 0) lo hi false
  | succ n ih =>
    rw [texFixedForwardPairs,texEpochGuidedForwardPairs]
    apply texEpochGuideRowsProjectSplice
    · exact ih
    · exact texEpochGuidePairProjects D hr (texEpochWindowStrokePhase (n+1)) lo hi false

theorem texEpochGuidedLocalPlacementProject {a b k r : Nat}
    (D : (Fin (k+1)→Bool) ≃ Fin r) (hr : 0<r) (lo hi : Fin a→Bool) (n : Nat) :
    TexEpochGuideRowsProject hr (texFixedLocalPlacementBank (b:=b) lo hi n)
      (texEpochGuidedLocalPlacement D hr lo hi n) := by
  cases n with
  | zero => exact texEpochGuidePairProjects D hr (texEpochWindowStrokePhase 0) lo hi true
  | succ n =>
    rw [texFixedLocalPlacementBank,texEpochGuidedLocalPlacement]
    apply texEpochGuideRowsProjectSplice
    · exact texEpochGuidedForwardPairsProject D hr lo hi n
    · exact texEpochGuidePairProjects D hr (texEpochWindowStrokePhase (n+1)) lo hi true

end TwoTapes.Physical.Preparation

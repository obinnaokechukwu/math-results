module
public import WindowTexActualEpochMirrorToStationaryLeft
public import WindowTexActualEnlargedFirstSignGuideCustodyMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual final read-only back8 after initial trailing W deposit.
The real independently authored W-left and D-left are transported
by actual recordLeft equality from the predecessor. Both physical
heads/tapes and measured original return clock are explicit. -/
theorem texActualEnlargedInitialBack8MeasuredMaterial {a b r : Nat}
    (hg : 0<r) (c : Configuration 2 a (TexEpochRecordGuideSize r*b))
    (entry : c.state=0) (Dp : Int) (L m : Nat) (mp : 0<m) (two : 2*m≤L)
    (pose : c.headB=Dp+Int.ofNat (4*L+1)+Int.ofNat (6*m))
    (prior : Int→Fin (TexEpochRecordGuideSize r*b))
    (dLeft : ∀ i≤4*L,texEpochRecordLeftRead hg (prior (Dp+Int.ofNat i))=decide (i=0))
    (wLeft : ∀ i<6*m,texEpochRecordLeftRead hg (prior (Dp+Int.ofNat (4*L+1+i)))=decide (i=0))
    (held : ∀ z,texEpochRecordLeftRead hg (c.tapeB z)=texEpochRecordLeftRead hg (prior z))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤4*L+1+6*m,ownsB (Dp+Int.ofNat i)) :
    ReadOnlyBankRun (texEpochActualMirrorToStationaryLeftTable (a:=a) (b:=b) hg)
      (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 (phaseSpliceOldCfg 2 c)))
      (6*m+4*L+3) 7 c.headA Dp ownsA ownsB ∧ (6*m+4*L+3)≤9*L := by
  have atHigh : c.headB=Dp+Int.ofNat (4*L+1+6*m) := by
    rw [pose,Int.add_assoc]
    exact congrArg (fun z : Int=>Dp+z) (Int.ofNat_add_ofNat (4*L+1) (6*m))
  have measured:=texEpochActualMirrorToStationaryLeft hg c Dp L (6*m) (by omega)
    entry atHigh (fun i h=>(held _).trans (wLeft i h))
    (fun i h=>(held _).trans (dLeft i h)) ownsA ownsB park lease
  exact ⟨measured,by omega⟩

end TwoTapes.Physical.Preparation

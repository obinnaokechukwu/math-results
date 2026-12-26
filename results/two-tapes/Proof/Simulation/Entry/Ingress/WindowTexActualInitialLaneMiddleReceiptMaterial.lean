module
public import WindowTexActualSelectedAnyLaneAfterBroadcastThroughHighMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact actual middle four finite banks from the attained broadcast. All outputs are deterministic literal local runs. -/
structure TexActualInitialLaneMiddleTraceMaterial (k a b : Nat) where
  seed : Configuration 10 a b
  clean : Table 4 a b
  cleanPaid : Nat
  sign : Table (19+k) a b
  signPaid : Nat
  high : Table 8 a b
  highPaid : Nat
  advance : Table 4 a b
  advancePaid : Nat

namespace TexActualInitialLaneMiddleTraceMaterial

def cleanSeed {k a b : Nat} (F : TexActualInitialLaneMiddleTraceMaterial k a b) : Configuration 4 a b := phaseSpliceView 0 F.seed
def cleaned {k a b : Nat} (F : TexActualInitialLaneMiddleTraceMaterial k a b) : Configuration 4 a b := run F.clean F.cleanSeed F.cleanPaid
def signSeed {k a b : Nat} (F : TexActualInitialLaneMiddleTraceMaterial k a b) : Configuration (19+k) a b :=
  phaseSpliceView ⟨0,by omega⟩ F.cleaned
def signed {k a b : Nat} (F : TexActualInitialLaneMiddleTraceMaterial k a b) : Configuration (19+k) a b := run F.sign F.signSeed F.signPaid
def highSeed {k a b : Nat} (F : TexActualInitialLaneMiddleTraceMaterial k a b) : Configuration 8 a b := phaseSpliceView 0 F.signed
def highOut {k a b : Nat} (F : TexActualInitialLaneMiddleTraceMaterial k a b) : Configuration 8 a b := run F.high F.highSeed F.highPaid
def advanceSeed {k a b : Nat} (F : TexActualInitialLaneMiddleTraceMaterial k a b) : Configuration 4 a b := phaseSpliceView 0 F.highOut
def advanced {k a b : Nat} (F : TexActualInitialLaneMiddleTraceMaterial k a b) : Configuration 4 a b := run F.advance F.advanceSeed F.advancePaid
end TexActualInitialLaneMiddleTraceMaterial

theorem texActualInitialLaneMiddleTraceActualViewsMaterial {k a b : Nat} (F : TexActualInitialLaneMiddleTraceMaterial k a b) :
    F.highSeed=phaseSpliceView 0 (run F.sign F.signSeed F.signPaid) ∧
    F.advanceSeed=phaseSpliceView 0 (run F.high F.highSeed F.highPaid) := ⟨rfl,rfl⟩

structure TexActualInitialLaneMiddleReceiptMaterial {a b k r : Nat}
    (G : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r)
    (negative lastLane : Bool)
    (F : TexActualInitialLaneMiddleTraceMaterial k a (TexEpochRecordGuideSize r*b))
    (beforeB : Int→Fin (TexEpochRecordGuideSize r*b))
    (A1 Dp mirror sign : Int) (K m L : Nat) (ownsA ownsB : Int→Prop) : Prop where
  cleanCut : TexEpochMeasuredBankCut F.clean F.cleanSeed F.cleanPaid 3 ownsA ownsB
  cleanClock : F.cleanPaid≤(K+1)*L
  signCut : TexEpochMeasuredBankCut F.sign F.signSeed F.signPaid ⟨19+k-1,by omega⟩ ownsA ownsB
  signClock : F.signPaid≤(k+10+k+13)*L
  signA : F.signed.headA=A1
  signB : F.signed.headB=sign
  signAEcho : F.signed.tapeA=F.seed.tapeA
  cleanExterior : ∀ z,z≠mirror → F.cleaned.tapeB z=F.seed.tapeB z
  cleanRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (F.cleaned.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (F.seed.tapeB z)
  cleanClear : lastLane=true → texEpochRecordLeftRead hg (F.cleaned.tapeB mirror)=false ∧
    ∀ j,texEpochLaneGuideRead G hg (F.cleaned.tapeB mirror) j=false
  cleanEcho : lastLane=false → F.cleaned.tapeB=F.seed.tapeB
  signRead : texEpochLaneGuideRead G hg (F.signed.tapeB sign) (Fin.last k)=negative
  signExterior : ∀ z,z≠sign → F.signed.tapeB z=F.cleaned.tapeB z
  signOther : ∀ z,∀ i,i≠Fin.last k → texEpochLaneGuideRead G hg (F.signed.tapeB z) i=texEpochLaneGuideRead G hg (F.cleaned.tapeB z) i
  signLeft : ∀ z,texEpochRecordLeftRead hg (F.signed.tapeB z)=texEpochRecordLeftRead hg (F.cleaned.tapeB z)
  signRaw : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (F.signed.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (F.cleaned.tapeB z)
  highCut : TexEpochMeasuredBankCut F.high F.highSeed F.highPaid 7 ownsA ownsB
  highClock : F.highPaid≤(k+11)*L
  advanceCut : TexEpochMeasuredBankCut F.advance F.advanceSeed F.advancePaid 3 ownsA ownsB
  advanceClock : F.advancePaid≤(K+1)*L
  highA : F.advanced.headA=A1+Int.ofNat (K*m)
  highB : F.advanced.headB=Dp
  highAEcho : F.advanced.tapeA=F.seed.tapeA
  highBEcho : F.advanced.tapeB=F.highOut.tapeB
  highChart : ∀ i≤4*L,texEpochLaneGuideRead G hg (F.advanced.tapeB (Dp+Int.ofNat i)) (Fin.last k)=decide (i=4*L)
  highHeld : ∀ z,stationarySlotOld (texEpochRecordGuidePos hg) (F.advanced.tapeB z)=stationarySlotOld (texEpochRecordGuidePos hg) (F.signed.tapeB z) ∧
    texEpochRecordLeftRead hg (F.advanced.tapeB z)=texEpochRecordLeftRead hg (F.signed.tapeB z) ∧
    ∀ l : Fin (k+1),l≠Fin.last k → texEpochLaneGuideRead G hg (F.advanced.tapeB z) l=texEpochLaneGuideRead G hg (F.signed.tapeB z) l
  highExterior : ∀ z,(∀ i≤4*L,z≠Dp+Int.ofNat i) → F.advanced.tapeB z=F.signed.tapeB z
  highStationRaw : ∀ i≤4*L,stationarySlotOld (texEpochRecordGuidePos hg) (F.advanced.tapeB (Dp+Int.ofNat i))=
    stationarySlotOld (texEpochRecordGuidePos hg) (beforeB (Dp+Int.ofNat i))
  highStationLeft : ∀ i≤4*L,texEpochRecordLeftRead hg (F.advanced.tapeB (Dp+Int.ofNat i))=decide (i=0)

end TwoTapes.Physical.Preparation

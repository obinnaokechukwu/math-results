module
public import WindowTexActualMovingStageObserversMaterial
public import WindowPhysicalReadOnlyBankAppend
public import WindowUnarySignedRulerDrive
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual current selected raw whole-slot origin reader. This
is the protected navigation-plane origin, not an obsolete
post-child short ruler and not the temporary staging cap. -/
def texActualSelectedInitialSlotOriginMaterial {p a : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (w : Fin (TexActualSuccessShiftA p a)) : Bool :=
  texSelectedAllocatorRawOrigin h0 (texActualMovingStageNavReadMaterial hN hw ha hA hp w)

theorem texActualSelectedInitialSlotOriginFactorsMaterial {p a : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (x y : Fin (TexActualSuccessShiftA p a))
    (held : texEpochIncomingSlotProtected (h:=TexActualDetectorDeepRawA a) hp x=
      texEpochIncomingSlotProtected hp y) :
    texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp x=
    texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp y :=
  congrArg (texSelectedAllocatorRawOrigin h0)
    (texActualMovingStageObserversHeldMaterial hN hw ha hA hp x y held).2.1

/-- Actual local A-only origin rewind on measured protected
navigation. Every visited prefix is leased. The terminal
is a physically observed old origin, not supplied distance. -/
theorem texActualSelectedInitialSlotStageRewindMaterial {p a b : Nat}
    (h0 : 0<a) (hN : 0<ConsumedPackedB a) (hw : 0<UnitRulerB (ConsumedPackedB a))
    (ha : 0<ConsumedPackedA (UnitRulerB (ConsumedPackedB a)))
    (hA : 0<TexActualDetectorDeepRawA a) (hp : 0<p)
    (c : Configuration 2 (TexActualSuccessShiftA p a) b)
    (A1 : Int) (span : Nat) (entry : c.state=0) (atHigh : c.headA=A1+Int.ofNat span)
    (chart : ∀ i≤span,texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp
      (c.tapeA (A1+Int.ofNat i))=decide (i=0))
    (ownsA ownsB : Int→Prop) (lease : ∀ i≤span,ownsA (A1+Int.ofNat i)) (park : ownsB c.headB) :
    ReadOnlyBankRun (signedRulerDriveTable (b:=b)
      (texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp) .left .stay false)
      c (span+1) 1 A1 c.headB ownsA ownsB := by
  let origin := texActualSelectedInitialSlotOriginMaterial h0 hN hw ha hA hp
  have addr (i : Nat) (hi : i<span+1) :
    signedRulerAddress c.headA .left i=A1+Int.ofNat (span-i) := by
    rw [atHigh]
    simp only [signedRulerAddress,Motion.delta,Int.ofNat_eq_natCast]
    omega
  have seen (i : Nat) (hi : i<span+1) :
      origin (c.tapeA (signedRulerAddress c.headA .left i))=decide (i+1=span+1) := by
    rw [addr i hi]
    exact (chart _ (Nat.sub_le _ _)).trans (decide_eq_decide.mpr (by omega))
  have aLease (i : Nat) (hi : i<span+1) : ownsA (signedRulerAddress c.headA .left i) := by
    rw [addr i hi]
    exact lease _ (Nat.sub_le _ _)
  have bLease (i : Nat) (_ : i≤(if false then span+1 else span+1-1)) :
      ownsB (signedRulerAddress c.headB .stay i) := by simpa [signedRulerAddress,Motion.delta] using park
  obtain ⟨early,done,visits⟩:=signedRulerDriveRun origin .left .stay false c (span+1)
    (by omega) entry seen ownsA ownsB aLease bLease
  refine ⟨?_,?_,visits⟩
  · intro t ht bad
    rw [early t ht] at bad
    exact (by decide : (0:Fin 2)≠1) bad
  · rw [done]
    have address : signedRulerAddress c.headA .left (span+1-1)=A1 := by
      rw [addr _ (by omega)]
      simp
    rw [address]
    simp [signedRulerAddress,Motion.delta]

end TwoTapes.Physical.Preparation

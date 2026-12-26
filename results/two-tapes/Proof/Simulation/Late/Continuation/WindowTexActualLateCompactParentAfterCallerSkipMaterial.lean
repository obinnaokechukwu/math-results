module
public import WindowTexOriginalCallerSkipSplice
public import WindowTexDirectSuffixActuallyReachesStationaryRecordLeft
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal compact caller skip after the actual edge Bc-1. The
one caller-opcode echo-left goes to Bc-2 before the parent guide
is tested. The parent seek starts one cell lower, so the old
total invoice is unchanged: one paid skip replaces one seek tick. -/
theorem texActualLateCompactParentAfterCallerSkipMaterial {n a b:Nat}
    (edge:Table n a b) (handoff:Fin n) (c:Configuration n a b) (edgePaid:Nat)
    (Aj Bp Bc:Int) (s:Nat) (sPos:0<s)
    (parentHome parentLast:Fin b→Bool) (parentSpan:Bp≤Bc-2)
    (homeChart:∀ z,Bp≤z→z≤Bc-2→parentHome (c.tapeB z)=decide (z=Bp))
    (parentChart:∀ i<s,parentLast (c.tapeB (Bp+Int.ofNat i))=decide (i+1=s))
    (ownsA ownsB:Int→Prop) (park:ownsA Aj)
    (parentLease:∀ z,Bp≤z → z≤Bc-2 → ownsB z)
    (parentRead:∀ i≤s,ownsB (Bp+Int.ofNat i))
    (first:ReadOnlyBankRun edge c edgePaid handoff Aj (Bc-1) ownsA ownsB) :
    let inlet:=texDirectSuffixStationaryInletTable (a:=a) parentHome parentLast
    let T:=texOriginalCallerSkipSplice edge inlet handoff (0:Fin 3)
    let seek:=(Bc-2-Bp).toNat+1
    ReadOnlyBankRun T (phaseSpliceOldCfg 3 c) (edgePaid+1+(seek+s))
      (phaseSpliceNewMode n (2:Fin 3)) Aj (Bp+Int.ofNat s) ownsA ownsB := by
  intro inlet T seek
  let y:Configuration 3 a b:=⟨0,c.tapeA,c.tapeB,Aj,Bc-2⟩
  have cast : Int.ofNat (Bc-2-Bp).toNat=Bc-2-Bp := Int.toNat_of_nonneg (by omega)
  have point (i:Nat) : signedRulerAddress y.headB .left i=Bc-2-Int.ofNat i := by
    change Bc-2+(-1)*Int.ofNat i=_
    omega
  have target : signedRulerAddress y.headB .left (seek-1)=Bp := by
    rw [point,show seek-1=(Bc-2-Bp).toNat by dsimp [seek],cast]
    omega
  have range (i:Nat) (hi:i<seek) : Bp≤signedRulerAddress y.headB .left i ∧ signedRulerAddress y.headB .left i≤Bc-2 := by
    have cap : Int.ofNat i≤Int.ofNat (Bc-2-Bp).toNat := Int.ofNat_le.mpr (by dsimp [seek] at hi; omega)
    rw [cast] at cap
    rw [point]
    have nonneg : 0≤Int.ofNat i := Int.natCast_nonneg _
    omega
  have guides (i:Nat) (hi:i<seek) : parentHome (y.tapeB (signedRulerAddress y.headB .left i))=decide (i+1=seek) := by
    have keep : parentHome (y.tapeB (signedRulerAddress y.headB .left i))=decide (signedRulerAddress y.headB .left i=Bp) :=
      homeChart _ (range i hi).1 (range i hi).2
    apply keep.trans
    apply decide_eq_decide.mpr
    rw [point]
    constructor
    · intro atHome
      have eq : Int.ofNat i=Int.ofNat (Bc-2-Bp).toNat := by rw [cast]; omega
      have same := Int.ofNat_inj.mp eq
      change i+1=(Bc-2-Bp).toNat+1
      omega
    · intro stop
      have same : i=(Bc-2-Bp).toNat := by dsimp [seek] at stop; omega
      rw [same,cast]
      omega
  obtain ⟨early,hit,visits⟩:=texDirectSuffixActuallyReachesStationaryRecordLeft parentHome parentLast y
    Bp seek s (Nat.succ_pos _) sPos rfl target guides parentChart ownsA ownsB park
      (fun i hi=>parentLease _ (range i hi).1 (range i hi).2) parentRead
  have third : ReadOnlyBankRun inlet y (seek+s) 2 Aj (Bp+Int.ofNat s) ownsA ownsB := ⟨early,hit,visits⟩
  have inletSeed : y=⟨0,c.tapeA,c.tapeB,Aj,(Bc-1)-1⟩ := by
    change (⟨0,c.tapeA,c.tapeB,Aj,Bc-2⟩ : Configuration 3 a b)=⟨0,c.tapeA,c.tapeB,Aj,(Bc-1)-1⟩
    have eq : Bc-2=(Bc-1)-1 := by omega
    rw [eq]
  rw [inletSeed] at third
  exact texOriginalCallerSkipSpliceMeasured edge inlet c edgePaid (seek+s) handoff 0 2 Aj (Bc-1) Aj
    (Bp+Int.ofNat s) ownsA ownsB first third

end TwoTapes.Physical.Preparation

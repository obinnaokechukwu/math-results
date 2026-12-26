module
public import WindowTexActualMovingPostWritebackFromWallMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real outer slot flag is one of the protected incoming-slot
fields preserved by measured writeback, including the temporary
slot-one window cap. Therefore the scanner after the actual
nonlast failed branch sees precisely the already-authored emitted
prefix and its first nonemitted slot. No fresh post-writeback flag
chart is assumed. -/
theorem texActualFailedSuffixFlagsFromWritebackCustodyMaterial {p a:Nat}
    (hp:0<p) (A1:Int) (m K n:Nat) (mp:0<m)
    (base after:Int→Fin (TexActualSuccessShiftA p a))
    (cap:∀ t≤6*m,texEpochSlotOneWindowCap (base (A1+Int.ofNat t))=decide (t=6*m))
    (flags:∀ i≤n,texEpochSlotOneWindowCap (base (A1+Int.ofNat ((1+i)*(K*m))))=decide (i=n))
    (held:∀ z,texEpochIncomingSlotProtected hp (after z)=texEpochIncomingSlotProtected hp (base z)) :
    ∀ i≤1+n,texEpochSlotOneWindowCap (after (A1+Int.ofNat (i*(K*m))))=decide (i=1+n) := by
  have sameCap (z:Int) : texEpochSlotOneWindowCap (after z)=texEpochSlotOneWindowCap (base z) := by
    have bit:=congrArg (fun v=>v.2.2) (held z)
    change texOriginalDirectEndpointBit
      (texOriginalDirectActualAFieldOrder hp (after z))=
      texOriginalDirectEndpointBit (texOriginalDirectActualAFieldOrder hp (base z)) at bit
    rw [texOriginalDirectActualAFieldOrderEndpoint,texOriginalDirectActualAFieldOrderEndpoint] at bit
    exact congrArg (fun w:Fin 2=>decide (w=1)) bit
  intro i hi
  refine (sameCap _).trans ?_
  by_cases zero:i=0
  · subst i
    have root : texEpochSlotOneWindowCap (base (A1+Int.ofNat 0))=false := by
      have h:=cap 0 (Nat.zero_le _)
      rw [decide_eq_false (by omega:0≠6*m)] at h
      exact h
    rw [Nat.zero_mul]
    exact root.trans (decide_eq_false (by omega)).symm
  · let t:=i-1
    have idx : 1+t=i := by dsimp [t]; omega
    have h:=flags t (by omega)
    rw [idx] at h
    have eq : decide (t=n)=decide (i=1+n) := decide_eq_decide.mpr ⟨fun eq=>by omega,fun eq=>by omega⟩
    exact h.trans eq

end TwoTapes.Physical.Preparation

module
public import WindowTexParentFirstDirectReturnAuthor
public import WindowUnaryPackedBSeed
public import WindowPhysicalConservativePhaseSplice

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Graft the original numeric first-direct return instruction onto
the actual post-header caller at Bc. The return code occupies a
dedicated outer B digit over the literal child header and nested records.
The old caller is lifted from its original seed, not at an imaginary cut. -/
theorem texActualPositiveFirstReturnAuthorGraft {q a b : Nat} (hb : 0<b)
    (T : Table q a b) (seed : Configuration q a b) (tags : Int → Fin 4)
    (cut : Nat) (gate : Fin q) (Bc : Int)
    (hit : (run T seed cut).state=gate)
    (past : ∀ t<cut, (run T seed t).state≠gate)
    (atChild : (run T seed cut).headB=Bc)
    (ownsA ownsB writeReturn : Int → Prop)
    (ownA : ownsA (run T seed cut).headA) (ownChild : ownsB Bc) (ownRet : ownsB (Bc-1))
    (writeRet : writeReturn (Bc-1)) :
    let lifted := packedBFieldLiftTable T hb
    let wideSeed := packedBFieldSeed hb tags seed
    let before := run lifted wideSeed
    let author := texParentFirstDirectAuthor hb
    let R := run (phaseSpliceTable lifted author gate (0 : Fin 3)) (phaseSpliceOldCfg 3 wideSeed)
    let x := run T seed cut
    let out := R (cut+2)
    (∀ t≤cut, R t=phaseSpliceOldCfg 3 (before t)) ∧
    (∀ t<cut+2, (R t).state≠phaseSpliceNewMode q (2 : Fin 3)) ∧
    out.state=phaseSpliceNewMode q (2 : Fin 3) ∧
    out.headA=x.headA ∧ out.headB=Bc ∧ out.tapeA=x.tapeA ∧
    (∀ z, unitRulerOld hb (out.tapeB z)=x.tapeB z) ∧
    (∀ z, z≠Bc-1 → out.tapeB z=(before cut).tapeB z) ∧
    unitRulerBits (out.tapeB (Bc-1))=texFirstDirectReturnCode := by
  intro lifted wideSeed before author R x out
  have project (t : Nat) : packedBFieldProject hb (before t)=run T seed t :=
    packedBFieldOriginalTrace T hb tags seed t
  have modes (t : Nat) : (before t).state=(run T seed t).state :=
    congrArg (fun p : Configuration q a b => p.state) (project t)
  have hit' : (before cut).state=gate := (modes cut).trans hit
  have past' (t : Nat) (ht : t<cut) : (before t).state≠gate := by
    rw [modes]
    exact past t ht
  let v := phaseSpliceView (0 : Fin 3) (before cut)
  have headA : v.headA=x.headA :=
    congrArg (fun p : Configuration q a b => p.headA) (project cut)
  have headB : v.headB=Bc :=
    (congrArg (fun p : Configuration q a b => p.headB) (project cut)).trans atChild
  have tapeA : v.tapeA=x.tapeA :=
    congrArg (fun p : Configuration q a b => p.tapeA) (project cut)
  have tapeB (z : Int) : unitRulerOld hb (v.tapeB z)=x.tapeB z :=
    congrArg (fun p : Configuration q a b => p.tapeB z) (project cut)
  have grantA : ownsA v.headA := by rw [headA]; exact ownA
  obtain ⟨one,_,_,_,_,_,two,backA,backB,keepA,_,keepB,exterior,code⟩ :=
    texParentFirstDirectAuthorMeasured hb v Bc rfl headB ownsA ownsB writeReturn
      grantA ownChild ownRet writeRet
  have splice := runPhaseSpliceAtFirst lifted author gate (0 : Fin 3) wideSeed cut hit' past'
  have prefixRun (t : Nat) (ht : t≤cut) : R t=phaseSpliceOldCfg 3 (before t) := splice.1 t ht
  have plusOne : R (cut+1)=phaseSpliceNewCfg q (run author v 1) := splice.2 0
  have plusTwo : out=phaseSpliceNewCfg q (run author v 2) := splice.2 1
  refine ⟨prefixRun,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    by_cases old : t≤cut
    · rw [prefixRun t old]
      intro impossible
      have value := congrArg Fin.val impossible
      change (before t).state.val=q+2 at value
      have bounded := (before t).state.isLt
      omega
    · have clock : t=cut+1 := by omega
      rw [clock,plusOne]
      change phaseSpliceNewMode q (run author v 1).state≠phaseSpliceNewMode q (2 : Fin 3)
      have mode : (run author v 1).state=1 := one
      rw [mode]
      intro impossible
      have value := congrArg Fin.val impossible
      change q+1=q+2 at value
      omega
  · rw [plusTwo]
    exact congrArg (phaseSpliceNewMode q) two
  · rw [plusTwo]
    exact backA.trans headA
  · rw [plusTwo]
    exact backB
  · rw [plusTwo]
    exact keepA.trans tapeA
  · intro z
    rw [plusTwo]
    exact (keepB z).trans (tapeB z)
  · intro z hz
    rw [plusTwo]
    exact exterior z hz
  · rw [plusTwo]
    exact code

end TwoTapes.Physical.Preparation

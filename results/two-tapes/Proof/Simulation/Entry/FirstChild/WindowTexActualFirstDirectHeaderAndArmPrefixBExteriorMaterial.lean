module
public import WindowTexActualLateDirectBExteriorBelowWritesMaterial
public import WindowTexActualPositiveHeaderCodeExitElevenMaterial
public import WindowTexActualLatePositiveParentDonorPrefixBEchoMaterial
public import WindowTexOriginalFirstDirectActuallyEntersBc
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal actual first B-right arm, wholly read-only B on every
paid prefix (not just the right-guide landing). -/
theorem texActualFirstDirectArmWholeBEchoMaterial {a b:Nat} (guide:Fin b → Bool)
    (c:Configuration 4 a b) (t:Nat):
    (run (texOriginalFirstDirectReadOnlyEnterBc guide) c t).tapeB=c.tapeB:=by
  have rows:∀ q (x:Fin a) (y:Fin b), (texOriginalFirstDirectReadOnlyEnterBc guide q x y).writeB=y:=by
    unfold texOriginalFirstDirectReadOnlyEnterBc
    intro q x y
    exact (texActualLateBranchSpliceWriteCustodyMaterial (n:=2) (m:=2) _ _ _ _ (fun (_:Fin a)=>()) id
      (fun q x y=>by unfold texOriginalRetainedSeekParentRight; split <;> exact ⟨rfl,rfl⟩)
      (fun q x y=>by split <;> exact ⟨rfl,rfl⟩) q x y).2
  funext z
  exact (texActualLateProjectedRowRunCustodyMaterial (texOriginalFirstDirectReadOnlyEnterBc guide)
    (fun (_:Fin a)=>()) id (fun q x y=>⟨rfl,rows q x y⟩) c t).2 z

/-- The actual first header11 and code1 author stays in the literal
child header/right-call cell interval. Its independently measured
lower-coordinate lease derives the same whole parent B exterior. -/
theorem texActualFirstDirectHeaderElevenPrefixBExteriorMaterial {a b r:Nat}
    (hb:0<b) (hr:0<TexChildHeaderAlphabet b) (gr:0<r) (low high:Fin a → Bool)
    (c:Configuration 2 a (r*UnitRulerB (TexChildHeaderAlphabet b))) (e:Nat) (pos:0<e) (entry:c.state=0)
    (chart:∀ i<e,low (c.tapeA (c.headA+Int.ofNat i))=decide (i=0)∧
      high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=e))
    (cutoff:Int) (below:cutoff≤c.headB-1) :
    let H:=texChildHeaderPackedWriter hb
    let raw:=texActualPositiveHeaderSixMaterial hb low high
    let head:=packedBFieldLiftTable raw hr
    let op:Table 3 a (UnitRulerB (TexChildHeaderAlphabet b)):=texParentFirstDirectAuthor hr
    let headCode:=texOriginalFixedGuidePlaneOldTable gr (phaseSpliceTable head op (5:Fin 6) (0:Fin 3))
    let lastB:=fun w:Fin (r*UnitRulerB (TexChildHeaderAlphabet b))=>H.last (unitRulerOld hr (stationarySlotOld gr w))
    let T:=phaseSpliceTable headCode (unaryBHeaderExitTable lastB) (phaseSpliceNewMode 6 (2:Fin 3)) (0:Fin 2)
    let seed:=phaseSpliceOldCfg 2 (phaseSpliceOldCfg 3 (phaseSpliceOldCfg 4 c))
    let paid:=e+(e+e)+2+e
    ∀ t≤paid,∀ z,z<cutoff → (run T seed t).tapeB z=c.tapeB z:=by
  intro H raw head op headCode lastB T seed paid
  have atChild:cutoff≤c.headB:=by omega
  have corridor (i:Nat):cutoff≤c.headB+Int.ofNat i:=
    atChild.trans (Int.le_add_of_nonneg_right (Int.natCast_nonneg _))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,visits⟩:=
    texActualPositiveHeaderCodeExitElevenMaterial hb hr gr low high c e pos entry chart
      (fun _=>True) (fun z=>cutoff≤z) (fun _=>True) (fun _=>True)
      (fun _ _=>True.intro) (fun i _=>⟨corridor i,True.intro⟩)
      True.intro atChild below True.intro (fun i _=>corridor i)
  exact texActualLateDirectBExteriorBelowWritesMaterial T seed paid cutoff
    (fun t ht=>Or.inl ((visits t ht.le).2))
end TwoTapes.Physical.Preparation

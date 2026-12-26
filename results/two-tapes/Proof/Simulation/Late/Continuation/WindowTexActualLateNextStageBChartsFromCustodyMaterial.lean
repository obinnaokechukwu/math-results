module
public import WindowTexActualConcreteMovingSuccessCounterFactorsMaterial
public import WindowTexActualR6LateNextShortAtReachedBranchMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual next late-direct stage B observations are read from
the current physical tape. Native selected counter oldWord
preserves the original Bp/short bits; the true raw parent header
custody preserves the header and corrected shelf. Actual current
arithmetic delimiters give the physical high marker. No future
stage chart is supplied. -/
theorem texActualLateNextStageBChartsFromCustodyMaterial {p b g:Nat}
    (hg:0<g) (h0:0<2*b) (hc:0<TexFixedArithBase b)
    (hb:0<ConsumedPackedB (TexFixedArithBase b)) (hp:0<p) (hB:0<TexFixedArithRaw b)
    (hd:0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr:0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (old reached:Int→Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (Bp Bc ALo B0:Int) (u m s e:Nat) (up:0<u) (strict:e≤s)
    (arithEnd:ALo+Int.ofNat (u-1)=Bc-2)
    (rawHeader:∀ i<s,reached (Bp+Int.ofNat i)=old (Bp+Int.ofNat i)) :
    let gr:=texEpochRecordGuidePos hg
    let F:=texActualOuterGuideSlotCounterLens gr (texFixedAllocatorLensWithAncestors h0 hc hb hp hB hd hr)
    (∀ z,F.oldWord (reached z)=F.oldWord (old z)) →
    (∀ i<u,F.hi (reached (ALo+Int.ofNat i))=decide (i+1=u)) →
    (∀ i<m,let w:=stationarySlotOld gr (old (B0+Int.ofNat i));
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m)) →
    (∀ z,Bp≤z → z≤Bc-1 → texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (old z)=
      if z=Bp ∨ z=Bc-1 then 1 else 0) →
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (old (Bp+Int.ofNat i))))=decide (i+1=s)) →
    (∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (old (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e)) →
    rulerHighBit (unitRulerBits (texFixedArithBRead hc hb hp hB hd hr (stationarySlotOld gr (reached (Bc-2)))))=true ∧
    (∀ i<m,let w:=stationarySlotOld gr (reached (B0+Int.ofNat i));
      rulerLowBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i=0) ∧
      rulerHighBit (unitRulerBits (texFixedSecondBRead hb hp hB hd hr w))=decide (i+1=m)) ∧
    (∀ z,Bp≤z → z≤Bc-1 → texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (reached z)=
      if z=Bp ∨ z=Bc-1 then 1 else 0) ∧
    (∀ i<s,(texChildHeaderPackedWriter hd).last (unitRulerOld hr (stationarySlotOld gr (reached (Bp+Int.ofNat i))))=decide (i+1=s)) ∧
    (∀ i<e,let w:=texFixedSecondFirstShortShelf hb hp hB hd hr (stationarySlotOld gr (reached (Bp+Int.ofNat i)));
      unaryShortShelfActive hb w=true ∧ unaryShortShelfFirst w=decide (i=0) ∧ unaryShortShelfLast w=decide (i+1=e)) := by
  intro gr F held arith short guide header corrected
  have factors:=texActualConcreteMovingSuccessCounterFactorsMaterial h0 hc hb hp hB hd hr hg
  let view:=fun w:Fin (TexEpochRecordGuideSize g*(8*(2*(p*(4*(4*(4*(4*(2*b)))))))))=>
    stationarySlotPayload (by decide:0<8) (stationarySlotOld gr w)
  let readGuide:=fun w=>decide (stationarySlotPayload (h:=4) (by decide:0<2) (view w)=1)
  let readLow:=fun w=>rulerLowBit (stationarySlotOld (h:=4) (by decide:0<2) (view w))
  let readHigh:=fun w=>rulerHighBit (stationarySlotOld (h:=4) (by decide:0<2) (view w))
  have guideSame (z:Int):
      decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (reached z)=(1:Fin 2))=
      decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (old z)=(1:Fin 2)) := by
    have l:=factors.1 (reached z)
    have r:=factors.1 (old z)
    exact l.trans ((congrArg readGuide (held z)).trans r.symm)
  have bitInjective (x y:Fin 2) (eq:decide (x=(1:Fin 2))=decide (y=(1:Fin 2))):x=y:=by
    revert eq
    revert x y
    decide
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h:=arith (u-1) (by omega)
    have stop:u-1+1=u:=by omega
    rw [arithEnd,decide_eq_true stop] at h
    exact h
  · intro i hi
    let z:=B0+Int.ofNat i
    have l:=factors.2.1 (reached z)
    have l0:=factors.2.1 (old z)
    have h:=factors.2.2.1 (reached z)
    have h0':=factors.2.2.1 (old z)
    exact ⟨(l.trans ((congrArg readLow (held z)).trans l0.symm)).trans (short i hi).1,
      (h.trans ((congrArg readHigh (held z)).trans h0'.symm)).trans (short i hi).2⟩
  · intro z lo hi
    exact (bitInjective _ _ (guideSame z)).trans (guide z lo hi)
  · intro i hi
    rw [rawHeader i hi]
    exact header i hi
  · intro i hi
    rw [rawHeader i (hi.trans_le strict)]
    exact corrected i hi

end TwoTapes.Physical.Preparation

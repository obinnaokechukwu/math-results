module
public import WindowTexActualR6StartupTerminalRetainingBankMaterial
public import WindowTexActualLaneGuideThreeReturnMaterial
public import WindowTexActualPositiveChildStartDecoderMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Explicit raw inner word size accepted by the actual packed child-header
decoder. This is not an assertion that an unavailable historical alias agrees. -/
abbrev TexActualR6DecoderRawBMaterial (p b : Nat) :=
  UnitRulerB (TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))

/-- Actual original R6 core finite-table body, preserving the original
old rows, mounting the literal terminal-retaining startup, then using
the same exact direct and suffix numeric ranges as R5.
Direct and suffix are fixed finite instruction tables, not executions.
Their true concrete factories still have to be supplied. -/
def texActualR6CoreBodyMaterial {q a b : Nat} (W : TexActualR6CoreWidthsMaterial)
    (old : Table q a b)
    (full : Table W.startupModes a b) (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a b) (H : Table 3 a b)
    (B : Table (2+(4*(W.blocks+2)+16)+3) a b)
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (direct suffix : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin b →
      Instruction (q+texActualR6CoreExtraMaterial W) a b) :
    Table (q+texActualR6CoreExtraMaterial W) a b :=
  let next := texActualR6CoreModeMaterial q W 14 ingressEntry
  let D := texActualR6StartupBankMaterial W full allocatorStop oldA H B next
  let fallback (z : Fin (texActualR6CoreExtraMaterial W)) (x : Fin a) (y : Fin b) :=
    if z.val < texActualR6CoreOffsetMaterial W 8 then direct z x y else suffix z x y
  texActualStaticContinuationMaterial old (texActualEpochStaticBankListFutureMaterial [D] fallback)

/-- Genuine original three-code dispatcher using the actual raw field decoder.
The two fixed parent returns use distinct repaint/moving/late bank addresses.
Zero stays the local reject until the actual outer epoch patch is applied. -/
def texActualR6CoreDispatchedRowsMaterial {q a p b r : Nat}
    (W : TexActualR6CoreWidthsMaterial) (gr : 0<r)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q a (r*TexActualR6DecoderRawBMaterial p b))
    (full : Table W.startupModes a (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a (r*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 a (r*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) a (r*TexActualR6DecoderRawBMaterial p b))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (direct suffix : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin (r*TexActualR6DecoderRawBMaterial p b) →
      Instruction (q+texActualR6CoreExtraMaterial W) a (r*TexActualR6DecoderRawBMaterial p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy) :
    Table (q+texActualR6CoreExtraMaterial W) a (r*TexActualR6DecoderRawBMaterial p b) :=
  let body := texActualR6CoreBodyMaterial W old full allocatorStop oldA H B ingressEntry direct suffix
  let child := texActualR6CoreModeMaterial q W 0 ⟨0,by
    change 0<W.startupModes+((2+3)+(2+(4*(W.blocks+2)+16)+3))
    omega⟩
  texActualLaneGuideThreeReturnRows gr body
    (texActualR6PreparedModeMaterial q W) child
    (texActualR6ReturnedModeMaterial q W) (texActualR6PeekModeMaterial q W)
    (texActualR6CoreModeMaterial q W 5 repaintStart) (texActualR6CoreModeMaterial q W 10 movingEntry)
    (texActualR6CoreModeMaterial q W 3 repaintStart) (texActualR6RejectModeMaterial q W)
    (texPositiveChildStartInReservedB hd hr)

theorem texActualR6CoreDispatchedPhysicalRowMaterial {q a p b r : Nat}
    (W : TexActualR6CoreWidthsMaterial) (gr : 0<r)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q a (r*TexActualR6DecoderRawBMaterial p b))
    (full : Table W.startupModes a (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a (r*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 a (r*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) a (r*TexActualR6DecoderRawBMaterial p b))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (direct suffix : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin (r*TexActualR6DecoderRawBMaterial p b) →
      Instruction (q+texActualR6CoreExtraMaterial W) a (r*TexActualR6DecoderRawBMaterial p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (i : Fin 23) (physical : i.val<18) (idx : Fin (texActualR6CoreRangeWidthMaterial W i.val))
    (x : Fin a) (y : Fin (r*TexActualR6DecoderRawBMaterial p b)) :
    texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
      (texActualR6CoreModeMaterial q W i idx) x y =
    texActualR6CoreBodyMaterial W old full allocatorStop oldA H B ingressEntry direct suffix
      (texActualR6CoreModeMaterial q W i idx) x y := by
  obtain ⟨awayPrep,awayRet,awayPeek,_,_⟩ := texActualR6CorePhysicalBankOutsideDispatchMaterial q W i physical idx
  simp only [texActualR6CoreDispatchedRowsMaterial,texActualLaneGuideThreeReturnRows,awayPrep,awayRet,awayPeek,ite_false]

theorem texActualR6CoreActualNonrootRowsMaterial {q a p b r : Nat}
    (W : TexActualR6CoreWidthsMaterial) (gr : 0<r)
    (hd : 0<2*(p*(UnitRulerB b))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (old : Table q a (r*TexActualR6DecoderRawBMaterial p b))
    (full : Table W.startupModes a (r*TexActualR6DecoderRawBMaterial p b))
    (allocatorStop : Fin W.startupModes)
    (oldA : Table 2 a (r*TexActualR6DecoderRawBMaterial p b))
    (H : Table 3 a (r*TexActualR6DecoderRawBMaterial p b))
    (B : Table (2+(4*(W.blocks+2)+16)+3) a (r*TexActualR6DecoderRawBMaterial p b))
    (ingressEntry : Fin (texActualR6CoreRangeWidthMaterial W 14))
    (direct suffix : Fin (texActualR6CoreExtraMaterial W) → Fin a → Fin (r*TexActualR6DecoderRawBMaterial p b) →
      Instruction (q+texActualR6CoreExtraMaterial W) a (r*TexActualR6DecoderRawBMaterial p b))
    (repaintStart : Fin (3+(W.slotFactor+11)+3)) (movingEntry : Fin W.movingCopy)
    (x : Fin a) (y : Fin (r*TexActualR6DecoderRawBMaterial p b)) :
    let S := texActualR6CoreDispatchedRowsMaterial W gr hd hr old full allocatorStop oldA H B ingressEntry direct suffix repaintStart movingEntry
    S (texActualR6ReturnedModeMaterial q W) x y = ⟨texActualR6PeekModeMaterial q W,x,y,.stay,.left⟩ ∧
    S (texActualR6PeekModeMaterial q W) x y =
      ⟨texActualThreeReturnResume (texActualR6CoreModeMaterial q W 5 repaintStart)
         (texActualR6CoreModeMaterial q W 10 movingEntry) (texActualR6CoreModeMaterial q W 3 repaintStart)
         (texActualR6RejectModeMaterial q W) (texActualLaneGuideCallerCode gr y),x,y,.stay,.right⟩ := by
  intro S
  have retNe : texActualR6ReturnedModeMaterial q W ≠ texActualR6PreparedModeMaterial q W :=
    texActualR6CoreModesDisjointMaterial q W 19 18 (by decide)
      ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩
  have peekNe : texActualR6PeekModeMaterial q W ≠ texActualR6PreparedModeMaterial q W :=
    texActualR6CoreModesDisjointMaterial q W 20 18 (by decide)
      ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩
  have peekRet : texActualR6PeekModeMaterial q W ≠ texActualR6ReturnedModeMaterial q W :=
    texActualR6CoreModesDisjointMaterial q W 20 19 (by decide)
      ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩ ⟨0,by change 0<1; exact Nat.zero_lt_succ 0⟩
  constructor
  · simp [S,texActualR6CoreDispatchedRowsMaterial,texActualLaneGuideThreeReturnRows,retNe]
  · simp [S,texActualR6CoreDispatchedRowsMaterial,texActualLaneGuideThreeReturnRows,peekNe,peekRet]

end TwoTapes.Physical.Preparation

module
public import WindowTexActualFirstIngressChildRecordColumnsMaterial
public import WindowTexActualSelectedArithmeticScaleMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The parent physical I1 column chart already identifies its real
mark in every lane. The selected child radius is no larger than the
parent radius, so the real lane center 2L is an admissible read
center. No new marker or future stage execution is assumed. -/
theorem texActualSelectedFirstStageCenteredIngressChartsMaterial {p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (E : Fin p≃TexOriginalLogicalRecord k g)
    (logical : TexActualVirtualRecordMaterial k g)
    (s : Nat) (Bp : Int)
    (parent : Int→Fin (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b)) :
    let L:=2^s
    let m:=2^texShortExponent s
    let center:=fun _ : Fin k=>2*L
    (∀ i<4*L+1,∀ j : Fin k,
      texActualSelectedRecordColumnMaterial hp hd hr hg E (parent (Bp+Int.ofNat s+Int.ofNat i)) j=
        (logical.data j (logical.head j+Int.ofNat i-Int.ofNat (2*L)),decide (i=2*L))) →
    0<m ∧ m≤L ∧ (∀ j,2*m≤center j) ∧ (∀ j,center j+2*m≤4*L) ∧
    ∀ j i,i≤4*L →
      (texSharedWindowLaneWord hp hd hh hr E (stationarySlotOld (texEpochRecordGuidePos hg)
        (parent ((Bp+Int.ofNat s)+Int.ofNat i))) j).2=decide (i=center j) := by
  intro L m center columns
  have mp : 0<m := Nat.two_pow_pos _
  have fit : m≤L := by
    change 2^texShortExponent s≤2^s
    exact Nat.pow_le_pow_right (by decide : 0<2) (Nat.sub_le _ _)
  refine ⟨mp,fit,?_,?_,?_⟩
  · intro j
    change 2*m≤2*L
    omega
  · intro j
    change 2*L+2*m≤4*L
    omega
  · intro j i hi
    have shared:=texActualSelectedColumnMatchesSharedWindowMaterial hp hd hh hr hg E
      (parent (Bp+Int.ofNat s+Int.ofNat i)) j
    have col:=columns i (Nat.lt_succ_of_le hi) j
    exact congrArg Prod.snd (shared.trans col)

end TwoTapes.Physical.Preparation

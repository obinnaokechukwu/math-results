module
public import WindowTexActualR6StaticBankLayoutMaterial
public import WindowTexActualR6FirstDirectIngressBankMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The actual once-allocated first-direct four-bank local index in
range 14 of the same revised R6 fixed table. The equality is only the
literal static width computed from the selected factory, never a
clock or a runtime execution premise. -/
def texActualR6FirstIngressLocalModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {k : Nat} (width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
    (i : Fin (texActualR6FirstDirectIngressModeCountMaterial k)) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 14 (Fin.cast width.symm i)

/-- The actual local producing row enters the appropriate reserved
dispatcher state directly. No write/motion changes and no additional
terminal tick. Nonterminal successors use the same literal range 14. -/
def texActualR6FirstIngressOutputModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {k : Nat} (width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
    (i : Fin (texActualR6FirstDirectIngressModeCountMaterial k)) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  match texActualR6FirstDirectIngressExitMaterial k
    (texActualR6PreparedModeMaterial q W) (texActualR6ZeroModeMaterial q W) i with
  | some next=>next
  | none=>texActualR6FirstIngressLocalModeMaterial q W width i

theorem texActualR6FirstIngressOutputModesMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {k : Nat} (width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k) :
    texActualR6FirstIngressOutputModeMaterial q W width (texActualR6FirstDirectPositiveTerminalMaterial k)=
      texActualR6PreparedModeMaterial q W ∧
    texActualR6FirstIngressOutputModeMaterial q W width (texActualR6FirstDirectZeroTerminalMaterial k)=
      texActualR6ZeroModeMaterial q W ∧
    (∀ i,i≠texActualR6FirstDirectPositiveTerminalMaterial k→i≠texActualR6FirstDirectZeroTerminalMaterial k→
      texActualR6FirstIngressOutputModeMaterial q W width i=texActualR6FirstIngressLocalModeMaterial q W width i) := by
  obtain ⟨pos,zero⟩:=texActualR6FirstDirectActualExitMapMaterial k
    (texActualR6PreparedModeMaterial q W) (texActualR6ZeroModeMaterial q W)
  refine ⟨?_,?_,?_⟩
  · unfold texActualR6FirstIngressOutputModeMaterial
    rw [pos]
  · unfold texActualR6FirstIngressOutputModeMaterial
    rw [zero]
  · intro i np nz
    simp only [texActualR6FirstIngressOutputModeMaterial,texActualR6FirstDirectIngressExitMaterial,np,nz,ite_false]

/-- Actual range-14 suffix overlay on a fixed finite fallback. It
contains the authentic four-bank local factory itself, with the
genuine producing terminal exits, not a supplied row/trace equality.
All other finite suffix indices are unchanged. -/
def texActualR6FirstIngressSuffixMaterial {q k a b : Nat} (W : TexActualR6CoreWidthsMaterial)
    (width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
    (C : TexActualR6FirstDirectFixedBanksMaterial k a b)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b) :
    Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b :=
  fun z x y=>
    if hit : texActualR6CoreOffsetMaterial W 14≤z.val ∧
      z.val<texActualR6CoreOffsetMaterial W 14+texActualR6CoreRangeWidthMaterial W 14 then
      let i : Fin (texActualR6FirstDirectIngressModeCountMaterial k):=
        ⟨z.val-texActualR6CoreOffsetMaterial W 14,by rw [←width]; omega⟩
      let row:=texActualR6FirstDirectFixedIngressTableMaterial C i x y
      ⟨texActualR6FirstIngressOutputModeMaterial q W width row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else rest z x y

theorem texActualR6FirstIngressSuffixExactRowMaterial {q k a b : Nat} (W : TexActualR6CoreWidthsMaterial)
    (width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
    (C : TexActualR6FirstDirectFixedBanksMaterial k a b)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin (texActualR6FirstDirectIngressModeCountMaterial k)) (x : Fin a) (y : Fin b) :
    let z : Fin (texActualR6CoreExtraMaterial W):=
      ⟨texActualR6CoreOffsetMaterial W 14+i.val,by
        have room:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 14 23 (by decide)
        change texActualR6CoreOffsetMaterial W 14+texActualR6CoreRangeWidthMaterial W 14≤texActualR6CoreExtraMaterial W at room
        have lt:=i.isLt
        rw [width] at room
        omega⟩
    let row:=texActualR6FirstDirectFixedIngressTableMaterial C i x y
    texActualR6FirstIngressSuffixMaterial W width C rest z x y=
      ⟨texActualR6FirstIngressOutputModeMaterial q W width row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have zv : z.val=texActualR6CoreOffsetMaterial W 14+i.val := rfl
  have within : texActualR6CoreOffsetMaterial W 14≤z.val ∧
      z.val<texActualR6CoreOffsetMaterial W 14+texActualR6CoreRangeWidthMaterial W 14 := by
    rw [zv,width]
    have lt:=i.isLt
    omega
  unfold texActualR6FirstIngressSuffixMaterial
  rw [dite_eq_left within]
  have index (ok : z.val-texActualR6CoreOffsetMaterial W 14<texActualR6FirstDirectIngressModeCountMaterial k) :
      (⟨z.val-texActualR6CoreOffsetMaterial W 14,ok⟩ : Fin (texActualR6FirstDirectIngressModeCountMaterial k))=i := by
    apply Fin.ext
    change z.val-texActualR6CoreOffsetMaterial W 14=i.val
    omega
  rw [index]

theorem texActualR6FirstIngressSuffixOutsideMaterial {q k a b : Nat} (W : TexActualR6CoreWidthsMaterial)
    (width : texActualR6CoreRangeWidthMaterial W 14=texActualR6FirstDirectIngressModeCountMaterial k)
    (C : TexActualR6FirstDirectFixedBanksMaterial k a b)
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z : Fin (texActualR6CoreExtraMaterial W))
    (outside : z.val<texActualR6CoreOffsetMaterial W 14 ∨
      texActualR6CoreOffsetMaterial W 14+texActualR6CoreRangeWidthMaterial W 14≤z.val) (x : Fin a) (y : Fin b) :
    texActualR6FirstIngressSuffixMaterial W width C rest z x y=rest z x y := by
  have no : ¬(texActualR6CoreOffsetMaterial W 14≤z.val ∧
      z.val<texActualR6CoreOffsetMaterial W 14+texActualR6CoreRangeWidthMaterial W 14) := by
    rcases outside with h|h <;> omega
  exact dite_eq_right no

end TwoTapes.Physical.Preparation

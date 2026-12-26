module
public import WindowTexActualR6CoreDispatchedRowsMaterial
public import WindowTexActualFirstReturnResetJoinMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The new actual K+11 reset occupies the first K+11 addresses of
the already reserved range 5. Its six spare addresses remain unused
and are not new modes. Both the old late range 3 and all other
physical range addresses remain unchanged. -/
def texActualR6FirstResetEmbedIndexMaterial (W : TexActualR6CoreWidthsMaterial)
    (i : Fin ((3+(W.slotFactor+1))+7)) : Fin (texActualR6CoreRangeWidthMaterial W 5) :=
  ⟨i.val,by
    change i.val<3+(W.slotFactor+11)+3
    have bound:=i.isLt
    omega⟩

def texActualR6FirstResetModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    (i : Fin ((3+(W.slotFactor+1))+7)) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 5 (texActualR6FirstResetEmbedIndexMaterial W i)

def texActualR6FirstResetStopMaterial (W : TexActualR6CoreWidthsMaterial) :
    Fin ((3+(W.slotFactor+1))+7) :=
  phaseSpliceNewMode (3+(W.slotFactor+1)) (phaseSpliceNewMode (2+2) (2:Fin 3))

/-- The last actual paid reset row produces the real next range 6
entry directly, with no extra terminal-dispatch tick. -/
def texActualR6FirstResetOutputMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    (next : Fin (texActualR6CoreRangeWidthMaterial W 6))
    (i : Fin ((3+(W.slotFactor+1))+7)) : Fin (q+texActualR6CoreExtraMaterial W) :=
  if i=texActualR6FirstResetStopMaterial W then texActualR6CoreModeMaterial q W 6 next
  else texActualR6FirstResetModeMaterial q W i

def texActualR6FirstResetDirectMaterial {q a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (put : Fin a→Bool→Bool→Fin a)
    (loB hiB : Fin b→Bool) (lowA : Fin a→Bool)
    (next : Fin (texActualR6CoreRangeWidthMaterial W 6))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) a b) :
    Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) a b :=
  fun z x y=>
    if hit : texActualR6CoreOffsetMaterial W 5≤z.val ∧
      z.val<texActualR6CoreOffsetMaterial W 5+((3+(W.slotFactor+1))+7) then
      let i : Fin ((3+(W.slotFactor+1))+7):=⟨z.val-texActualR6CoreOffsetMaterial W 5,by omega⟩
      let row:=texActualFirstReturnResetBankMaterial W.slotFactor put loB hiB lowA i x y
      ⟨texActualR6FirstResetOutputMaterial q W next row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else rest z x y

theorem texActualR6FirstResetDirectExactRowMaterial {q a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (put : Fin a→Bool→Bool→Fin a)
    (loB hiB : Fin b→Bool) (lowA : Fin a→Bool)
    (next : Fin (texActualR6CoreRangeWidthMaterial W 6))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (i : Fin ((3+(W.slotFactor+1))+7)) (x : Fin a) (y : Fin b) :
    let z : Fin (texActualR6CoreExtraMaterial W):=
      ⟨texActualR6CoreOffsetMaterial W 5+i.val,by
        have room:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) 5 23 (by decide)
        change texActualR6CoreOffsetMaterial W 5+(3+(W.slotFactor+11)+3)≤texActualR6CoreExtraMaterial W at room
        have bound:=i.isLt
        omega⟩
    let row:=texActualFirstReturnResetBankMaterial W.slotFactor put loB hiB lowA i x y
    texActualR6FirstResetDirectMaterial W put loB hiB lowA next rest z x y=
      ⟨texActualR6FirstResetOutputMaterial q W next row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have zv : z.val=texActualR6CoreOffsetMaterial W 5+i.val := rfl
  have within : texActualR6CoreOffsetMaterial W 5≤z.val ∧
      z.val<texActualR6CoreOffsetMaterial W 5+((3+(W.slotFactor+1))+7) := by
    rw [zv]
    have lt:=i.isLt
    omega
  unfold texActualR6FirstResetDirectMaterial
  rw [dite_eq_left within]
  have index (ok : z.val-texActualR6CoreOffsetMaterial W 5<((3+(W.slotFactor+1))+7)) :
      (⟨z.val-texActualR6CoreOffsetMaterial W 5,ok⟩ : Fin ((3+(W.slotFactor+1))+7))=i := by
    apply Fin.ext
    change z.val-texActualR6CoreOffsetMaterial W 5=i.val
    omega
  rw [index]

theorem texActualR6FirstResetOutsideMaterial {q a b : Nat}
    (W : TexActualR6CoreWidthsMaterial) (put : Fin a→Bool→Bool→Fin a)
    (loB hiB : Fin b→Bool) (lowA : Fin a→Bool)
    (next : Fin (texActualR6CoreRangeWidthMaterial W 6))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→
      Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z : Fin (texActualR6CoreExtraMaterial W)) (x : Fin a) (y : Fin b)
    (outside : z.val<texActualR6CoreOffsetMaterial W 5 ∨
      texActualR6CoreOffsetMaterial W 5+((3+(W.slotFactor+1))+7)≤z.val) :
    texActualR6FirstResetDirectMaterial W put loB hiB lowA next rest z x y=rest z x y := by
  have no : ¬(texActualR6CoreOffsetMaterial W 5≤z.val ∧
      z.val<texActualR6CoreOffsetMaterial W 5+((3+(W.slotFactor+1))+7)) := by omega
  unfold texActualR6FirstResetDirectMaterial
  rw [dite_eq_right no]

end TwoTapes.Physical.Preparation

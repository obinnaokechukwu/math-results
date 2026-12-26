module
public import WindowTexActualR6StaticBankLayoutMaterial
public import WindowTexActualDetectorAllFitTable
public import WindowTexOriginalActualAllSuccessfulShiftTable
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact extra-state index of a selected R6 static range. -/
def texActualR6RangeExtraIndexMaterial (W : TexActualR6CoreWidthsMaterial)
    (i : Fin 23) (idx : Fin (texActualR6CoreRangeWidthMaterial W i.val)) :
    Fin (texActualR6CoreExtraMaterial W) :=
  ⟨texActualR6CoreOffsetMaterial W i.val+idx.val,by
    have room:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) i.val 23 i.isLt
    have fit:=idx.isLt
    unfold texActualR6CoreExtraMaterial texActualR6CoreOffsetMaterial
    omega⟩

theorem texActualR6RangeExtraModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    (i : Fin 23) (idx : Fin (texActualR6CoreRangeWidthMaterial W i.val)) :
    phaseSpliceNewMode q (texActualR6RangeExtraIndexMaterial W i idx)=texActualR6CoreModeMaterial q W i idx  := by
  rfl

/-- One fixed-bank overlay. Output retagging alters only the finite state,
never the two physical write symbols or head motions. -/
def texActualR6RangeSuffixRowsMaterial {q n a b : Nat} (W : TexActualR6CoreWidthsMaterial)
    (i : Fin 23) (width : texActualR6CoreRangeWidthMaterial W i.val=n)
    (L : Table n a b) (output : Fin n→Fin (q+texActualR6CoreExtraMaterial W))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b) :
    Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b :=
  fun z x y=>
    if hit : texActualR6CoreOffsetMaterial W i.val≤z.val ∧
        z.val<texActualR6CoreOffsetMaterial W i.val+texActualR6CoreRangeWidthMaterial W i.val then
      let loc : Fin n:=⟨z.val-texActualR6CoreOffsetMaterial W i.val,by rw [←width]; omega⟩
      let row:=L loc x y
      ⟨output row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩
    else rest z x y

theorem texActualR6RangeSuffixExactRowMaterial {q n a b : Nat} (W : TexActualR6CoreWidthsMaterial)
    (i : Fin 23) (width : texActualR6CoreRangeWidthMaterial W i.val=n)
    (L : Table n a b) (output : Fin n→Fin (q+texActualR6CoreExtraMaterial W))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (j : Fin n) (x : Fin a) (y : Fin b) :
    let z:=texActualR6RangeExtraIndexMaterial W i (Fin.cast width.symm j)
    let row:=L j x y
    texActualR6RangeSuffixRowsMaterial W i width L output rest z x y=
      ⟨output row.state,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
  intro z row
  have zv : z.val=texActualR6CoreOffsetMaterial W i.val+j.val := rfl
  have within : texActualR6CoreOffsetMaterial W i.val≤z.val ∧
      z.val<texActualR6CoreOffsetMaterial W i.val+texActualR6CoreRangeWidthMaterial W i.val := by
    rw [zv,width]
    have lt:=j.isLt
    omega
  unfold texActualR6RangeSuffixRowsMaterial
  rw [dite_eq_left within]
  have index (ok : z.val-texActualR6CoreOffsetMaterial W i.val<n) :
      (⟨z.val-texActualR6CoreOffsetMaterial W i.val,ok⟩ : Fin n)=j := by
    apply Fin.ext
    change z.val-texActualR6CoreOffsetMaterial W i.val=j.val
    omega
  rw [index]

theorem texActualR6RangeSuffixOutsideMaterial {q n a b : Nat} (W : TexActualR6CoreWidthsMaterial)
    (i : Fin 23) (width : texActualR6CoreRangeWidthMaterial W i.val=n)
    (L : Table n a b) (output : Fin n→Fin (q+texActualR6CoreExtraMaterial W))
    (rest : Fin (texActualR6CoreExtraMaterial W)→Fin a→Fin b→Instruction (q+texActualR6CoreExtraMaterial W) a b)
    (z : Fin (texActualR6CoreExtraMaterial W))
    (outside : z.val<texActualR6CoreOffsetMaterial W i.val ∨
      texActualR6CoreOffsetMaterial W i.val+texActualR6CoreRangeWidthMaterial W i.val≤z.val) (x : Fin a) (y : Fin b) :
    texActualR6RangeSuffixRowsMaterial W i width L output rest z x y=rest z x y := by
  have no : ¬(texActualR6CoreOffsetMaterial W i.val≤z.val ∧
      z.val<texActualR6CoreOffsetMaterial W i.val+texActualR6CoreRangeWidthMaterial W i.val) := by
    rcases outside with h|h <;> omega
  exact dite_eq_right no

def texActualR6MovingFitModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {k : Nat} (width : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (i : Fin (texActualDetectorAllFitCount k)) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 11 (Fin.cast width.symm i)

def texActualR6MovingShiftModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {k : Nat} (width : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (i : Fin (texOriginalActualAllSuccessfulShiftCount k)) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 12 (Fin.cast width.symm i)

def texActualR6MovingShiftLaunchMaterial (k : Nat) : Fin (texOriginalActualAllSuccessfulShiftCount k) :=
  ⟨0,by unfold texOriginalActualAllSuccessfulShiftCount; omega⟩

/-- The original measured fit/shift future uses precisely post indices
49 (failed test), 0 (successful shift), and 55 (last-child bypass).
The width is the literal complete moving post family, not run data. -/
def texActualR6MovingFailEntryMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {k : Nat} (postWidth : W.movingWrite=112+(k+116)*(k-1+1)) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 13 ⟨49,by change 49<W.movingWrite; rw [postWidth]; omega⟩

def texActualR6MovingSuccessEntryMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {k : Nat} (postWidth : W.movingWrite=112+(k+116)*(k-1+1)) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 13 ⟨0,by change 0<W.movingWrite; rw [postWidth]; omega⟩

def texActualR6MovingLastEntryMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {k : Nat} (postWidth : W.movingWrite=112+(k+116)*(k-1+1)) : Fin (q+texActualR6CoreExtraMaterial W) :=
  texActualR6CoreModeMaterial q W 13 ⟨55,by change 55<W.movingWrite; rw [postWidth]; omega⟩

def texActualR6MovingFitOutputMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {k : Nat} (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (i : Fin (texActualDetectorAllFitCount k)) : Fin (q+texActualR6CoreExtraMaterial W) :=
  if i=texActualDetectorAllFitPassStop k then
    texActualR6MovingShiftModeMaterial q W shiftWidth (texActualR6MovingShiftLaunchMaterial k)
  else if i=texActualDetectorAllFitFailStop k then texActualR6MovingFailEntryMaterial q W postWidth
  else texActualR6MovingFitModeMaterial q W fitWidth i

def texActualR6MovingShiftOutputMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {k : Nat} (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1))
    (i : Fin (texOriginalActualAllSuccessfulShiftCount k)) : Fin (q+texActualR6CoreExtraMaterial W) :=
  if i=texOriginalActualAllSuccessfulShiftStop k then texActualR6MovingSuccessEntryMaterial q W postWidth
  else texActualR6MovingShiftModeMaterial q W shiftWidth i

theorem texActualR6MovingFitShiftOutputModesMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    {k : Nat} (fitWidth : texActualR6CoreRangeWidthMaterial W 11=texActualDetectorAllFitCount k)
    (shiftWidth : texActualR6CoreRangeWidthMaterial W 12=texOriginalActualAllSuccessfulShiftCount k)
    (postWidth : W.movingWrite=112+(k+116)*(k-1+1)) :
    texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth (texActualDetectorAllFitPassStop k)=
      texActualR6MovingShiftModeMaterial q W shiftWidth (texActualR6MovingShiftLaunchMaterial k) ∧
    texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth (texActualDetectorAllFitFailStop k)=
      texActualR6MovingFailEntryMaterial q W postWidth ∧
    (∀ i,i≠texActualDetectorAllFitPassStop k→i≠texActualDetectorAllFitFailStop k→
      texActualR6MovingFitOutputMaterial q W fitWidth shiftWidth postWidth i=texActualR6MovingFitModeMaterial q W fitWidth i) ∧
    texActualR6MovingShiftOutputMaterial q W shiftWidth postWidth (texOriginalActualAllSuccessfulShiftStop k)=
      texActualR6MovingSuccessEntryMaterial q W postWidth ∧
    (∀ i,i≠texOriginalActualAllSuccessfulShiftStop k→
      texActualR6MovingShiftOutputMaterial q W shiftWidth postWidth i=texActualR6MovingShiftModeMaterial q W shiftWidth i) := by
  have distinct : texActualDetectorAllFitFailStop k≠texActualDetectorAllFitPassStop k := by
    intro eq
    have v := congrArg Fin.val eq
    change 90*(k-1)+88=90*(k-1)+89 at v
    omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold texActualR6MovingFitOutputMaterial
    rw [ite_eq_left rfl]
  · unfold texActualR6MovingFitOutputMaterial
    rw [ite_eq_right distinct,ite_eq_left rfl]
  · intro i np nf
    unfold texActualR6MovingFitOutputMaterial
    rw [ite_eq_right np,ite_eq_right nf]
  · unfold texActualR6MovingShiftOutputMaterial
    rw [ite_eq_left rfl]
  · intro i ns
    unfold texActualR6MovingShiftOutputMaterial
    rw [ite_eq_right ns]

end TwoTapes.Physical.Preparation

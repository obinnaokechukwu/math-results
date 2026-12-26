module
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Compile-time dimensions of the original/revised fixed table; no
runtime exponent, distance, input, clock, or recursion depth occurs. -/
structure TexActualR6CoreWidthsMaterial where
  blocks : Nat
  slotFactor : Nat
  lanes : Nat
  movingCopy : Nat
  movingFit : Nat
  movingShift : Nat
  movingWrite : Nat
  startupModes : Nat
  epochAllLaneModes : Nat
  firstDirectIngressModes : Nat

/-- Literal revised startup; late D/N/repaint/short; first repaint/D;
failed-clear/scan; full lane prep; first moving readiness, counter decision and all-lane saver; four selected moving
phase tables; actual measured first-direct ingress; actual first-post reanchor10;
actual signed incoming lanes and the real fixed 26-state moving child entry; five reserved actual dispatcher modes. -/
def texActualR6CoreRangeWidthMaterial (W : TexActualR6CoreWidthsMaterial) : Nat→Nat
  | 0 => W.startupModes+
      ((2+3)+(2+(4*(W.blocks+2)+16)+3))
  | 1 => 70+11*W.lanes
  | 2 => 61+11*W.lanes
  | 3 => 3+(W.slotFactor+11)+3
  | 4 => 10
  | 5 => 3+(W.slotFactor+11)+3
  | 6 => 70+11*W.lanes
  | 7 => 4+21
  | 8 => W.epochAllLaneModes
  | 9 => (28+20)+14*(W.lanes-1+1)
  | 10 => W.movingCopy
  | 11 => W.movingFit
  | 12 => W.movingShift
  | 13 => W.movingWrite
  | 14 => W.firstDirectIngressModes
  | 15 => 10
  | 16 => (3*W.lanes+75)*(W.lanes-1+1)
  | 17 => 26
  | 18 => 1
  | 19 => 1
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | _ => 0

def texActualR6PrefixOffsetMaterial (width : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => texActualR6PrefixOffsetMaterial width n+width n

theorem texActualR6PrefixOffsetSeparateMaterial (width : Nat→Nat) (i j : Nat)
    (before : i<j) :
    texActualR6PrefixOffsetMaterial width i+width i≤texActualR6PrefixOffsetMaterial width j := by
  induction j with
  | zero => omega
  | succ j ih =>
    change texActualR6PrefixOffsetMaterial width i+width i≤texActualR6PrefixOffsetMaterial width j+width j
    by_cases same:i=j
    · subst i
      exact Nat.le_refl _
    · have earlier:i<j := by omega
      have h:=ih earlier
      omega

def texActualR6CoreOffsetMaterial (W : TexActualR6CoreWidthsMaterial) (i : Nat) : Nat :=
  texActualR6PrefixOffsetMaterial (texActualR6CoreRangeWidthMaterial W) i

def texActualR6CoreExtraMaterial (W : TexActualR6CoreWidthsMaterial) : Nat :=
  texActualR6CoreOffsetMaterial W 23

def texActualR6CoreModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    (i : Fin 23) (idx : Fin (texActualR6CoreRangeWidthMaterial W i.val)) :
    Fin (q+texActualR6CoreExtraMaterial W) :=
  phaseSpliceNewMode q ⟨texActualR6CoreOffsetMaterial W i.val+idx.val,by
    have room:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) i.val 23 i.isLt
    have fit:=idx.isLt
    unfold texActualR6CoreExtraMaterial texActualR6CoreOffsetMaterial
    omega⟩

theorem texActualR6CoreModeValMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    (i : Fin 23) (idx : Fin (texActualR6CoreRangeWidthMaterial W i.val)) :
    (texActualR6CoreModeMaterial q W i idx).val=q+texActualR6CoreOffsetMaterial W i.val+idx.val := by
  unfold texActualR6CoreModeMaterial
  change q+(texActualR6CoreOffsetMaterial W i.val+idx.val)=_
  omega

theorem texActualR6CoreModesDisjointMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    (i j : Fin 23) (different : i≠j)
    (x : Fin (texActualR6CoreRangeWidthMaterial W i.val)) (y : Fin (texActualR6CoreRangeWidthMaterial W j.val)) :
    texActualR6CoreModeMaterial q W i x≠texActualR6CoreModeMaterial q W j y := by
  intro eq
  have values:=congrArg Fin.val eq
  rw [texActualR6CoreModeValMaterial,texActualR6CoreModeValMaterial] at values
  have neq:i.val≠j.val := fun h=>different (Fin.ext h)
  rcases Nat.lt_trichotomy i.val j.val with earlier|same|later
  · have sep:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) i.val j.val earlier
    have fit:=x.isLt
    change texActualR6CoreOffsetMaterial W i.val+texActualR6CoreRangeWidthMaterial W i.val≤texActualR6CoreOffsetMaterial W j.val at sep
    omega
  · exact neq same
  · have sep:=texActualR6PrefixOffsetSeparateMaterial (texActualR6CoreRangeWidthMaterial W) j.val i.val later
    have fit:=y.isLt
    change texActualR6CoreOffsetMaterial W j.val+texActualR6CoreRangeWidthMaterial W j.val≤texActualR6CoreOffsetMaterial W i.val at sep
    omega

theorem texActualR6CoreModeInjectiveMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    (i : Fin 23) : Function.Injective (texActualR6CoreModeMaterial q W i) := by
  intro x y eq
  apply Fin.ext
  have v:=congrArg Fin.val eq
  rw [texActualR6CoreModeValMaterial,texActualR6CoreModeValMaterial] at v
  omega

theorem texActualR6CoreOutsideOriginalMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    (i : Fin 23) (x : Fin (texActualR6CoreRangeWidthMaterial W i.val)) (j : Fin q) :
    texActualR6CoreModeMaterial q W i x≠phaseSpliceOldMode (texActualR6CoreExtraMaterial W) j := by
  intro eq
  have v:=congrArg Fin.val eq
  rw [texActualR6CoreModeValMaterial] at v
  change q+texActualR6CoreOffsetMaterial W i.val+x.val=j.val at v
  have fit:=j.isLt
  omega

/-- Exact offset ABI used by the already-written old direct futures. -/
theorem texActualR6CoreDirectOffsetEquationsMaterial (W : TexActualR6CoreWidthsMaterial) :
    texActualR6CoreOffsetMaterial W 1=texActualR6CoreRangeWidthMaterial W 0 ∧
    texActualR6CoreOffsetMaterial W 2=texActualR6CoreOffsetMaterial W 1+(70+11*W.lanes) ∧
    texActualR6CoreOffsetMaterial W 3=texActualR6CoreOffsetMaterial W 2+(61+11*W.lanes) ∧
    texActualR6CoreOffsetMaterial W 4=texActualR6CoreOffsetMaterial W 3+(3+(W.slotFactor+11)+3) ∧
    texActualR6CoreOffsetMaterial W 5=texActualR6CoreOffsetMaterial W 4+10 ∧
    texActualR6CoreOffsetMaterial W 6=texActualR6CoreOffsetMaterial W 5+(3+(W.slotFactor+11)+3) ∧
    texActualR6CoreOffsetMaterial W 7=texActualR6CoreOffsetMaterial W 6+(70+11*W.lanes) ∧
    texActualR6CoreOffsetMaterial W 8=texActualR6CoreOffsetMaterial W 7+(4+21) := by
  exact ⟨Nat.zero_add _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def texActualR6PreparedModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) :
    Fin (q+texActualR6CoreExtraMaterial W) := texActualR6CoreModeMaterial q W 18 ⟨0,by change 0 < 1; exact Nat.zero_lt_succ 0⟩

def texActualR6ReturnedModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) :
    Fin (q+texActualR6CoreExtraMaterial W) := texActualR6CoreModeMaterial q W 19 ⟨0,by change 0 < 1; exact Nat.zero_lt_succ 0⟩

def texActualR6PeekModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) :
    Fin (q+texActualR6CoreExtraMaterial W) := texActualR6CoreModeMaterial q W 20 ⟨0,by change 0 < 1; exact Nat.zero_lt_succ 0⟩

def texActualR6RejectModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) :
    Fin (q+texActualR6CoreExtraMaterial W) := texActualR6CoreModeMaterial q W 21 ⟨0,by change 0 < 1; exact Nat.zero_lt_succ 0⟩

def texActualR6ZeroModeMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial) :
    Fin (q+texActualR6CoreExtraMaterial W) := texActualR6CoreModeMaterial q W 22 ⟨0,by change 0 < 1; exact Nat.zero_lt_succ 0⟩

theorem texActualR6CorePhysicalBankOutsideDispatchMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    (i : Fin 23) (physical : i.val<18)
    (x : Fin (texActualR6CoreRangeWidthMaterial W i.val)) :
    texActualR6CoreModeMaterial q W i x≠texActualR6PreparedModeMaterial q W ∧
    texActualR6CoreModeMaterial q W i x≠texActualR6ReturnedModeMaterial q W ∧
    texActualR6CoreModeMaterial q W i x≠texActualR6PeekModeMaterial q W ∧
    texActualR6CoreModeMaterial q W i x≠texActualR6RejectModeMaterial q W ∧
    texActualR6CoreModeMaterial q W i x≠texActualR6ZeroModeMaterial q W := by
  refine ⟨texActualR6CoreModesDisjointMaterial q W i 18 ?_ x ⟨0,by change 0 < 1; exact Nat.zero_lt_succ 0⟩,
    texActualR6CoreModesDisjointMaterial q W i 19 ?_ x ⟨0,by change 0 < 1; exact Nat.zero_lt_succ 0⟩,
    texActualR6CoreModesDisjointMaterial q W i 20 ?_ x ⟨0,by change 0 < 1; exact Nat.zero_lt_succ 0⟩,
    texActualR6CoreModesDisjointMaterial q W i 21 ?_ x ⟨0,by change 0 < 1; exact Nat.zero_lt_succ 0⟩,
    texActualR6CoreModesDisjointMaterial q W i 22 ?_ x ⟨0,by change 0 < 1; exact Nat.zero_lt_succ 0⟩⟩
  all_goals intro h; have v:=congrArg Fin.val h; change i.val=_ at v; omega

theorem texActualR6EpochOutsideCoreMaterial (q : Nat) (W : TexActualR6CoreWidthsMaterial)
    (extra : Nat) (i : Fin (q+texActualR6CoreExtraMaterial W))
    (j : Fin (extra)) :
    phaseSpliceOldMode (extra) i≠
      phaseSpliceNewMode (q+texActualR6CoreExtraMaterial W) j := by
  intro eq
  have v:=congrArg Fin.val eq
  change i.val=q+texActualR6CoreExtraMaterial W+j.val at v
  have fit:=i.isLt
  omega

/-- Read the three unresolved historical numeric widths from the types
of the actual finite bank tables, not guessed formulas or runtime
choices. All other physical bank widths and the five fixed
dispatcher singleton indices are still the literal R6 layout above.
An actual core factory must supply these tables; this material is
not an assertion that any given table is the missing old startup. -/
def texActualR6WidthsFromActualTablesMaterial {a b startupN allLaneN ingressN : Nat}
    (blocks slotFactor lanes movingCopy movingFit movingShift movingWrite : Nat)
    (_startup : Table startupN a b) (_allLane : Table allLaneN a b) (_ingress : Table ingressN a b) :
    TexActualR6CoreWidthsMaterial :=
  ⟨blocks,slotFactor,lanes,movingCopy,movingFit,movingShift,movingWrite,startupN,allLaneN,ingressN⟩

/-- The reserved R6 modes are the five literal singletons, irrespective
of how many actual startup/all-lane/ingress bank rows were constructed.
Their original-order offsets remain successive and disjoint. -/
theorem texActualR6ReservedSingletonOffsetsMaterial (W : TexActualR6CoreWidthsMaterial) :
    texActualR6CoreOffsetMaterial W 19=texActualR6CoreOffsetMaterial W 18+1 ∧
    texActualR6CoreOffsetMaterial W 20=texActualR6CoreOffsetMaterial W 19+1 ∧
    texActualR6CoreOffsetMaterial W 21=texActualR6CoreOffsetMaterial W 20+1 ∧
    texActualR6CoreOffsetMaterial W 22=texActualR6CoreOffsetMaterial W 21+1 ∧
    texActualR6CoreExtraMaterial W=texActualR6CoreOffsetMaterial W 22+1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation

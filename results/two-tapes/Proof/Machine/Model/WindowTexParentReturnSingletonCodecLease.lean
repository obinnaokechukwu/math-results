module

public import WindowTexExactEpochChosenRootPlacementLease
public import WindowUnaryRulerPackedCodec
import WindowUnaryConsumedScheduleClock

@[expose] public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Spatially distinct return-code component. It is the existing outer
four-valued digit at this singleton, not a newly granted ruler cell.
The packet below that digit includes every older packed B role. -/
def texChosenParentReturnWrite (Bp : Int) (s L m blocks : Nat) (z : Int) : Prop :=
  z=unaryCountAddress Bp (shortPlacementChildOffset s L m blocks)-1

def texPutParentReturnCode {b : Nat} (hb : 0<b) (w : Fin (UnitRulerB b)) (code : Fin 4) :
    Fin (UnitRulerB b) :=
  unitRulerPack hb (unitRulerOld hb w) code

theorem texParentReturnCodeCodec {b : Nat} (hb : 0<b) (w : Fin (UnitRulerB b)) (code : Fin 4) :
    unitRulerOld hb (texPutParentReturnCode hb w code)=unitRulerOld hb w ∧
    unitRulerBits (texPutParentReturnCode hb w code)=code :=
  unitRulerPackFields hb _ _

/-- Exact singleton authority and separation for the selected root layout.
Nothing about an arbitrary owner predicate is strengthened. The operation
writes the separate return code, never the ruler and never a child cell. -/
theorem texChosenParentReturnFieldLease (Bp : Int) (s blocks : Nat)
    (positive : 0<s) (enough : 2≤blocks) :
    let L := 2^s
    let m := 2^texShortExponent s
    let k := shortPlacementChildOffset s L m blocks
    let Bc := unaryCountAddress Bp k
    let BRead := epochBChosenRead Bp blocks L
    let ret := texChosenParentReturnWrite Bp s L m blocks
    ret (Bc-1) ∧ BRead (Bc-1) ∧ BRead Bc ∧
    (∀ z, ret z → ¬epochBChosenRulerWrite Bp s L m blocks z) ∧
    (∀ z, ret z → z<Bc) := by
  intro L m k Bc BRead ret
  obtain ⟨_,_,rulerSeparate⟩ := texEpochChosenRootPlacementLease Bp s blocks positive enough
  have mPos : 0<m := Nat.two_pow_pos _
  have uPos : 0<texShortScale s := by unfold texShortScale; omega
  have eRoom : texShortExponent s+1≤s := by unfold texShortExponent; omega
  have recurse : 2*m≤L := by
    calc
      2*m = 2^(texShortExponent s+1) := by
        change 2*2^texShortExponent s=2^(texShortExponent s+1)
        rw [Nat.pow_succ,Nat.mul_comm]
      _≤L := Nat.pow_le_pow_right (by decide : 0<2) eRoom
  have sRoom : s≤L := unaryCountSizeBound s
  have kFits : k<epochBChosenSpan blocks L := by
    have nested := epochBChosenNestedArenaFits s L m blocks sRoom mPos recurse
    have suffix : 0<epochBChosenSpan blocks m := by
      unfold epochBChosenSpan
      exact Nat.mul_pos (by omega) mPos
    change k+epochBChosenSpan blocks m≤epochBChosenSpan blocks L at nested
    omega
  have kGe : 1≤k := by
    have high := (shortPlacementGeometry s L m blocks mPos enough).2.1
    change shortPlacementRulerOffset s L m blocks+(m-1)+2=k at high
    omega
  refine ⟨rfl,?_,⟨k,kFits,rfl⟩,?_,?_⟩
  · refine ⟨k-1,by omega,?_⟩
    change Bp+Int.ofNat k-1=Bp+Int.ofNat (k-1)
    have kSub : Int.ofNat (k-1)=Int.ofNat k-1 := Int.natCast_sub kGe
    rw [kSub]
    omega
  · intro z atRet inRuler
    have before := rulerSeparate z inRuler
    change z<Bc-1 at before
    change z=Bc-1 at atRet
    omega
  · intro z atRet
    change z=Bc-1 at atRet
    omega

end TwoTapes.Physical.Preparation

module
public import WindowTexActualExpandedPlacementPrimitiveBankMaterial
public import WindowTexFixedActualSecondCountCodec
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original two ruler planes on the actual fixed raw carrier.
The placement bank is the new explicit primitive composition; no
identity with the unavailable historical placement definition is assumed. -/
def texFixedActualExpandedPlacementBankMaterial {a b r p : Nat}
    (ha : 0<ConsumedPackedA a)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (n : Nat) :
    Table (18+4*(n+1)) (TexFixedSecondFullA r a) (TexFixedSecondFullB p b) :=
  texActualExpandedPlacementPrimitiveBank n
    (fun w => rulerLowBit (unitRulerBits (texPreparedChildRawA hA hr w)))
    (fun w => rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w)))
    (fun w => rulerLowBit (unitRulerBits (texFixedSecondARead ha hA hr w)))
    (fun w => rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hr w)))

/-- Same fixed carrier and literal original q145 handoff; new placement
expression is selected once. The old prefix is not modified. -/
def texFixedActualExpandedPlacementTableMaterial {a b r p : Nat}
    (ha : 0<ConsumedPackedA a)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (n : Nat)
    (old : Table 146 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b)) :
    Table (146+(18+4*(n+1))) (TexFixedSecondFullA r a) (TexFixedSecondFullB p b) :=
  phaseSpliceTable old (texFixedActualExpandedPlacementBankMaterial ha hA hr n)
    (phaseSpliceNewMode 144 (1 : Fin 2)) ⟨0,by omega⟩

/-- At the genuine first placed state, both physical tapes are the
reached header tapes, A is at its original low cell, and B is at B0.
The short ruler read chart and the exact Bc relation for the actual
next deposit are derived, not assumed. No historical atLow alias. -/
theorem texFixedActualExpandedPlacementReachedLowMaterial {a b r p : Nat}
    (ha : 0<ConsumedPackedA a)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r)
    (old : Table 146 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (c : Configuration 146 (TexFixedSecondFullA r a) (TexFixedSecondFullB p b))
    (cut n L m : Nat) (mp : 0<m) (fits : m≤L)
    (hit : (run old c cut).state=phaseSpliceNewMode 144 (1 : Fin 2))
    (first : ∀ t<cut, (run old c t).state≠phaseSpliceNewMode 144 (1 : Fin 2))
    (ownsA ownsB : Int → Prop) :
    let x := run old c cut
    let Lread := texPreparedChildRawA hA hr
    let Sread := texFixedSecondARead ha hA hr
    (∀ i<L, let w:=Lread (x.tapeA (x.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧
      rulerHighBit (unitRulerBits w)=decide (i+1=L)) →
    (∀ i<m, let w:=Sread (x.tapeA (x.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧
      rulerHighBit (unitRulerBits w)=decide (i+1=m)) →
    (∀ i<L, ownsA (x.headA+Int.ofNat i)) →
    (∀ i≤4*L+1+((n+1)*m-1), ownsB (x.headB+Int.ofNat i)) →
    let psize := 18+4*(n+1)
    let R := run (texFixedActualExpandedPlacementTableMaterial ha hA hr n old)
      (phaseSpliceOldCfg psize c)
    let placement := 4*(L+L)+1+(n+1)*(m+m)
    let stop := phaseSpliceNewMode 146 (⟨psize-1,by dsimp [psize]; omega⟩ : Fin psize)
    let B0 := x.headB+Int.ofNat (4*L+1+((n+1)*m-1))
    let Bc := x.headB+Int.ofNat (4*L+1+(n+2)*m)
    let y := R (cut+placement)
    (∀ t≤cut, R t=phaseSpliceOldCfg psize (run old c t)) ∧
    (∀ t<cut+placement, (R t).state≠stop) ∧
    y=⟨stop,x.tapeA,x.tapeB,x.headA,B0⟩ ∧
    (∀ i≤placement, ownsA (R (cut+i)).headA ∧ ownsB (R (cut+i)).headB) ∧
    y.headB+Int.ofNat (m+1)=Bc ∧
    (∀ i<m, let w:=Sread (y.tapeA (y.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧
      rulerHighBit (unitRulerBits w)=decide (i+1=m)) ∧
    (∀ i<m, ownsA (y.headA+Int.ofNat i)) ∧
    rulerLowBit (unitRulerBits (Lread (y.tapeA y.headA)))=true ∧
    rulerLowBit (unitRulerBits (Sread (y.tapeA y.headA)))=true := by
  intro x Lread Sread long short aGrant bGrant psize R placement stop B0 Bc y
  obtain ⟨prior,early,land,visits⟩ :=
    texActualExpandedPlacementPrimitiveBankAfterReachedHeader old
      (phaseSpliceNewMode 144 (1 : Fin 2)) c cut n L m mp fits hit first
      (fun w => rulerLowBit (unitRulerBits (Lread w)))
      (fun w => rulerHighBit (unitRulerBits (Lread w)))
      (fun w => rulerLowBit (unitRulerBits (Sread w)))
      (fun w => rulerHighBit (unitRulerBits (Sread w)))
      long short ownsA ownsB aGrant bGrant
  have reached : y=⟨stop,x.tapeA,x.tapeB,x.headA,B0⟩ := land
  have blockPositive : 0<(n+1)*m := Nat.mul_pos (Nat.succ_pos n) mp
  have blockEq : (n+2)*m=(n+1)*m+m := Nat.succ_mul (n+1) m
  have headRelation : y.headB+Int.ofNat (m+1)=Bc := by
    rw [reached]
    change B0+Int.ofNat (m+1)=Bc
    dsimp only [B0,Bc]
    rw [blockEq]
    simp only [Int.ofNat_eq_natCast]
    omega
  have source (i : Nat) (hi : i<m) : let w:=Sread (y.tapeA (y.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧
      rulerHighBit (unitRulerBits w)=decide (i+1=m) := by
    rw [reached]
    exact short i hi
  have ownSource (i : Nat) (hi : i<m) : ownsA (y.headA+Int.ofNat i) := by
    rw [reached]
    exact aGrant i (Nat.lt_of_lt_of_le hi fits)
  have lp : 0<L := Nat.lt_of_lt_of_le mp fits
  refine ⟨prior,early,reached,visits,headRelation,source,ownSource,?_,?_⟩
  · rw [reached]
    have h := (long 0 lp).1
    change rulerLowBit (unitRulerBits (Lread (x.tapeA (x.headA+0))))=true at h
    simpa only [Int.add_zero] using h
  · rw [reached]
    have h := (short 0 mp).1
    change rulerLowBit (unitRulerBits (Sread (x.tapeA (x.headA+0))))=true at h
    simpa only [Int.add_zero] using h

end TwoTapes.Physical.Preparation

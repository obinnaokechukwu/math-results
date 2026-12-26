module
public import WindowTexActualSelectedArithmeticSingletonMeasuredMaterial
public import WindowTexActualSelectedArithmeticScaleMaterial
public import WindowTexFixedActualOriginalExpandedWidthTableMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One literal arithmetic microbank for the actual selected A and
B carriers. Numerical s,e,u are absent from its physical table. -/
def texActualSelectedConcreteArithmeticBank {a b r p : Nat}
    (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b))))) :
    Table 8 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedArithFullB p b) :=
  texActualSelectedPhysicalArithmeticTable
    (fun w=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hr w)))
    (fun w=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w)))
    (fun w=>rulerLowBit (unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr w)))
    (fun w=>rulerHighBit (unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr w)))
    (texActualSelectedArithAuthorWord h0 hc hb hp hB hbody hret)

/-- Actual original scale selects the reached measured arithmetic
branch through real long/short delimiter bits. The ordinary pays 2u;
the singleton precisely 2+s. Actual full raw B custody is reduced
only through the real paid setter or literal raw echo. -/
theorem texActualSelectedConcreteArithmeticMeasured {a b r p : Nat}
    (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (c : Configuration 8 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedArithFullB p b))
    (start : c.state=0) (s : Nat) (positive : 0<s)
    (ownsA ownsB arithB : Int→Prop) :
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    let shortHi:=fun w=>rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hr w))
    let longHi:=fun w=>rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr w))
    let widthLo:=fun w=>rulerLowBit (unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr w))
    let widthHi:=fun w=>rulerHighBit (unitRulerBits (texFixedActualOriginalWidthRead hw ha hA hr w))
    let put:=texActualSelectedArithAuthorWord h0 hc hb hp hB hbody hret
    (∀ i<L,longHi (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=L)) →
    (∀ i<m,shortHi (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=m)) →
    (0<e → ∀ i<u,widthLo (c.tapeA (c.headA+Int.ofNat i))=decide (i=0) ∧
      widthHi (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=u)) →
    (∀ i<L,ownsA (c.headA+Int.ofNat i)) →
    (∀ i<u,ownsB (texSelectedArithReverseAddress c.headB i) ∧
      arithB (texSelectedArithReverseAddress c.headB i)) →
    let T:=texActualSelectedConcreteArithmeticBank hw ha hA hr h0 hc hb hp hB hbody hret
    let R:=run T c
    let paid:=if e=0 then 2+s else u+u
    let BRead:=texFixedArithBRead hc hb hp hB hbody hret
    let F:=texFixedActualArithAllocatorLens h0 hc hb hp hB hbody hret
    let final:=R paid
    TexSelectedArithmeticMeasuredRun R c put u paid ownsA ownsB ∧
    (∀ i<u,let z:=texSelectedArithReverseAddress c.headB i
      F.digit (final.tapeB z)=false ∧ F.lo (final.tapeB z)=decide (i+1=u) ∧
      F.hi (final.tapeB z)=decide (i=0)) ∧
    (∀ t≤paid,∀ z,let w:=(R t).tapeB z; let old:=c.tapeB z
      consumedPackedKeepB h0 (BRead w)=consumedPackedKeepB h0 (BRead old) ∧
      unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w)=
        unitRulerBits (texFixedSecondBRead hb hp hB hbody hret old) ∧
      unitRulerBits (consumedPackedInner hc (texFixedSecondBRead hb hp hB hbody hret w))=
        unitRulerBits (consumedPackedInner hc (texFixedSecondBRead hb hp hB hbody hret old)) ∧
      texSelectedArithmeticOuterFieldsHeld hp hB hbody hret old w ∧ F.oldWord w=F.oldWord old) := by
  intro L e u m shortHi longHi widthLo widthHi put longChart shortChart widthChart aGrant bGrant T R paid BRead F final
  obtain ⟨up,_,_,small,smallFields,ordinaryFields⟩ := texActualSelectedArithmeticScale s positive
  have mPos : 0<m := Nat.two_pow_pos e
  have eLe : e≤s := by change s-texShortScale s≤s; exact Nat.sub_le _ _
  have mLe : m≤L := unaryCountPowMonotone eLe
  have LTwo : 2≤L := unaryCountPowMonotone (show 1≤s from positive)
  have sShort : shortHi (c.tapeA c.headA)=decide (1=m) := by
    have h := shortChart 0 mPos
    change shortHi (c.tapeA (c.headA+0))=decide (1=m) at h
    rw [Int.add_zero] at h
    exact h
  have measured : TexSelectedArithmeticMeasuredRun R c put u paid ownsA ownsB := by
    by_cases zero : e=0
    · obtain ⟨mOne,uEq⟩ := smallFields zero
      change m=1 at mOne
      change u=s at uEq
      have sClass : s=1 ∨ s=2 := small.mp zero
      have uClass : u=1 ∨ u=2 := by rw [uEq]; exact sClass
      have markShort : shortHi (c.tapeA c.headA)=true := sShort.trans (congrArg (fun n=>decide (1=n)) mOne)
      have longNext : longHi (c.tapeA (c.headA+1))=decide (2=L) := by
        exact longChart 1 (by omega)
      have markLong : longHi (c.tapeA (c.headA+1))=decide (u=1) := by
        rw [longNext,uEq]
        rcases sClass with one|two
        · have len : L=2 := congrArg (fun n=>2^n) one
          simp [len,one]
        · have len : L=4 := congrArg (fun n=>2^n) two
          simp [len,two]
      have home : ownsA c.headA := by
        have v := aGrant 0 (by omega)
        change ownsA (c.headA+0) at v
        simpa using v
      have next : ownsA (c.headA+1) := aGrant 1 (by omega)
      have bill : paid=2+u := by unfold paid; rw [ite_eq_left zero,uEq]
      rw [bill]
      exact texActualSelectedArithmeticSingletonMeasured shortHi longHi widthLo widthHi put
        c start markShort u uClass markLong ownsA ownsB arithB home next bGrant
    · have pos : 0<e := Nat.pos_of_ne_zero zero
      obtain ⟨_,fits⟩ := ordinaryFields pos
      have mTwo : 2≤m := unaryCountPowMonotone (show 1≤e from pos)
      have markShort : shortHi (c.tapeA c.headA)=false := by
        rw [sShort]
        exact decide_eq_false (by omega)
      have widthGrant : ∀ i<u,ownsA (c.headA+Int.ofNat i) :=
        fun i hi=>aGrant i (Nat.lt_of_lt_of_le hi (Nat.le_trans fits mLe))
      have bill : paid=u+u := by unfold paid; rw [ite_eq_right zero]
      rw [bill]
      exact texActualSelectedArithmeticOrdinaryMeasured shortHi longHi widthLo widthHi put
        c start markShort u up (widthChart pos) ownsA ownsB arithB widthGrant bGrant
  refine ⟨measured,?_,?_⟩
  · intro i hi
    let z:=texSelectedArithReverseAddress c.headB i
    have hit : final.tapeB z=put (c.tapeB z) (decide (i+1=u)) (decide (i=0)) := measured.written i hi
    change F.digit (final.tapeB z)=false ∧ F.lo (final.tapeB z)=decide (i+1=u) ∧
      F.hi (final.tapeB z)=decide (i=0)
    rw [hit]
    exact (texActualSelectedArithAuthorWordFields h0 hc hb hp hB hbody hret
      (c.tapeB z) (decide (i+1=u)) (decide (i=0))).2
  · intro t ht z
    rcases measured.rowCustody t ht z with echo|wrote
    · simp [echo,texSelectedArithmeticOuterFieldsHeld]
    · obtain ⟨i,_,_,word⟩ := wrote
      rw [word]
      have fields := texActualSelectedArithAuthorCustody h0 hc hb hp hB hbody hret
        (c.tapeB z) (decide (i+1=u)) (decide (i=0))
      exact ⟨fields.1,fields.2.1,fields.2.2.1,fields.2.2.2.1,fields.2.2.2.2.1⟩

end TwoTapes.Physical.Preparation

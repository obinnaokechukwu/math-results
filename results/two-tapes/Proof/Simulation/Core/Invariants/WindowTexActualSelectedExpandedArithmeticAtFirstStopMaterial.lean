module
public import WindowTexActualSelectedConcreteArithmeticMeasuredMaterial
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact fixed expanded width table followed by the actual eight-mode
arithmetic bank, on the unchanged selected raw alphabet. -/
def texActualSelectedExpandedArithmeticTable {a b r p : Nat}
    (ha0 : 0<a)
    (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (base : Table 116 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedArithFullB p b))
    (k : Nat) :
    Table (146+(18+4*(k+1))+2+2+1+8+8) (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedArithFullB p b) :=
  phaseSpliceTable
    (texFixedActualOriginalExpandedWidthTableMaterial ha0 hc hw ha hb hA hr hp hs hinner hB hbody hret base k)
    (texActualSelectedConcreteArithmeticBank hw ha hA hr h0 hc hb hp hB hbody hret)
    ⟨146+(18+4*(k+1))+2+1,by omega⟩ (0:Fin 8)

/-- Exact measured first-stop interpose, without assuming a future
arithmetic output. The same prefix runs on the expanded controller;
the positive suffix executes its actual launch row on the first paid tick. -/
theorem texActualSelectedExpandedArithmeticAtFirstStop {a b r p : Nat}
    (ha0 : 0<a)
    (hw : 0<UnitRulerB a) (ha : 0<ConsumedPackedA (UnitRulerB a))
    (hA : 0<ConsumedPackedA (ConsumedPackedA (UnitRulerB a))) (hr : 0<r)
    (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hbody : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (hs : 0<UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b)))
    (hinner : 0<UnitRulerB (UnaryShortShelfB (ConsumedPackedB (TexFixedArithBase b))))
    (base : Table 116 (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedArithFullB p b))
    (k : Nat)
    (initial : Configuration (146+(18+4*(k+1))+2+2+1+8) (TexFixedSecondFullA r (UnitRulerB a)) (TexFixedArithFullB p b))
    (cut s : Nat) (positive : 0<s) (ownsA ownsB arithB : Int→Prop) :
    let N:=146+(18+4*(k+1))+2+2+1+8
    let W:=texFixedActualOriginalExpandedWidthTableMaterial ha0 hc hw ha hb hA hr hp hs hinner hB hbody hret base k
    let R:=run W initial
    let here:=R cut
    let handoff : Fin N:=⟨146+(18+4*(k+1))+2+1,by omega⟩
    let L:=2^s
    let e:=texShortExponent s
    let u:=texShortScale s
    let m:=2^e
    here.state=handoff →
    (∀ t<cut,(R t).state≠handoff) →
    (∀ i<L,rulerHighBit (unitRulerBits (texPreparedChildRawA hA hr (here.tapeA (here.headA+Int.ofNat i))))=decide (i+1=L)) →
    (∀ i<m,rulerHighBit (unitRulerBits (texFixedSecondARead ha hA hr (here.tapeA (here.headA+Int.ofNat i))))=decide (i+1=m)) →
    (0<e → ∀ i<u,let w:=texFixedActualOriginalWidthRead hw ha hA hr (here.tapeA (here.headA+Int.ofNat i))
      rulerLowBit (unitRulerBits w)=decide (i=0) ∧ rulerHighBit (unitRulerBits w)=decide (i+1=u)) →
    (∀ i<L,ownsA (here.headA+Int.ofNat i)) →
    (∀ i<u,ownsB (texSelectedArithReverseAddress here.headB i) ∧ arithB (texSelectedArithReverseAddress here.headB i)) →
    let T:=texActualSelectedExpandedArithmeticTable ha0 hw ha hA hr h0 hc hb hp hB hbody hret hs hinner base k
    let Q:=run T (phaseSpliceOldCfg 8 initial)
    let paid:=if e=0 then 2+s else u+u
    let final:=Q (cut+paid)
    let F:=texFixedActualArithAllocatorLens h0 hc hb hp hB hbody hret
    let bank:=texActualSelectedConcreteArithmeticBank hw ha hA hr h0 hc hb hp hB hbody hret
    let S:=run bank (phaseSpliceView (0:Fin 8) here)
    (∀ t≤cut,Q t=phaseSpliceOldCfg 8 (R t)) ∧
    (∀ t,0<t→t≤paid→Q (cut+t)=phaseSpliceNewCfg N (S t)) ∧
    (∀ t<cut+paid,(Q t).state≠phaseSpliceNewMode N (7:Fin 8)) ∧
    final.state=phaseSpliceNewMode N (7:Fin 8) ∧
    final.headA=here.headA ∧ final.headB=texSelectedArithReverseAddress here.headB (u-1) ∧
    final.tapeA=here.tapeA ∧
    (∀ i<u,let w:=final.tapeB (final.headB+Int.ofNat i)
      F.digit w=false ∧ F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u)) ∧
    (∀ t≤paid,ownsA (S t).headA ∧ ownsB (S t).headB) ∧
    (∀ t≤paid,∀ z,let w:=(S t).tapeB z; let old:=here.tapeB z
      consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret w)=
        consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hbody hret old) ∧
      unitRulerBits (texFixedSecondBRead hb hp hB hbody hret w)=
        unitRulerBits (texFixedSecondBRead hb hp hB hbody hret old) ∧
      unitRulerBits (consumedPackedInner hc (texFixedSecondBRead hb hp hB hbody hret w))=
        unitRulerBits (consumedPackedInner hc (texFixedSecondBRead hb hp hB hbody hret old)) ∧
      texSelectedArithmeticOuterFieldsHeld hp hB hbody hret old w ∧ F.oldWord w=F.oldWord old) := by
  intro N W R here handoff L e u m reached before long short width aGrant bGrant T Q paid final F bank S
  obtain ⟨pre,tail⟩:=runPhaseSpliceAtFirst W bank handoff (0:Fin 8) initial cut reached before
  have post : ∀ t,0<t→t≤paid→Q (cut+t)=phaseSpliceNewCfg N (S t) := by
    intro t ht _
    cases t with
    | zero => omega
    | succ t => exact tail t
  let seed:=phaseSpliceView (0:Fin 8) here
  obtain ⟨measured,chart,custody⟩:=texActualSelectedConcreteArithmeticMeasured hw ha hA hr h0 hc hb hp hB hbody hret
    seed rfl s positive ownsA ownsB arithB long short width aGrant bGrant
  have up : 0<u := (texActualSelectedArithmeticScale s positive).1
  have pp : 0<paid := by
    dsimp [paid]
    split <;> omega
  have finalEq : final=phaseSpliceNewCfg N (S paid) := post paid pp (Nat.le_refl _)
  have headA : final.headA=here.headA := by rw [finalEq]; exact measured.atA
  have headB : final.headB=texSelectedArithReverseAddress here.headB (u-1) := by rw [finalEq]; exact measured.atB
  refine ⟨pre,post,?_,?_,headA,headB,?_,?_,measured.physical,custody⟩
  · intro t ht eq
    by_cases early : t≤cut
    · have oldEq : Q t=phaseSpliceOldCfg 8 (R t) := pre t early
      rw [oldEq] at eq
      have h:=congrArg Fin.val eq
      change (R t).state.val=N+7 at h
      have bound : (R t).state.val<N := (R t).state.isLt
      omega
    · have date : cut+(t-cut)=t := by omega
      have h:=post (t-cut) (by omega) (by omega)
      rw [date] at h
      rw [h] at eq
      have v:=congrArg Fin.val eq
      change N+(S (t-cut)).state.val=N+7 at v
      have localDate : t-cut<paid := by omega
      have localMode : (S (t-cut)).state=(7:Fin 8) :=
        Fin.ext (Nat.add_left_cancel v)
      exact measured.first (t-cut) localDate localMode
  · rw [finalEq]
    exact congrArg (phaseSpliceNewMode N) measured.stop
  · rw [finalEq]
    exact measured.tapeA paid (Nat.le_refl _)
  · intro i hi
    let j:=u-1-i
    have hj : j<u := by dsimp [j]; omega
    have addr : final.headB+Int.ofNat i=texSelectedArithReverseAddress here.headB j := by
      rw [headB]
      unfold texSelectedArithReverseAddress
      dsimp [j]
      omega
    have got:=chart j hj
    have sameLo : decide (j+1=u)=decide (i=0) :=
      decide_eq_decide.mpr (by dsimp [j]; omega)
    have sameHi : decide (j=0)=decide (i+1=u) :=
      decide_eq_decide.mpr (by dsimp [j]; omega)
    change F.digit (final.tapeB (final.headB+Int.ofNat i))=false ∧
      F.lo (final.tapeB (final.headB+Int.ofNat i))=decide (i=0) ∧
      F.hi (final.tapeB (final.headB+Int.ofNat i))=decide (i+1=u)
    rw [addr,finalEq]
    change F.digit ((S paid).tapeB (texSelectedArithReverseAddress here.headB j))=false ∧
      F.lo ((S paid).tapeB (texSelectedArithReverseAddress here.headB j))=decide (i=0) ∧
      F.hi ((S paid).tapeB (texSelectedArithReverseAddress here.headB j))=decide (i+1=u)
    exact ⟨got.1,got.2.1.trans sameLo,got.2.2.trans sameHi⟩

end TwoTapes.Physical.Preparation

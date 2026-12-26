module
public import WindowTexActualSelectedExpandedArithmeticAtFirstStopMaterial
public import WindowTexActualSelectedShortShelfStaticObserversMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact measured first-stop interpose, without assuming a future
arithmetic output. The same prefix runs on the expanded controller;
the positive suffix executes its actual launch row on the first paid tick. -/
theorem texActualSelectedExpandedArithmeticAtFirstStopShortShelfMaterial {a b r p : Nat}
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
    let bank:=texActualSelectedConcreteArithmeticBank hw ha hA hr h0 hc hb hp hB hbody hret
    let _S:=run bank (phaseSpliceView (0:Fin 8) here)
    ∀ z,texActualSelectedShortShelfObserverMaterial hb hp hB hbody hret (final.tapeB z)=
      texActualSelectedShortShelfObserverMaterial hb hp hB hbody hret (here.tapeB z) := by
  intro N W R here handoff L e u m reached before long short width aGrant bGrant T Q paid final bank S
  obtain ⟨pre,tail⟩:=runPhaseSpliceAtFirst W bank handoff (0:Fin 8) initial cut reached before
  have post : ∀ t,0<t→t≤paid→Q (cut+t)=phaseSpliceNewCfg N (S t) := by
    intro t ht _
    cases t with
    | zero => omega
    | succ t => exact tail t
  let seed:=phaseSpliceView (0:Fin 8) here
  obtain ⟨measured,_,_⟩:=texActualSelectedConcreteArithmeticMeasured hw ha hA hr h0 hc hb hp hB hbody hret
    seed rfl s positive ownsA ownsB arithB long short width aGrant bGrant
  have up : 0<u := (texActualSelectedArithmeticScale s positive).1
  have pp : 0<paid := by
    dsimp [paid]
    split <;> omega
  have finalEq : final=phaseSpliceNewCfg N (S paid) := post paid pp (Nat.le_refl _)
  intro z
  have BProj : final.tapeB z=(S paid).tapeB z := congrArg (fun x=>x.tapeB z) finalEq
  rw [BProj]
  rcases measured.rowCustody paid (Nat.le_refl _) z with echo|wrote
  · exact congrArg (texActualSelectedShortShelfObserverMaterial hb hp hB hbody hret) echo
  · obtain ⟨i,_,_,word⟩ := wrote
    rw [word]
    change texActualSelectedShortShelfObserverMaterial hb hp hB hbody hret
      (texActualSelectedArithAuthorWord h0 hc hb hp hB hbody hret (here.tapeB z)
        (decide (i+1=u)) (decide (i=0)))=_
    unfold texActualSelectedArithAuthorWord texFixedArithBReplace
    exact texActualSelectedShortShelfSecondPutHeldMaterial hb hp hB hbody hret _ _

end TwoTapes.Physical.Preparation

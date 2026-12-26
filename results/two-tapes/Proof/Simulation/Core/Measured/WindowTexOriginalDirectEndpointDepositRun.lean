module
public import WindowTexOriginalSharedNestedDepositRun
public import WindowTexOriginalActualDetectorFieldPrimitiveCore

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- For this read-only A interface, present the dedicated endpoint to
the literal source-driven deposit decoder. This is only an observation
of a scanned word: no physical A word is rewritten or rewrapped. -/
def texOriginalDirectDepositAView {p h : Nat} (hp : 0<p)
    (w : Fin (TexOriginalDirectEndpointA (2*(p*h)))) : Fin (2*(p*h)) :=
  let raw := texOriginalDirectEndpointOld w
  stationaryTaggedSlotPut hp raw (stationaryTaggedSlotData hp raw) (texOriginalDirectEndpointBit w)

theorem texOriginalDirectDepositAViewFields {p h : Nat} (hp : 0<p)
    (w : Fin (TexOriginalDirectEndpointA (2*(p*h)))) :
    stationaryTaggedSlotData hp (texOriginalDirectDepositAView hp w)=
      stationaryTaggedSlotData hp (texOriginalDirectEndpointOld w) ∧
    stationaryTaggedSlotLast (texOriginalDirectDepositAView hp w)=texOriginalDirectEndpointBit w :=
  (stationaryTaggedSlotPutFields hp _ _ _).2

def texOriginalDirectEndpointDepositTable {p b h : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) :
    Table 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b) :=
  fun q x y =>
    let r := texOriginalSharedNestedDepositTable hp hd hh hr q (texOriginalDirectDepositAView hp x) y
    ⟨r.state,x,r.writeB,r.moveA,r.moveB⟩

def texOriginalDirectDepositCfgView {q p b h : Nat} (hp : 0<p)
    (x : Configuration q (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b)) :
    Configuration q (2*(p*h)) (TexOriginalSharedFrameB p b) :=
  ⟨x.state,(fun z=>texOriginalDirectDepositAView hp (x.tapeA z)),x.tapeB,x.headA,x.headB⟩

private theorem texOriginalDirectDepositOldAReadOnly {p b h : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (q : Fin 2) (x : Fin (2*(p*h))) (y : Fin (TexOriginalSharedFrameB p b)) :
    (texOriginalSharedNestedDepositTable hp hd hh hr q x y).writeA=x := by
  unfold texOriginalSharedNestedDepositTable packedBFieldLiftTable stationaryNestedDepositTable
    nestedExchangeTable stationarySourceDrivenCopy
  dsimp only
  by_cases live : q=0
  · rw [ite_eq_left live]
    split <;> rfl
  · rw [ite_eq_right live]

/-- Exact physical transport of the old guided deposit through the
new A endpoint observation. All three old protected B overlays are
still preserved by the same original B writers; full original A held. -/
theorem texOriginalDirectEndpointDepositRun {p b h : Nat} (hp : 0<p)
    (hd : 0<2*(p*(UnitRulerB b))) (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (c : Configuration 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b))
    (t : Nat) :
    let T := texOriginalDirectEndpointDepositTable hp hd hh hr
    let R := run T c t
    texOriginalDirectDepositCfgView hp R=
      run (texOriginalSharedNestedDepositTable hp hd hh hr) (texOriginalDirectDepositCfgView hp c) t ∧
    R.tapeA=c.tapeA := by
  intro T R
  let U := texOriginalSharedNestedDepositTable (h:=h) hp hd hh hr
  have echo {a : Nat} (w : Int → Fin a) (z : Int) : overwrite w z (w z)=w := by
    funext l
    by_cases h : l=z <;> simp [overwrite,h]
  have stepEq (x : Configuration 2 (TexOriginalDirectEndpointA (2*(p*h))) (TexOriginalSharedFrameB p b)) :
      texOriginalDirectDepositCfgView hp (step T x)=step U (texOriginalDirectDepositCfgView hp x) ∧
      (step T x).tapeA=x.tapeA := by
    let raw := texOriginalDirectDepositCfgView hp x
    let r := U x.state (texOriginalDirectDepositAView hp (x.tapeA x.headA)) (x.tapeB x.headB)
    have a : r.writeA=raw.tapeA x.headA := texOriginalDirectDepositOldAReadOnly hp hd hh hr _ _ _
    have actual : (step T x).tapeA=x.tapeA := echo x.tapeA x.headA
    refine ⟨?_,actual⟩
    change (⟨r.state,(fun z=>texOriginalDirectDepositAView hp ((step T x).tapeA z)),
      overwrite x.tapeB x.headB r.writeB,x.headA+r.moveA.delta,x.headB+r.moveB.delta⟩ :
        Configuration 2 (2*(p*h)) (TexOriginalSharedFrameB p b)) =
      ⟨r.state,overwrite raw.tapeA x.headA r.writeA,overwrite x.tapeB x.headB r.writeB,
        x.headA+r.moveA.delta,x.headB+r.moveB.delta⟩
    rw [actual,a,echo]
    rfl
  induction t with
  | zero => exact ⟨rfl,rfl⟩
  | succ t ih =>
    let x := run T c t
    obtain ⟨same,held⟩ := stepEq x
    exact ⟨same.trans (congrArg (step U) ih.1),held.trans ih.2⟩

end TwoTapes.Physical.Preparation

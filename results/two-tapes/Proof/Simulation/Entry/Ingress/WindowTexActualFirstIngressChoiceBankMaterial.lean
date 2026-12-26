module
public import WindowTexChildHeaderPackedClassifier

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Exact original three-mode first/later ingress branch selector on the
true physically scanned short-high bit. This is the one paid stationary
child branch selection, distinct from the startup's revised +2 classifier. -/
def texActualFirstIngressChoiceTableMaterial {a b : Nat} (high : Fin a→Bool) : Table 3 a b :=
  fun q x y=>if q=0 then
    ⟨if high x then 1 else 2,x,y,.stay,.stay⟩ else ⟨q,x,y,.stay,.stay⟩

theorem texActualFirstIngressChoiceAtStagedLowMaterial {a b : Nat}
    (high : Fin a→Bool) (c : Configuration 3 a b) (entry : c.state=0)
    (e : Nat) (chart : ∀ i<2^e,high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=2^e)) :
    let T : Table 3 a b := fun q x y=>if q=0 then
      ⟨if high x then 1 else 2,x,y,.stay,.stay⟩ else ⟨q,x,y,.stay,.stay⟩
    run T c 1=⟨if e=0 then 1 else 2,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
  intro T
  have h := (texShortAHeaderClassifier c.tapeA c.headA high e chart).1
  have echo {n : Nat} (f : Int→Fin n) (z : Int) : overwrite f z (f z)=f := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  change step T c=_
  unfold step
  simp only [T,entry,ite_true,h]
  rw [echo,echo]
  by_cases eq : e=0 <;> simp [eq,Motion.delta]

/-- This exact finite table has the genuine one-tick result: code1 is
zero-scale child and code2 is positive-scale child. The actual staged
short-high word chart is the physical premise, never a supplied trace. -/
theorem texActualFirstIngressChoiceTablePaidMaterial {a b : Nat}
    (high : Fin a→Bool) (c : Configuration 3 a b) (entry : c.state=0)
    (e : Nat) (chart : ∀ i<2^e,high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=2^e)) :
    run (texActualFirstIngressChoiceTableMaterial high) c 1=
      ⟨if e=0 then 1 else 2,c.tapeA,c.tapeB,c.headA,c.headB⟩ :=
  texActualFirstIngressChoiceAtStagedLowMaterial high c entry e chart

end TwoTapes.Physical.Preparation

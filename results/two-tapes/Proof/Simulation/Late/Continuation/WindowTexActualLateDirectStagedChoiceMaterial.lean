module
public import WindowTexChildHeaderPackedClassifier
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The one paid stationary branch reads the actual selected short high.
Mode1 is zero sibling; mode2 is positive sibling. -/
def texActualLateDirectStagedChoiceTableMaterial {a b:Nat} (high:Fin a→Bool) : Table 3 a b :=
  fun q x y=>if q=0 then ⟨if high x then 1 else 2,x,y,.stay,.stay⟩ else ⟨q,x,y,.stay,.stay⟩

/-- Both branch decisions come from the physically scanned retained
short high bit at the actual A slot low. In particular s=1,2 gives
e=0, not a fake positive header. Exactly one paid hold row. -/
theorem texActualLateDirectStagedChoiceMeasuredMaterial {a b : Nat}
    (high : Fin a→Bool) (c : Configuration 3 a b) (entry : c.state=0)
    (e : Nat) (chart : ∀ i<2^e,high (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=2^e)) :
    let T := texActualLateDirectStagedChoiceTableMaterial (b:=b) high
    run T c 1=⟨if e=0 then 1 else 2,c.tapeA,c.tapeB,c.headA,c.headB⟩ := by
  intro T
  have h := (texShortAHeaderClassifier c.tapeA c.headA high e chart).1
  have echo {n : Nat} (f : Int→Fin n) (z : Int) : overwrite f z (f z)=f := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  change step T c=_
  unfold step
  simp only [T,texActualLateDirectStagedChoiceTableMaterial,entry,ite_true,h]
  rw [echo,echo]
  by_cases eq : e=0 <;> simp [eq,Motion.delta]

end TwoTapes.Physical.Preparation

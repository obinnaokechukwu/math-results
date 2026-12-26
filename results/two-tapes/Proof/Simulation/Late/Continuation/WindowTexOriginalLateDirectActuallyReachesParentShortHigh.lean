module
public import WindowTexActualFirstReturnTwoLeftMaterial
public import WindowTexParentBIngressTwoControls
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Two parked B echo rows from returned Bc to the parent's own short
high Bc−2. The opcode is only crossed, never read or written as a stop. -/
def texOriginalLateDirectTwoPaidBackToShortHigh {a b : Nat} : Table 3 a b :=
  fun q x y =>
    if q=0 then ⟨1,x,y,.stay,.left⟩
    else if q=1 then ⟨2,x,y,.stay,.left⟩ else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalLateDirectActuallyReachesParentShortHigh {a b : Nat}
    (c : Configuration 3 a b) (start : c.state=0) (Bc : Int) (atBc : c.headB=Bc)
    (ownsA ownsB : Int → Prop) (park : ownsA c.headA)
    (lease : ∀ i≤2,ownsB (Bc-Int.ofNat i)) :
    ReadOnlyBankRun (texOriginalLateDirectTwoPaidBackToShortHigh (a:=a) (b:=b)) c
      2 2 c.headA (Bc-2) ownsA ownsB := by
  have h:=texActualFirstReturnTwoLeftMeasuredMaterial c start ownsA ownsB park
    (fun i hi=>by rw [atBc]; exact lease i hi)
  rw [atBc] at h
  exact h

end TwoTapes.Physical.Preparation

module
public import WindowTexOriginalSiblingCounterLowToBc
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The original arithmetic ruler meets the painted short high. Pay
the measured guide seek and hold there to start even pass zero. -/
theorem texOriginalLaterDirectCounterLowActuallyReachesShortHigh {a b raw : Nat}
    (F : TexSlotCounterLens b raw)
    (c : Configuration 2 a b) (start : c.state=0)
    (u : Nat) (uPos : 0<u)
    (H : Int) (arithmeticHigh : c.headB+Int.ofNat (u-1)=H)
    (arithMark : ∀ i<u,F.hi (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=u))
    (ownsA ownsB : Int → Prop) (park : ownsA c.headA)
    (arithLease : ∀ i<u,ownsB (c.headB+Int.ofNat i)) :
    let hi := texOriginalSiblingCounterHighSeek (a:=a) F.hi
    ReadOnlyBankRun hi c u 1 c.headA H ownsA ownsB := by
  intro hi
  have rightAddr (i : Nat) : signedRulerAddress c.headB .right i=c.headB+Int.ofNat i := by
    change c.headB+1*Int.ofNat i=c.headB+Int.ofNat i
    rw [Int.one_mul]
  obtain ⟨live,hit,pose,frames⟩ := texMeasuredParkedBSeek hi (0 : Fin 2) (1 : Fin 2) F.hi .right
    (fun x y=>by simp [hi,texOriginalSiblingCounterHighSeek]) c u uPos start
    (fun i h=>by rw [rightAddr]; exact arithMark i h) ownsA ownsB park
    (fun i h=>by rw [rightAddr]; exact arithLease i h)
  have atHigh : (run hi c u).headB=H := (pose.trans (rightAddr (u-1))).trans arithmeticHigh
  obtain ⟨atA,tapeA,tapeB,_,_⟩ := frames u (Nat.le_refl _)
  have eta (x : Configuration 2 a b) :
      x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by cases x; rfl
  refine ⟨?_,?_,?_⟩
  · intro t cap
    rw [live t cap]
    decide
  · calc
      run hi c u=⟨(run hi c u).state,(run hi c u).tapeA,(run hi c u).tapeB,
        (run hi c u).headA,(run hi c u).headB⟩ := eta _
      _=⟨1,c.tapeA,c.tapeB,c.headA,H⟩ := by rw [hit,atA,tapeA,tapeB,atHigh]
  · intro t cap
    exact (frames t cap).2.2.2

end TwoTapes.Physical.Preparation

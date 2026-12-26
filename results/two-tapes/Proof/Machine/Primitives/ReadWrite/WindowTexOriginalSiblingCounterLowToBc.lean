module
public import WindowTexCyclicMeasuredParkedBSeek
public import WindowTexParentBIngressTwoControls
public import WindowPhysicalReadOnlyBankAppend
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

def texOriginalSiblingCounterHighSeek {a b : Nat} (hi : Fin b → Bool) : Table 2 a b :=
  fun q x y => if q=0 then
    ⟨if hi y then 1 else 0,x,y,.stay,if hi y then .stay else .right⟩
  else ⟨q,x,y,.stay,.stay⟩

/-- From the actual next A slot low / arithmetic low, find the first
protected arithmetic high, then execute the two original B ingress
rows to Bc. No copy/trim/header has been inferred from reaching Bc. -/
theorem texOriginalSiblingCounterLowToBc {a b : Nat}
    (hi : Fin b → Bool) (seed : Configuration 2 a b) (start : seed.state=0)
    (u : Nat) (pos : 0<u) (Bc : Int)
    (high : seed.headB+Int.ofNat (u-1)=Bc-2)
    (chart : ∀ i<u,hi (seed.tapeB (seed.headB+Int.ofNat i))=decide (i+1=u))
    (ownsA ownsB : Int → Prop)
    (parked : ownsA seed.headA)
    (arithmetic : ∀ i<u,ownsB (seed.headB+Int.ofNat i))
    (ingress : ∀ i≤2,ownsB (Bc-2+Int.ofNat i)) :
    let seek := texOriginalSiblingCounterHighSeek (a:=a) hi
    let T := phaseSpliceTable seek (texParentTwoStepBIngress (a:=a) (b:=b)) (1 : Fin 2) (0 : Fin 3)
    ReadOnlyBankRun T (phaseSpliceOldCfg 3 seed) (u+2) (phaseSpliceNewMode 2 (2 : Fin 3))
      seed.headA Bc ownsA ownsB := by
  intro seek T
  have addr (i : Nat) : signedRulerAddress seed.headB .right i=seed.headB+Int.ofNat i := by
    change seed.headB+1*Int.ofNat i=seed.headB+Int.ofNat i
    rw [Int.one_mul]
  obtain ⟨early,stop,atHigh,all⟩ := texMeasuredParkedBSeek seek (0 : Fin 2) (1 : Fin 2)
    hi .right (fun x y => by simp [seek,texOriginalSiblingCounterHighSeek]) seed u pos start
    (fun i h => by rw [addr]; exact chart i h) ownsA ownsB parked
    (fun i h => by rw [addr]; exact arithmetic i h)
  have first : ReadOnlyBankRun seek seed u 1 seed.headA (Bc-2) ownsA ownsB := by
    refine ⟨?_,?_,?_⟩
    · intro t cap
      rw [early t cap]
      decide
    · obtain ⟨atA,holdA,holdB,_,_⟩ := all u (Nat.le_refl _)
      rw [addr,high] at atHigh
      have exactCfg (x : Configuration 2 a b) :
          x=⟨x.state,x.tapeA,x.tapeB,x.headA,x.headB⟩ := by cases x; rfl
      calc
        run seek seed u=⟨(run seek seed u).state,(run seek seed u).tapeA,(run seek seed u).tapeB,
          (run seek seed u).headA,(run seek seed u).headB⟩ := exactCfg _
        _=⟨1,seed.tapeA,seed.tapeB,seed.headA,Bc-2⟩ := by rw [stop,atA,holdA,holdB,atHigh]
    · intro t cap
      exact (all t cap).2.2.2
  let x : Configuration 3 a b := ⟨0,seed.tapeA,seed.tapeB,seed.headA,Bc-2⟩
  obtain ⟨frames,no,_,_⟩ := texParentTwoStepBIngressMeasured x Bc rfl rfl
    ownsA ownsB parked ingress
  have frame := frames 2 (by decide)
  have endB : Bc-2+Int.ofNat 2=Bc := by
    change Bc-2+2=Bc
    omega
  have second : ReadOnlyBankRun texParentTwoStepBIngress x 2 2 seed.headA Bc ownsA ownsB := by
    refine ⟨no,?_,?_⟩
    · have atEnd := frame.1
      rw [endB] at atEnd
      exact atEnd
    · intro t cap
      exact (frames t cap).2
  exact readOnlyBankAppend seek texParentTwoStepBIngress seed u 2 1 0 2 seed.headA (Bc-2)
    seed.headA Bc ownsA ownsB first second (by decide)

end TwoTapes.Physical.Preparation

module
public import WindowTexActualMovingPadTwoTerminalsMaterial
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Original six fixed cohort controls: actual sentinel test,
two-state reflected paint, whole-slot tail, B mirror rewind,
one physical step to next slot. Nothing in the controller
depends on N or runtime strip lengths. -/
def texActualBroadcastCohortTableMaterial {a b : Nat}
    (sentinel : Fin a→Bool) (paint tail back : Table 2 a b) : Table 6 a b :=
  fun q x y=>match q.val with
  | 0=>⟨if sentinel x then 5 else 1,x,y,.stay,.stay⟩
  | 1=>let row:=paint 0 x y
       ⟨if row.state=0 then 1 else 2,row.writeA,row.writeB,row.moveA,row.moveB⟩
  | 2=>let row:=tail 0 x y
       ⟨if row.state=0 then 2 else 3,row.writeA,row.writeB,row.moveA,row.moveB⟩
  | 3=>let row:=back 0 x y
       ⟨if row.state=0 then 3 else 4,row.writeA,row.writeB,row.moveA,row.moveB⟩
  | 4=>⟨0,x,y,.right,.stay⟩
  | _=>⟨q,x,y,.stay,.stay⟩

def texActualBroadcastCohortEmbedMaterial {a b : Nat} (c : Configuration 2 a b)
    (live done : Fin 6) : Configuration 6 a b :=
  ⟨if c.state=0 then live else done,c.tapeA,c.tapeB,c.headA,c.headB⟩

theorem texActualBroadcastRunAppendMaterial {q a b : Nat}
    (T : Table q a b) (c : Configuration q a b) (u v : Nat) : run T (run T c u) v=run T c (u+v) := by
  induction v with
  | zero => rfl
  | succ v ih => exact congrArg (step T) ih

/-- Actual ordinary iteration replay on the one original six
row cohort table. Three measured two-state first-hit
runs are the literal successive views of reached physical
configurations, not separate supplied endpoint tapes. Their
rows are embedded exactly; first sentinel test and final
right step are actual paid physical rows. -/
theorem texActualBroadcastCohortOrdinaryReplayMaterial {a b : Nat}
    (sentinel : Fin a→Bool) (paint tail back : Table 2 a b)
    (c : Configuration 6 a b) (entry : c.state=0) (ordinary : sentinel (c.tapeA c.headA)=false)
    (p q r : Nat) :
    let T:=texActualBroadcastCohortTableMaterial sentinel paint tail back
    let front:=phaseSpliceView (0:Fin 2) c
    let x1:=run paint front p
    let tailSeed:=phaseSpliceView (0:Fin 2) x1
    let x2:=run tail tailSeed q
    let backSeed:=phaseSpliceView (0:Fin 2) x2
    let x3:=run back backSeed r
    (∀ t<p,(run paint front t).state=0) → x1.state=1 →
    (∀ t<q,(run tail tailSeed t).state=0) → x2.state=1 →
    (∀ t<r,(run back backSeed t).state=0) → x3.state=1 →
    (∀ t≤p,run T c (1+t)=texActualBroadcastCohortEmbedMaterial (run paint front t) 1 2) ∧
    (∀ t≤q,run T c (1+p+t)=texActualBroadcastCohortEmbedMaterial (run tail tailSeed t) 2 3) ∧
    (∀ t≤r,run T c (1+p+q+t)=texActualBroadcastCohortEmbedMaterial (run back backSeed t) 3 4) ∧
    run T c (1+p+q+r+1)=⟨0,x3.tapeA,x3.tapeB,x3.headA+1,x3.headB⟩ := by
  intro T front x1 tailSeed x2 backSeed x3 first firstHit second secondHit third thirdHit
  have echo {d : Nat} (f : Int→Fin d) (z : Int) : overwrite f z (f z)=f := by
    funext v
    by_cases eq : v=z <;> simp [overwrite,eq]
  have activate : run T c 1=texActualBroadcastCohortEmbedMaterial front 1 2 := by
    change step T c=_
    unfold step T texActualBroadcastCohortTableMaterial
    dsimp only
    rw [entry]
    simp [ordinary,echo,Motion.delta,front,phaseSpliceView,texActualBroadcastCohortEmbedMaterial]
  have paintRows (i : Fin 2) (hi : i=0) (x : Fin a) (y : Fin b) :
      let row:=paint i x y
      T (if i=0 then 1 else 2) x y=⟨if row.state=0 then 1 else 2,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    subst i
    rfl
  have tailRows (i : Fin 2) (hi : i=0) (x : Fin a) (y : Fin b) :
      let row:=tail i x y
      T (if i=0 then 2 else 3) x y=⟨if row.state=0 then 2 else 3,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    subst i
    rfl
  have backRows (i : Fin 2) (hi : i=0) (x : Fin a) (y : Fin b) :
      let row:=back i x y
      T (if i=0 then 3 else 4) x y=⟨if row.state=0 then 3 else 4,row.writeA,row.writeB,row.moveA,row.moveB⟩ := by
    subst i
    rfl
  have firstPhase (t : Nat) (ht : t≤p) : run T c (1+t)=texActualBroadcastCohortEmbedMaterial (run paint front t) 1 2 := by
    rw [←texActualBroadcastRunAppendMaterial T c 1 t,activate]
    exact texActualMovingMappedBankReplayMaterial paint T (fun i=>if i=0 then 1 else 2) (fun i=>i=0)
      paintRows front p first t ht
  have tailStart : run T c (1+p)=texActualBroadcastCohortEmbedMaterial tailSeed 2 3 := by
    rw [firstPhase p le_rfl]
    change texActualBroadcastCohortEmbedMaterial x1 1 2=_
    unfold texActualBroadcastCohortEmbedMaterial tailSeed phaseSpliceView
    rw [firstHit]
    rfl
  have secondPhase (t : Nat) (ht : t≤q) : run T c (1+p+t)=texActualBroadcastCohortEmbedMaterial (run tail tailSeed t) 2 3 := by
    rw [←texActualBroadcastRunAppendMaterial T c (1+p) t,tailStart]
    exact texActualMovingMappedBankReplayMaterial tail T (fun i=>if i=0 then 2 else 3) (fun i=>i=0)
      tailRows tailSeed q second t ht
  have backStart : run T c (1+p+q)=texActualBroadcastCohortEmbedMaterial backSeed 3 4 := by
    rw [secondPhase q le_rfl]
    change texActualBroadcastCohortEmbedMaterial x2 2 3=_
    unfold texActualBroadcastCohortEmbedMaterial backSeed phaseSpliceView
    rw [secondHit]
    rfl
  have thirdPhase (t : Nat) (ht : t≤r) : run T c (1+p+q+t)=texActualBroadcastCohortEmbedMaterial (run back backSeed t) 3 4 := by
    rw [←texActualBroadcastRunAppendMaterial T c (1+p+q) t,backStart]
    exact texActualMovingMappedBankReplayMaterial back T (fun i=>if i=0 then 3 else 4) (fun i=>i=0)
      backRows backSeed r third t ht
  refine ⟨firstPhase,secondPhase,thirdPhase,?_⟩
  change step T (run T c (1+p+q+r))=_
  rw [thirdPhase r le_rfl]
  change step T (texActualBroadcastCohortEmbedMaterial x3 3 4)=_
  have atEnd : texActualBroadcastCohortEmbedMaterial x3 3 4=⟨4,x3.tapeA,x3.tapeB,x3.headA,x3.headB⟩ := by
    unfold texActualBroadcastCohortEmbedMaterial
    rw [thirdHit]
    rfl
  rw [atEnd]
  have finalRow : T 4 (x3.tapeA x3.headA) (x3.tapeB x3.headB)=
      ⟨0,x3.tapeA x3.headA,x3.tapeB x3.headB,.right,.stay⟩ := rfl
  unfold step
  dsimp only
  rw [finalRow]
  dsimp only
  simp only [echo,Motion.delta,Int.add_zero]

end TwoTapes.Physical.Preparation

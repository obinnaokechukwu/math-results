module
public import WindowTexActualQuietPhysicalWorkConcatMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual second prefix is seeded at the reached first prefix.
Its true B lower, A full echo, and B exterior concatenate the
first paid prefix's actual physical observer custody. -/
theorem texActualMovingPrePrefixFenceConcatMaterial {q a b:Nat}{V:Type}
    (S:Table q a b)(x stage:Configuration q a b)(p n:Nat)(W:Int)(obs:Fin a→V)
    (stageEq:run S x p=stage)
    (lower₁:∀ t≤p,W≤(run S x t).headB)
    (lower₂:∀ t≤n,W≤(run S stage t).headB)
    (held₁:∀ t≤p,∀ z,obs ((run S x t).tapeA z)=obs (x.tapeA z))
    (held₂:∀ t≤n,(run S stage t).tapeA=stage.tapeA)
    (off₁:∀ t≤p,∀ z,z<W→(run S x t).tapeB z=x.tapeB z)
    (off₂:∀ t≤n,∀ z,z<W→(run S stage t).tapeB z=stage.tapeB z):
    (∀ t≤p+n,W≤(run S x t).headB) ∧
    (∀ t≤p+n,∀ z,obs ((run S x t).tapeA z)=obs (x.tapeA z)) ∧
    (∀ t≤p+n,∀ z,z<W→(run S x t).tapeB z=x.tapeB z) :=by
  have heldStage (z:Int):obs (stage.tapeA z)=obs (x.tapeA z):=by
    rw [←stageEq]
    exact held₁ p le_rfl z
  have offStage (z:Int)(hz:z<W):stage.tapeB z=x.tapeB z:=by
    rw [←stageEq]
    exact off₁ p le_rfl z hz
  have splitDate (t:Nat)(ht:t≤p+n)(h:p<t):
      p+(t-p)=t ∧ t-p≤n ∧ run S x t=run S stage (t-p):=by
    have eq:p+(t-p)=t:=by omega
    have bound:t-p≤n:=by omega
    refine ⟨eq,bound,?_⟩
    calc
      run S x t=run S x (p+(t-p)):=congrArg (run S x) eq.symm
      _=run S (run S x p) (t-p):=texActualPhysicalRunAddMaterial S x p (t-p)
      _=run S stage (t-p):=congrArg (fun c=>run S c (t-p)) stageEq
  refine ⟨?_,?_,?_⟩
  · intro t ht
    by_cases first:t≤p
    · exact lower₁ t first
    · have h:=splitDate t ht (by omega)
      rw [h.2.2]
      exact lower₂ _ h.2.1
  · intro t ht z
    by_cases first:t≤p
    · exact held₁ t first z
    · have h:=splitDate t ht (by omega)
      rw [h.2.2,held₂ _ h.2.1]
      exact heldStage z
  · intro t ht z hz
    by_cases first:t≤p
    · exact off₁ t first z hz
    · have h:=splitDate t ht (by omega)
      rw [h.2.2,off₂ _ h.2.1 z hz]
      exact offStage z hz

end TwoTapes.Physical.Preparation

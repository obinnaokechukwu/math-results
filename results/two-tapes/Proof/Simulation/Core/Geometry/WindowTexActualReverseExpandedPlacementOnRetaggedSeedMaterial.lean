module
public import WindowTexRefinedActualReverseExpandedPlacement
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The same literal reverse placement measured from its actual
retagged start configuration, at abstract raw carrier sizes. This
does not change the run, seed tapes, or paid clock. -/
theorem texActualReverseExpandedPlacementOnRetaggedSeedMaterial {a b : Nat}
    (n L m : Nat) (longLo longHi shortLo shortHi : Fin a→Bool)
    (seed : Configuration (4*(n+2)+16) a b) (entry : seed.state=0)
    (mp : 0<m) (fit : m≤L)
    (long : ∀ i<L,let w:=seed.tapeA (seed.headA+Int.ofNat i)
      longLo w=decide (i=0) ∧ longHi w=decide (i+1=L))
    (short : ∀ i<m,let w:=seed.tapeA (seed.headA+Int.ofNat i)
      shortLo w=decide (i=0) ∧ shortHi w=decide (i+1=m))
    (ownsA ownsB : Int→Prop)
    (leaseA : ∀ i<L,ownsA (seed.headA+Int.ofNat i))
    (leaseB : ∀ i≤((n+2)*m-1)+4*L,ownsB (seed.headB-Int.ofNat i)) :
    ReadOnlyBankRun (texRefinedActualReverseExpandedPlacement n longLo longHi shortLo shortHi)
      seed ((n+2)*(m+m)+4*(L+L)) ⟨4*(n+2)+16-1,by omega⟩
      seed.headA (seed.headB-Int.ofNat (((n+2)*m-1)+4*L)) ownsA ownsB := by
  let c : Configuration 2 a b := ⟨0,seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩
  have measured := texRefinedActualReverseExpandedPlacementMeasured n L m longLo longHi shortLo shortHi
    c rfl mp fit long short ownsA ownsB leaseA leaseB
  let rawSeed : Configuration (4*(n+2)+16) a b :=
    ⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
  have eta : seed=⟨seed.state,seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩ := by cases seed; rfl
  have same : rawSeed=seed := by
    calc
      rawSeed=⟨seed.state,seed.tapeA,seed.tapeB,seed.headA,seed.headB⟩ := by
        rw [entry]
      _=seed := eta.symm
  change ReadOnlyBankRun (texRefinedActualReverseExpandedPlacement n longLo longHi shortLo shortHi)
    rawSeed ((n+2)*(m+m)+4*(L+L)) ⟨4*(n+2)+16-1,by omega⟩
    seed.headA (seed.headB-Int.ofNat (((n+2)*m-1)+4*L)) ownsA ownsB at measured
  rw [same] at measured
  exact measured

end TwoTapes.Physical.Preparation

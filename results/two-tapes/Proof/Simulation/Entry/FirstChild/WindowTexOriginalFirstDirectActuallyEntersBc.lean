module
public import WindowTexOriginalRetainedRightGuideMaterial
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The first direct pays the real right-guide search, then one
literal read-only right tick into Bc before authoring child header
and the original distinct code1. This bank never authors code3. -/
def texOriginalFirstDirectReadOnlyEnterBc {a b : Nat} (guide : Fin b→Bool) : Table 4 a b :=
  let seek:=texOriginalRetainedSeekParentRight (a:=a) guide
  let advance : Table 2 a b := fun q x y=>if q=0 then ⟨1,x,y,.stay,.right⟩ else ⟨q,x,y,.stay,.stay⟩
  phaseSpliceTable seek advance (1:Fin 2) (0:Fin 2)

theorem texOriginalFirstDirectActuallyEntersBc {a b : Nat} (guide : Fin b→Bool)
    (c : Configuration 2 a b) (entry : c.state=0)
    (D Bc : Int) (atB : c.headB=D) (span : D≤Bc-1)
    (chart : ∀ z,D≤z→z≤Bc-1→guide (c.tapeB z)=decide (z=Bc-1))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (corridor : ∀ z,D≤z→z≤Bc-1→ ownsB z) (landing : ownsB Bc) :
    ReadOnlyBankRun (texOriginalFirstDirectReadOnlyEnterBc (a:=a) guide)
      (phaseSpliceOldCfg 2 c) (((Bc-1)-D).toNat+1+1) (3:Fin 4) c.headA Bc ownsA ownsB := by
  let seek:=texOriginalRetainedSeekParentRight (a:=a) guide
  let advance : Table 2 a b := fun q x y=>if q=0 then ⟨1,x,y,.stay,.right⟩ else ⟨q,x,y,.stay,.stay⟩
  let len:=((Bc-1)-D).toNat+1
  have order : c.headB≤Bc-1 := atB.symm ▸ span
  have actualChart : ∀ z,c.headB≤z→z≤Bc-1→guide (c.tapeB z)=decide (z=Bc-1) := by
    rw [atB]
    exact chart
  have actualCorridor : ∀ z,c.headB≤z→z≤Bc-1→ ownsB z := by
    rw [atB]
    exact corridor
  have first : ReadOnlyBankRun seek c len 1 c.headA (Bc-1) ownsA ownsB := by
    have h:=texOriginalRetainedActualParentRight guide c entry (Bc-1) order actualChart ownsA ownsB park actualCorridor
    rw [atB] at h
    exact h
  let x : Configuration 2 a b:=⟨0,c.tapeA,c.tapeB,c.headA,Bc-1⟩
  have echo {n : Nat} (w : Int→Fin n) (z : Int) : overwrite w z (w z)=w := by
    funext l
    by_cases h:l=z <;> simp [overwrite,h]
  have actual:run advance x 1=⟨1,c.tapeA,c.tapeB,c.headA,Bc⟩ := by
    change step advance x=_
    unfold step
    change (⟨1,overwrite c.tapeA c.headA (c.tapeA c.headA),overwrite c.tapeB (Bc-1) (c.tapeB (Bc-1)),
      c.headA+0,Bc-1+1⟩ : Configuration 2 a b)=_
    rw [echo,echo,Int.add_zero,Int.sub_add_cancel]
  have second : ReadOnlyBankRun advance x 1 1 c.headA Bc ownsA ownsB := by
    refine ⟨?_,actual,?_⟩
    · intro t ht
      have h:t=0 := by omega
      subst t
      change (0 : Fin 2) ≠ 1
      decide
    · intro t ht
      have either:t=0 ∨ t=1 := by omega
      rcases either with h|h
      · subst t
        exact ⟨park,corridor (Bc-1) span le_rfl⟩
      · subst t
        rw [actual]
        exact ⟨park,landing⟩
  exact readOnlyBankAppend seek advance c len 1 (1:Fin 2) (0:Fin 2) (1:Fin 2)
    c.headA (Bc-1) c.headA Bc ownsA ownsB first second (by omega)

end TwoTapes.Physical.Preparation

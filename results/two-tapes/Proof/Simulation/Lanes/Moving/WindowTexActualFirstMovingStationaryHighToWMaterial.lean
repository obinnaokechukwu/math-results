module
public import WindowTexActualEpochMeasuredBankAppend
public import WindowGeneralTaggedSeek
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- New literal same-width first moving launch seek. The known
stationary D-high is confirmed on its actual cell and the final
paid row also moves B to adjacent W-left. A is parked, both tapes
are read-only. This is a fresh construction, not a recovered
historical row identity. -/
def texActualFirstMovingStationaryHighToWTableMaterial {a b : Nat}
    (high : Fin b→Bool) : Table 2 a b :=
  fun q x y=>if q=0 then ⟨if high y then 1 else 0,x,y,.stay,.right⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texActualFirstMovingStationaryHighToWMeasuredMaterial {a b : Nat}
    (high : Fin b→Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (n : Nat) (np : 0<n)
    (chart : ∀ i<n,high (c.tapeB (c.headB+Int.ofNat i))=decide (i+1=n))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i≤n,ownsB (c.headB+Int.ofNat i)) :
    let T:=texActualFirstMovingStationaryHighToWTableMaterial (a:=a) high
    let R:=run T c
    TexEpochMeasuredBankCut T c n 1 ownsA ownsB ∧
    R n=⟨1,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat n⟩ := by
  intro T R
  have echo {d : Nat} (f : Int→Fin d) (z : Int) : overwrite f z (f z)=f := by
    funext t
    by_cases loc : t=z <;> simp [overwrite,loc]
  have advance (i : Nat) : c.headB+Int.ofNat i+1=c.headB+Int.ofNat (i+1)  := by
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one,Int.add_assoc]
  have go (i : Nat) (hi : i<n) : R i=⟨0,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat i⟩ := by
    induction i with
    | zero=>
      change c=_
      cases c
      simp_all
    | succ i ih=>
      have atI:=ih (by omega)
      have bit:=chart i (by omega)
      rw [decide_eq_false (by omega : i+1≠n)] at bit
      change step T (R i)=_
      rw [atI]
      unfold step
      dsimp only
      have row : T 0 (c.tapeA c.headA) (c.tapeB (c.headB+Int.ofNat i))=
          ⟨0,c.tapeA c.headA,c.tapeB (c.headB+Int.ofNat i),.stay,.right⟩ := by
        unfold T texActualFirstMovingStationaryHighToWTableMaterial
        rw [ite_eq_left rfl,bit]
        rfl
      rw [row]
      dsimp only
      rw [echo,echo]
      simp only [Motion.delta,Int.add_zero,advance]
  have last : R n=⟨1,c.tapeA,c.tapeB,c.headA,c.headB+Int.ofNat n⟩ := by
    let i:=n-1
    have h : i+1=n := by dsimp [i]; omega
    have bit:=chart i (by omega)
    rw [decide_eq_true h] at bit
    have atI:=go i (by omega)
    rw [←h]
    change step T (R i)=_
    rw [atI]
    unfold step
    dsimp only
    have row : T 0 (c.tapeA c.headA) (c.tapeB (c.headB+Int.ofNat i))=
        ⟨1,c.tapeA c.headA,c.tapeB (c.headB+Int.ofNat i),.stay,.right⟩ := by
      unfold T texActualFirstMovingStationaryHighToWTableMaterial
      rw [ite_eq_left rfl,bit]
      rfl
    rw [row]
    dsimp only
    rw [echo,echo]
    simp only [Motion.delta,Int.add_zero,advance]
  refine ⟨⟨?_,congrArg Configuration.state last,?_⟩,last⟩
  · intro i hi
    change (R i).state≠1
    rw [go i hi]
    exact (by decide : (0:Fin 2)≠1)
  · intro i hi
    change ownsA (R i).headA ∧ ownsB (R i).headB
    by_cases early : i<n
    · rw [go i early]
      exact ⟨park,lease i hi⟩
    · have eq : i=n := by omega
      rw [eq,last]
      exact ⟨park,lease n le_rfl⟩

end TwoTapes.Physical.Preparation

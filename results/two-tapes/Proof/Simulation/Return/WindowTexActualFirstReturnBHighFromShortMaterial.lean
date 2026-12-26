module
public import WindowTexCyclicMeasuredParkedBSeek
public import WindowPhysicalReadOnlyBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A fixed read-only rightward B seek; the unique high guide is the
actual protected short ruler high, not a synthetic navigation mark. -/
def texActualFirstReturnBHighTableMaterial {a b : Nat} (high : Fin b→Bool) : Table 2 a b :=
  fun q x y=>if q=0 then
    ⟨if high y then 1 else 0,x,y,.stay,if high y then .stay else .right⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texActualFirstReturnBHighFromShortMaterial {a b : Nat}
    (high : Fin b→Bool) (c : Configuration 2 a b) (entry : c.state=0)
    (B0 : Int) (m offset : Nat) (inside : offset<m)
    (atB : c.headB=B0+Int.ofNat offset)
    (chart : ∀ i<m,high (c.tapeB (B0+Int.ofNat i))=decide (i+1=m))
    (ownsA ownsB : Int→Prop) (parked : ownsA c.headA)
    (lease : ∀ i<m,ownsB (B0+Int.ofNat i)) :
    ReadOnlyBankRun (texActualFirstReturnBHighTableMaterial high) c (m-offset) 1
      c.headA (B0+Int.ofNat (m-1)) ownsA ownsB := by
  let T:=texActualFirstReturnBHighTableMaterial (a:=a) high
  have row (x : Fin a) (y : Fin b) : T 0 x y=
      ⟨if high y then 1 else 0,x,y,.stay,if high y then .stay else .right⟩ := by
    rfl
  have addr (i : Nat) : signedRulerAddress c.headB .right i=B0+Int.ofNat (offset+i) := by
    rw [atB]
    change B0+Int.ofNat offset+1*Int.ofNat i=B0+Int.ofNat (offset+i)
    simp only [Int.one_mul,Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
  have mark (i : Nat) (hi : i<m-offset) :
      high (c.tapeB (signedRulerAddress c.headB .right i))=decide (i+1=m-offset) := by
    rw [addr,chart (offset+i) (by omega)]
    apply decide_eq_decide.mpr
    omega
  have own (i : Nat) (hi : i<m-offset) : ownsB (signedRulerAddress c.headB .right i) := by
    rw [addr]
    exact lease (offset+i) (by omega)
  obtain ⟨before,done,head,all⟩:=texMeasuredParkedBSeek T 0 1 high .right row c (m-offset)
    (by omega) entry mark ownsA ownsB parked own
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [before t ht]
    decide
  · have facts:=all (m-offset) (Nat.le_refl _)
    rw [addr,show offset+(m-offset-1)=m-1 by omega] at head
    change run T c (m-offset)=⟨1,c.tapeA,c.tapeB,c.headA,B0+Int.ofNat (m-1)⟩
    cases h : run T c (m-offset) with
    | mk state tapeA tapeB headA headB =>
      rw [h] at done head facts
      dsimp only at done head facts
      rcases facts with ⟨a,b,d,_,_⟩
      rw [done,b,d,a,head]
  · intro t ht
    exact ⟨(all t ht).2.2.2.1,(all t ht).2.2.2.2⟩

end TwoTapes.Physical.Preparation

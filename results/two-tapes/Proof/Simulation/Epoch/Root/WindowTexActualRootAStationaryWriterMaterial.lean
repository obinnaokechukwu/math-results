module
public import WindowTexActualEpochMeasuredBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The rightmost cell is an actual additional paid stationary
write, not an extrapolation from the half-open 6N-cell sweep. -/
def texActualRootAStationaryWriterTableMaterial {a b : Nat} (put : Fin a→Fin a) : Table 2 a b :=
  fun q x y=>if q=0 then ⟨1,put x,y,.stay,.stay⟩ else ⟨q,x,y,.stay,.stay⟩

theorem texActualRootAStationaryWriterMaterial {a b : Nat} (put : Fin a→Fin a) (c : Configuration 2 a b)
    (entry : c.state=0) (ownsA ownsB writesA : Int→Prop)
    (atA : ownsA c.headA) (atB : ownsB c.headB) (write : writesA c.headA) :
    let T:=texActualRootAStationaryWriterTableMaterial (b:=b) put
    let out:=run T c 1
    TexEpochMeasuredBankCut T c 1 1 ownsA ownsB ∧
    out.headA=c.headA ∧ out.headB=c.headB ∧ out.tapeB=c.tapeB ∧
    out.tapeA=overwrite c.tapeA c.headA (put (c.tapeA c.headA)) ∧ writesA c.headA :=by
  intro T out
  have realRow : T c.state (c.tapeA c.headA) (c.tapeB c.headB)=⟨1,put (c.tapeA c.headA),c.tapeB c.headB,.stay,.stay⟩:=by
    rw [entry]
    rfl
  have echo : overwrite c.tapeB c.headB (c.tapeB c.headB)=c.tapeB:=by
    funext z
    by_cases eq : z=c.headB <;> simp [overwrite,eq]
  have row : out=⟨1,overwrite c.tapeA c.headA (put (c.tapeA c.headA)),c.tapeB,c.headA,c.headB⟩:=by
    change step T c=_
    unfold step
    rw [realRow]
    dsimp only
    rw [echo]
    simp only [Motion.delta,Int.add_zero]
  refine ⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,write⟩
  · intro t ht
    have eq : t=0:=by omega
    subst t
    change c.state≠1
    rw [entry]
    decide
  · change out.state=1
    rw [row]
  · intro t ht
    have eq : t=0 ∨ t=1:=by omega
    rcases eq with rfl | rfl
    · exact ⟨atA,atB⟩
    · change ownsA out.headA ∧ ownsB out.headB
      rw [row]
      exact ⟨atA,atB⟩
  · rw [row]
  · rw [row]
  · rw [row]
  · rw [row]

end TwoTapes.Physical.Preparation

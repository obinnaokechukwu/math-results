module

public import WindowTexParentReturnSingletonCodecLease

@[expose] public section

namespace TwoTapes.Physical.Preparation

open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One code is reserved for the concrete first direct-child route.
This does not assign or prove coverage of finish/window/other modes. -/
def texFirstDirectReturnCode : Fin 4 := 1

def texParentFirstDirectAuthor {a b : Nat} (hb : 0<b) :
    Table 3 a (UnitRulerB b) :=
  fun q x y =>
    if q=0 then ⟨1,x,y,.stay,.left⟩ else
    if q=1 then ⟨2,x,texPutParentReturnCode hb y texFirstDirectReturnCode,.stay,.right⟩
    else ⟨q,x,y,.stay,.stay⟩

/-- Exactly two paid physical rows. B first moves left from Bc, writes
only the return field at Bc−1, then moves right to Bc. The finite
parent route fixes the label; nothing is decoded from stale data. -/
theorem texParentFirstDirectAuthorMeasured {a b : Nat} (hb : 0<b)
    (c : Configuration 3 a (UnitRulerB b)) (Bc : Int) (entry : c.state=0)
    (atChild : c.headB=Bc) (ownsA ownsB writeReturn : Int → Prop)
    (ownA : ownsA c.headA) (ownChild : ownsB Bc) (ownRet : ownsB (Bc-1))
    (writeRet : writeReturn (Bc-1)) :
    let R := run (texParentFirstDirectAuthor hb) c
    (R 1).state=1 ∧ (R 1).headA=c.headA ∧ (R 1).headB=Bc-1 ∧
    (R 1).tapeA=c.tapeA ∧ (R 1).tapeB=c.tapeB ∧
    writeReturn (R 1).headB ∧
    (R 2).state=2 ∧ (R 2).headA=c.headA ∧ (R 2).headB=Bc ∧ (R 2).tapeA=c.tapeA ∧
    (∀ t≤2, ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ z, unitRulerOld hb ((R 2).tapeB z)=unitRulerOld hb (c.tapeB z)) ∧
    (∀ z, z≠Bc-1 → (R 2).tapeB z=c.tapeB z) ∧
    unitRulerBits ((R 2).tapeB (Bc-1))=texFirstDirectReturnCode := by
  intro R
  let T : Table 3 a (UnitRulerB b) := texParentFirstDirectAuthor hb
  have hold {n : Nat} (f : Int → Fin n) (z : Int) : overwrite f z (f z)=f := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have first : R 1=⟨1,c.tapeA,c.tapeB,c.headA,Bc-1⟩ := by
    change step T c=_
    unfold step
    dsimp only
    have row : T c.state (c.tapeA c.headA) (c.tapeB c.headB)=
        ⟨1,c.tapeA c.headA,c.tapeB c.headB,.stay,.left⟩ := by
      rw [entry]
      rfl
    rw [row]
    change (⟨1,overwrite c.tapeA c.headA (c.tapeA c.headA),
      overwrite c.tapeB c.headB (c.tapeB c.headB),c.headA+0,c.headB+(-1)⟩ :
        Configuration 3 a (UnitRulerB b))=_
    rw [hold,hold,Int.add_zero,atChild]
    have move : Bc+(-1)=Bc-1 := by omega
    rw [move]
  let old := c.tapeB (Bc-1)
  let put := texPutParentReturnCode hb old texFirstDirectReturnCode
  have second : R 2=⟨2,c.tapeA,overwrite c.tapeB (Bc-1) put,c.headA,Bc⟩ := by
    change step T (R 1)=_
    rw [first]
    change (⟨2,overwrite c.tapeA c.headA (c.tapeA c.headA),
      overwrite c.tapeB (Bc-1) put,c.headA+0,(Bc-1)+1⟩ : Configuration 3 a (UnitRulerB b))=_
    rw [hold,Int.add_zero]
    have move : Bc-1+1=Bc := by omega
    rw [move]
  rw [first,second]
  refine ⟨rfl,rfl,rfl,rfl,rfl,writeRet,rfl,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · intro t fit
    have choices : t=0 ∨ t=1 ∨ t=2 := by omega
    rcases choices with zero|one|two
    · subst t
      change ownsA c.headA ∧ ownsB c.headB
      rw [atChild]
      exact ⟨ownA,ownChild⟩
    · subst t
      rw [first]
      exact ⟨ownA,ownRet⟩
    · subst t
      rw [second]
      exact ⟨ownA,ownChild⟩
  · intro z
    by_cases here : z=Bc-1
    · subst z
      change unitRulerOld hb (overwrite c.tapeB (Bc-1) put (Bc-1))=unitRulerOld hb old
      rw [show overwrite c.tapeB (Bc-1) put (Bc-1)=put by simp [overwrite]]
      exact (texParentReturnCodeCodec hb old _).1
    · simp [overwrite,here]
  · intro z here
    simp [overwrite,here]
  · change unitRulerBits (overwrite c.tapeB (Bc-1) put (Bc-1))=texFirstDirectReturnCode
    rw [show overwrite c.tapeB (Bc-1) put (Bc-1)=put by simp [overwrite]]
    exact (texParentReturnCodeCodec hb old _).2

end TwoTapes.Physical.Preparation

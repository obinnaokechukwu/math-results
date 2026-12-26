module
public import WindowTexFixedBFrameSlotsCyclicTable

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- A measured B-only subrange of the fixed cyclic table, treating the
current physical live mode and unique next compiled mode literally.
The row equality premises are pointwise definitional table facts,
not promises about a completed or hypothetical segment. -/
theorem texMeasuredParkedBSeek {n a b : Nat}
    (T : Table n a b) (live next : Fin n)
    (stopB : Fin b → Bool) (direction : Motion)
    (row : ∀ x y, T live x y=
      ⟨if stopB y then next else live,x,y,.stay,if stopB y then .stay else direction⟩)
    (c : Configuration n a b) (width : Nat) (positive : 0<width) (start : c.state=live)
    (mark : ∀ i<width,
      stopB (c.tapeB (signedRulerAddress c.headB direction i))=decide (i+1=width))
    (ownsA ownsB : Int → Prop) (parked : ownsA c.headA)
    (lease : ∀ i<width, ownsB (signedRulerAddress c.headB direction i)) :
    let R := run T c
    (∀ t<width, (R t).state=live) ∧ (R width).state=next ∧
    (R width).headB=signedRulerAddress c.headB direction (width-1) ∧
    ∀ t≤width, (R t).headA=c.headA ∧ (R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB ∧
      ownsA (R t).headA ∧ ownsB (R t).headB := by
  intro R
  let addr := signedRulerAddress c.headB direction
  have base : addr 0=c.headB := by
    change c.headB+direction.delta*Int.ofNat 0=c.headB
    simp
  have successor (i : Nat) : addr i+direction.delta=addr (i+1) := by
    have plus : Int.ofNat (i+1)=Int.ofNat i+(1 : Int) := Int.natCast_add i 1
    change (c.headB+direction.delta*Int.ofNat i)+direction.delta=
      c.headB+direction.delta*Int.ofNat (i+1)
    rw [plus,Int.mul_add,Int.mul_one,Int.add_assoc]
  have hold {k : Nat} (tape : Int → Fin k) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases same : i=z
    · subst i
      simp [overwrite]
    · simp [overwrite,same]
  have frames (t : Nat) (ht : t≤width) :
      R t=⟨if t=width then next else live,c.tapeA,c.tapeB,c.headA,addr (min t (width-1))⟩ := by
    induction t with
    | zero =>
      rw [ite_eq_right (Nat.ne_of_lt positive),Nat.zero_min,base]
      change c=⟨live,c.tapeA,c.tapeB,c.headA,c.headB⟩
      rw [← start]
    | succ t ih =>
      have inside : t<width := Nat.lt_of_succ_le ht
      have here : R t=⟨live,c.tapeA,c.tapeB,c.headA,addr t⟩ := by
        rw [ih (Nat.le_of_lt inside),ite_eq_right (Nat.ne_of_lt inside),Nat.min_eq_left (by omega)]
      change step T (R t)=_
      rw [here]
      unfold step
      dsimp only
      rw [row,mark t inside]
      by_cases after : t+1=width
      · simp [after,hold,Motion.delta]
        exact congrArg addr (show t=width-1 by omega)
      · have nextAt : min (t+1) (width-1)=t+1 := Nat.min_eq_left (by omega)
        simp [after,hold,Motion.delta,nextAt]
        exact successor t
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    exact (congrArg (fun z : Configuration n a b => z.state) (frames t (Nat.le_of_lt ht))).trans
      (ite_eq_right (Nat.ne_of_lt ht))
  · exact (congrArg (fun z : Configuration n a b => z.state) (frames width (Nat.le_refl _))).trans (ite_eq_left rfl)
  · have tip := congrArg (fun z : Configuration n a b => z.headB) (frames width (Nat.le_refl _))
    change (R width).headB=addr (min width (width-1)) at tip
    simpa only [Nat.min_eq_right (Nat.sub_le _ _)] using tip
  · intro t ht
    rw [frames t ht]
    have within : min t (width-1)<width :=
      lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt positive (by decide : 0<(1 : Nat)))
    exact ⟨rfl,rfl,rfl,parked,lease _ within⟩

end TwoTapes.Physical.Preparation

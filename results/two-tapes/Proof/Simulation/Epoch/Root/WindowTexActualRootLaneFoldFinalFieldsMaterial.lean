module
public import WindowTexActualRootLaneFoldFieldsMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual final-track field aggregation. The original A chart
was physically fresh-cleared over the bounded corridor; every
other track has been actually processed, and the last measured
lane consumes its temporary high. No run premise is introduced
by this pure finite field calculation. -/
theorem texActualRootLaneFoldFinalFieldsMaterial {k a b g : Nat} {α β : Type}
    (N : Nat) (center : Fin k→Int) (symbol : Fin k→Int→Fin g)
    (perm : Fin a→Fin k→Fin g×Bool) (guide : Fin a→Fin k→Bool) (otherA : Fin a→α)
    (rawB : Fin b→β) (left high : Fin b→Bool) (otherGuide : Fin b→Fin (k+1)→Bool)
    (column : Fin b→Fin k→Fin g×Bool) (seed c out : Configuration 2 a b)
    (done : List (Fin k)) (lane : Fin k) (allOther : ∀ j,j≠lane → j∈done)
    (I : TexActualRootLaneFoldFieldsMaterial N center symbol perm guide otherA rawB left high otherGuide column seed done c)
    (guideFresh : ∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,guide (seed.tapeA z) j=false)
    (aFields : ∀ z,perm (out.tapeA z)=perm (c.tapeA z) ∧ otherA (out.tapeA z)=otherA (c.tapeA z) ∧
      ∀ j : Fin k,guide (out.tapeA z) j=if z=center lane-2*Int.ofNat N ∧ j=lane then true else guide (c.tapeA z) j)
    (bFields : ∀ z,left (out.tapeB z)=left (c.tapeB z) ∧ rawB (out.tapeB z)=rawB (c.tapeB z) ∧
      ∀ j : Fin (k+1),j≠Fin.last k → otherGuide (out.tapeB z) j=otherGuide (c.tapeB z) j)
    (bColumns : ∀ i≤4*N,let z:=c.headB+Int.ofNat i;
      column (out.tapeB z) lane=(symbol lane (center lane-2*Int.ofNat N+Int.ofNat i),decide (i=2*N)) ∧
      (∀ j,j≠lane → column (out.tapeB z) j=column (c.tapeB z) j) ∧
      left (out.tapeB z)=decide (i=0) ∧ high (out.tapeB z)=false)
    (outside : ∀ z,z<c.headB ∨ c.headB+Int.ofNat (4*N)<z → out.tapeB z=c.tapeB z) :
    (∀ z,perm (out.tapeA z)=perm (seed.tapeA z) ∧ otherA (out.tapeA z)=otherA (seed.tapeA z)) ∧
    (∀ z,(-3:Int)*Int.ofNat N≤z → z≤3*Int.ofNat N → ∀ j,
      guide (out.tapeA z) j=decide (z=center j-2*Int.ofNat N)) ∧
    (∀ z,rawB (out.tapeB z)=rawB (seed.tapeB z) ∧ left (out.tapeB z)=left (seed.tapeB z) ∧
      (∀ j,j≠Fin.last k → otherGuide (out.tapeB z) j=otherGuide (seed.tapeB z) j)) ∧
    (∀ i≤4*N,let z:=seed.headB+Int.ofNat i;
      (∀ j,column (out.tapeB z) j=(symbol j (center j-2*Int.ofNat N+Int.ofNat i),decide (i=2*N))) ∧
      left (out.tapeB z)=decide (i=0) ∧ high (out.tapeB z)=false) ∧
    (∀ z,z<seed.headB ∨ seed.headB+Int.ofNat (4*N)<z → out.tapeB z=seed.tapeB z) :=by
  refine ⟨fun z=>⟨(aFields z).1.trans (I.permHeld z),(aFields z).2.1.trans (I.otherAHeld z)⟩,
    ?_,fun z=>⟨(bFields z).2.1.trans (I.rawBHeld z),(bFields z).1.trans (I.leftHeld z),
      fun j h=>((bFields z).2.2 j h).trans (I.otherGuideHeld z j h)⟩,?_,?_⟩
  · intro z lo hi j
    rw [(aFields z).2.2 j]
    by_cases same : j=lane
    · subst j
      by_cases atSource : z=center lane-2*Int.ofNat N
      · rw [ite_eq_left (show z=center lane-2*Int.ofNat N ∧ lane=lane from ⟨atSource,rfl⟩)]
        exact (decide_eq_true_eq.mpr atSource).symm
      · rw [ite_eq_right (fun h=>atSource h.1),I.guideChart]
        have no : ¬(z=center lane-2*Int.ofNat N ∧ lane∈done):=fun h=>atSource h.1
        rw [ite_eq_right no,guideFresh z lo hi lane]
        exact (decide_eq_false_iff_not.mpr atSource).symm
    · rw [ite_eq_right (fun h=>same h.2),I.guideChart]
      have inDone:=allOther j same
      by_cases atSource : z=center j-2*Int.ofNat N
      · rw [ite_eq_left (show z=center j-2*Int.ofNat N ∧ j∈done from ⟨atSource,inDone⟩)]
        exact (decide_eq_true_eq.mpr atSource).symm
      · have no : ¬(z=center j-2*Int.ofNat N ∧ j∈done):=fun h=>atSource h.1
        rw [ite_eq_right no,guideFresh z lo hi j]
        exact (decide_eq_false_iff_not.mpr atSource).symm
  · intro i bound
    have f:=bColumns i bound
    rw [I.bHome] at f
    refine ⟨?_,f.2.2.1,f.2.2.2⟩
    intro j
    by_cases same : j=lane
    · subst j
      exact f.1
    · rw [f.2.1 j same,I.columns i bound j,ite_eq_left (allOther j same)]
  · intro z hz
    have eq:=outside z (by rw [I.bHome]; exact hz)
    exact eq.trans (I.exterior z hz)

end TwoTapes.Physical.Preparation

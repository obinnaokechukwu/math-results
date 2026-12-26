module
public import WindowTexActualEpochMeasuredBankAppend
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The physical data invariant for a reached root lane prefix.
The original input is the actual fresh-guide-cleared seed.
The logical chart and protected physical fields are separate. -/
structure TexActualRootLaneFoldFieldsMaterial {k a b g : Nat} {α β : Type}
    (N : Nat) (center : Fin k→Int) (symbol : Fin k→Int→Fin g)
    (perm : Fin a→Fin k→Fin g×Bool) (guide : Fin a→Fin k→Bool) (otherA : Fin a→α)
    (rawB : Fin b→β) (left high : Fin b→Bool) (otherGuide : Fin b→Fin (k+1)→Bool)
    (column : Fin b→Fin k→Fin g×Bool)
    (seed : Configuration 2 a b) (done : List (Fin k)) (c : Configuration 2 a b) : Prop where
  aLo : (-3:Int)*Int.ofNat N≤c.headA
  aHi : c.headA≤-Int.ofNat N
  bHome : c.headB=seed.headB
  permHeld : ∀ z,perm (c.tapeA z)=perm (seed.tapeA z)
  otherAHeld : ∀ z,otherA (c.tapeA z)=otherA (seed.tapeA z)
  guideChart : ∀ z j,guide (c.tapeA z) j=
      if z=center j-2*Int.ofNat N ∧ j∈done then true else guide (seed.tapeA z) j
  rawBHeld : ∀ z,rawB (c.tapeB z)=rawB (seed.tapeB z)
  leftHeld : ∀ z,left (c.tapeB z)=left (seed.tapeB z)
  otherGuideHeld : ∀ z j,j≠Fin.last k → otherGuide (c.tapeB z) j=otherGuide (seed.tapeB z) j
  highChart : ∀ i≤4*N,high (c.tapeB (seed.headB+Int.ofNat i))=decide (i=4*N)
  leftChart : ∀ i≤4*N,left (c.tapeB (seed.headB+Int.ofNat i))=decide (i=0)
  columns : ∀ i≤4*N,∀ j, column (c.tapeB (seed.headB+Int.ofNat i)) j=
      if j∈done then (symbol j (center j-2*Int.ofNat N+Int.ofNat i),decide (i=2*N))
      else column (seed.tapeB (seed.headB+Int.ofNat i)) j
  exterior : ∀ z,z<seed.headB ∨ seed.headB+Int.ofNat (4*N)<z → c.tapeB z=seed.tapeB z

theorem texActualRootLaneFoldFieldsEmptyMaterial {k a b g : Nat} {α β : Type}
    (N : Nat) (center : Fin k→Int) (symbol : Fin k→Int→Fin g)
    (perm : Fin a→Fin k→Fin g×Bool) (guide : Fin a→Fin k→Bool) (otherA : Fin a→α)
    (rawB : Fin b→β) (left high : Fin b→Bool) (otherGuide : Fin b→Fin (k+1)→Bool)
    (column : Fin b→Fin k→Fin g×Bool) (seed : Configuration 2 a b)
    (aLo : (-3:Int)*Int.ofNat N≤seed.headA) (aHi : seed.headA≤-Int.ofNat N)
    (highChart : ∀ i≤4*N,high (seed.tapeB (seed.headB+Int.ofNat i))=decide (i=4*N))
    (leftChart : ∀ i≤4*N,left (seed.tapeB (seed.headB+Int.ofNat i))=decide (i=0)) :
    TexActualRootLaneFoldFieldsMaterial N center symbol perm guide otherA rawB left high otherGuide column seed [] seed :=by
  refine ⟨aLo,aHi,rfl,fun _=>rfl,fun _=>rfl,?_,fun _=>rfl,fun _=>rfl,fun _ _ _=>rfl,
    highChart,leftChart,?_,fun _ _=>rfl⟩
  · intro z j
    simp
  · intro i hi j
    simp

/-- Exact field update from one *measured* nonfinal lane.
This arithmetic/data lemma makes no execution assertion; the
actual local lane theorem supplies its local output equations.
The fold's final concrete theorem must use that actual theorem. -/
theorem texActualRootLaneFoldFieldsStepMaterial {k a b g : Nat} {α β : Type}
    (N : Nat) (center : Fin k→Int) (symbol : Fin k→Int→Fin g)
    (perm : Fin a→Fin k→Fin g×Bool) (guide : Fin a→Fin k→Bool) (otherA : Fin a→α)
    (rawB : Fin b→β) (left high : Fin b→Bool) (otherGuide : Fin b→Fin (k+1)→Bool)
    (column : Fin b→Fin k→Fin g×Bool) (seed c out : Configuration 2 a b)
    (done : List (Fin k)) (lane : Fin k) (_fresh : lane∉done)
    (I : TexActualRootLaneFoldFieldsMaterial N center symbol perm guide otherA rawB left high otherGuide column seed done c)
    (minCenter : -Int.ofNat (N-1)≤center lane) (maxCenter : center lane≤Int.ofNat (N-1))
    (outA : out.headA=center lane-2*Int.ofNat N) (outB : out.headB=c.headB)
    (aFields : ∀ z,perm (out.tapeA z)=perm (c.tapeA z) ∧ otherA (out.tapeA z)=otherA (c.tapeA z) ∧
      ∀ j : Fin k,guide (out.tapeA z) j=if z=center lane-2*Int.ofNat N ∧ j=lane then true else guide (c.tapeA z) j)
    (bFields : ∀ z,left (out.tapeB z)=left (c.tapeB z) ∧ rawB (out.tapeB z)=rawB (c.tapeB z) ∧
      ∀ j : Fin (k+1),j≠Fin.last k → otherGuide (out.tapeB z) j=otherGuide (c.tapeB z) j)
    (bColumns : ∀ i≤4*N,let z:=c.headB+Int.ofNat i;
      column (out.tapeB z) lane=(symbol lane (center lane-2*Int.ofNat N+Int.ofNat i),decide (i=2*N)) ∧
      (∀ j,j≠lane → column (out.tapeB z) j=column (c.tapeB z) j) ∧
      left (out.tapeB z)=decide (i=0) ∧ high (out.tapeB z)=decide (i=4*N))
    (outside : ∀ z,z<c.headB ∨ c.headB+Int.ofNat (4*N)<z → out.tapeB z=c.tapeB z) :
    TexActualRootLaneFoldFieldsMaterial N center symbol perm guide otherA rawB left high otherGuide column seed (lane::done) out :=by
  have leN : Int.ofNat (N-1)≤Int.ofNat N:=Int.ofNat_le.mpr (Nat.sub_le N 1)
  have lo : (-3:Int)*Int.ofNat N≤out.headA:=by rw [outA]; omega
  have hi : out.headA≤-Int.ofNat N:=by rw [outA]; omega
  refine ⟨lo,hi,outB.trans I.bHome,fun z=>(aFields z).1.trans (I.permHeld z),
    fun z=>(aFields z).2.1.trans (I.otherAHeld z),?_,
    fun z=>(bFields z).2.1.trans (I.rawBHeld z),fun z=>(bFields z).1.trans (I.leftHeld z),
    fun z j h=>((bFields z).2.2 j h).trans (I.otherGuideHeld z j h),?_,?_,?_,?_⟩
  · intro z j
    rw [(aFields z).2.2 j]
    by_cases same : j=lane
    · subst j
      by_cases atSource : z=center lane-2*Int.ofNat N
      · simp [atSource]
      · rw [ite_eq_right (fun h=>atSource h.1),I.guideChart]
        have oldFalse : ¬(z=center lane-2*Int.ofNat N ∧ lane∈done):=fun h=>atSource h.1
        have newFalse : ¬(z=center lane-2*Int.ofNat N ∧ lane∈lane::done):=fun h=>atSource h.1
        rw [ite_eq_right oldFalse,ite_eq_right newFalse]
    · have no : ¬(z=center lane-2*Int.ofNat N ∧ j=lane):=fun h=>same h.2
      rw [ite_eq_right no,I.guideChart]
      simp [List.mem_cons,same]
  · intro i bound
    have f:=(bColumns i bound).2.2.2
    rw [I.bHome] at f
    exact f
  · intro i bound
    have f:=(bColumns i bound).2.2.1
    rw [I.bHome] at f
    exact f
  · intro i bound j
    have f:=bColumns i bound
    rw [I.bHome] at f
    by_cases same : j=lane
    · subst j
      rw [ite_eq_left (List.mem_cons_self)]
      exact f.1
    · rw [f.2.1 j same,I.columns i bound j]
      simp [List.mem_cons,same]
  · intro z hz
    have f:=outside z (by rw [I.bHome]; exact hz)
    exact f.trans (I.exterior z hz)

end TwoTapes.Physical.Preparation

module
public import WindowTexOriginalOwnedSlotCounterAdvanceRows
public import WindowTexCyclicMeasuredParkedBSeek
public import WindowPhysicalConservativePhaseSplice
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One actual counter-clear stroke on the original F digit plane.
It cannot touch the original word, its ruler or any other cell.
This is used once after writeback, so the suffix does not assume
the countdown left an old index value. -/
def texOriginalFailedSuffixCounterClearOutTable {a b raw : Nat} (F : TexSlotCounterLens b raw) :
    Table 2 a b :=
  fun q x y=>if q=0 then ⟨if F.hi y then 1 else 0,x,F.put y false,.stay,if F.hi y then .stay else .right⟩
    else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalFailedSuffixCounterClearOutMeasured {a b raw : Nat}
    (F : TexSlotCounterLens b raw) (c : Configuration 2 a b)
    (entry : c.state=0) (u : Nat) (up : 0<u)
    (chart : ∀ i<u,let w:=c.tapeB (c.headB+Int.ofNat i)
      F.lo w=decide (i=0) ∧ F.hi w=decide (i+1=u))
    (ownsA ownsB writeB : Int→Prop) (park : ownsA c.headA)
    (lease : ∀ i<u,ownsB (c.headB+Int.ofNat i) ∧ writeB (c.headB+Int.ofNat i)) :
    let T := texOriginalFailedSuffixCounterClearOutTable (a:=a) F
    let R := run T c
    ∀ t≤u,
      (R t).state=(if t=u then 1 else 0) ∧
      (R t).headA=c.headA ∧ (R t).headB=c.headB+Int.ofNat (min t (u-1)) ∧
      (R t).tapeA=c.tapeA ∧
      (∀ z,(R t).tapeB z=if ∃ i<t,z=c.headB+Int.ofNat i then F.put (c.tapeB z) false else c.tapeB z) ∧
      ownsA (R t).headA ∧ ownsB (R t).headB ∧
      (∀ z,F.oldWord ((R t).tapeB z)=F.oldWord (c.tapeB z) ∧
        F.lo ((R t).tapeB z)=F.lo (c.tapeB z) ∧ F.hi ((R t).tapeB z)=F.hi (c.tapeB z)) := by
  intro T R
  have echo {d : Nat} (tape : Int→Fin d) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have physical (t : Nat) (ht : t≤u) :
      (R t).state=(if t=u then 1 else 0) ∧
      (R t).headA=c.headA ∧ (R t).headB=c.headB+Int.ofNat (min t (u-1)) ∧
      (R t).tapeA=c.tapeA ∧
      (∀ z,(R t).tapeB z=if ∃ i<t,z=c.headB+Int.ofNat i then F.put (c.tapeB z) false else c.tapeB z) := by
    induction t with
    | zero =>
      have ne : 0≠u := by omega
      refine ⟨?_,rfl,?_,rfl,?_⟩
      · change c.state=(if 0=u then 1 else 0)
        rw [entry,ite_eq_right ne]
      · change c.headB=c.headB+Int.ofNat (min 0 (u-1))
        rw [Nat.min_eq_left (Nat.zero_le _)]
        exact (Int.add_zero _).symm
      · intro z
        simp [R,run]
    | succ t ih =>
      have before : t<u := by omega
      obtain ⟨mode,a,b,hold,words⟩ := ih (by omega)
      have tmin : min t (u-1)=t := Nat.min_eq_left (by omega)
      rw [tmin] at b
      have early : (R t).state=0 := by rw [mode,ite_eq_right (Nat.ne_of_lt before)]
      let z := c.headB+Int.ofNat t
      have fresh : (R t).tapeB z=c.tapeB z := by
        rw [words,ite_eq_right]
        rintro ⟨i,lt,eq⟩
        dsimp [z] at eq
        have same : i=t := by omega
        omega
      have bit : F.hi ((R t).tapeB ((R t).headB))=decide (t+1=u) := by
        rw [b]
        exact congrArg F.hi fresh |>.trans (chart t before).2
      have next : R (t+1)=⟨if t+1=u then 1 else 0,(R t).tapeA,
          overwrite (R t).tapeB z (F.put (c.tapeB z) false),c.headA,
          c.headB+Int.ofNat (min (t+1) (u-1))⟩ := by
        change step T (R t)=_
        unfold step
        dsimp only [T,texOriginalFailedSuffixCounterClearOutTable]
        rw [early,ite_eq_left rfl,bit]
        by_cases last : t+1=u
        · rw [echo,a,b,fresh]
          simp [last,Motion.delta,z]
          omega
        · have minMore : min (t+1) (u-1)=t+1 := Nat.min_eq_left (by omega)
          rw [echo,a,b,fresh]
          simp [last,minMore,Motion.delta,z,Int.add_assoc]
      refine ⟨?_,?_,?_,?_,?_⟩
      · rw [next]
      · rw [next]
      · rw [next]
      · rw [next]
        exact hold
      · intro w
        rw [next]
        change overwrite (R t).tapeB z (F.put (c.tapeB z) false) w=_
        by_cases same : w=z
        · subst w
          rw [overwrite,ite_eq_left rfl,ite_eq_left]
          exact ⟨t,by omega,rfl⟩
        · rw [overwrite,ite_eq_right same,words]
          have eq : (∃ i<t+1,w=c.headB+Int.ofNat i)=(∃ i<t,w=c.headB+Int.ofNat i) := by
            apply propext
            constructor
            · rintro ⟨i,hi,place⟩
              by_cases sameI : i=t
              · apply False.elim
                apply same
                simpa only [sameI,z] using place
              · exact ⟨i,by omega,place⟩
            · rintro ⟨i,hi,place⟩
              exact ⟨i,by omega,place⟩
          by_cases prior : ∃ i<t,w=c.headB+Int.ofNat i
          · have now : ∃ i<t+1,w=c.headB+Int.ofNat i := eq.symm ▸ prior
            rw [ite_eq_left prior,ite_eq_left now]
          · have noNow : ¬∃ i<t+1,w=c.headB+Int.ofNat i := fun h=>prior (eq ▸ h)
            rw [ite_eq_right prior,ite_eq_right noNow]
  intro t ht
  obtain ⟨mode,a,b,hold,words⟩ := physical t ht
  have index : min t (u-1)<u := by omega
  refine ⟨mode,a,b,hold,words,a.symm ▸ park,?_,?_⟩
  · rw [b]
    exact (lease _ index).1
  · intro z
    rw [words]
    split
    · exact ⟨F.oldPut _ _,F.loPut _ _,F.hiPut _ _⟩
    · exact ⟨rfl,rfl,rfl⟩

end TwoTapes.Physical.Preparation

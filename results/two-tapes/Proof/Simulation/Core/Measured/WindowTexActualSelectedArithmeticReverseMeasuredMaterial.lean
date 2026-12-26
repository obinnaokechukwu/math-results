module
public import WindowTexActualSelectedArithmeticClassMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texSelectedArithReverseEcho {a : Nat} (t : Int→Fin a) (z : Int) :
    overwrite t z (t z)=t := by
  funext i
  by_cases h : i=z
  · subst i
    simp [overwrite]
  · simp [overwrite,h]

def texSelectedArithReverseAddress (z : Int) (i : Nat) : Int :=
  z-Int.ofNat i

private theorem texSelectedArithReverseAddressInject {z : Int} {i j : Nat}
    (h : texSelectedArithReverseAddress z i=texSelectedArithReverseAddress z j) : i=j := by
  unfold texSelectedArithReverseAddress at h
  simp only [Int.ofNat_eq_natCast] at h
  omega

/-- Real measured reverse arithmetic writer on the selected 8-state
bank, beginning at mode 3 after the genuine read-only width seek.
At every paid prefix the source A tape is intact, the visited B
columns contain their literal selected writes, and every other raw
B word is unchanged. No numeric width is in the table. -/
theorem texActualSelectedArithmeticReverseMeasured {a b : Nat}
    (shortHi longHi widthLo widthHi : Fin a→Bool)
    (putWord : Fin b→Bool→Bool→Fin b)
    (c : Configuration 8 a b) (start : c.state=3)
    (u : Nat) (positive : 0<u)
    (source : ∀ i<u,
      widthLo (c.tapeA (texSelectedArithReverseAddress c.headA i))=decide (i+1=u) ∧
      widthHi (c.tapeA (texSelectedArithReverseAddress c.headA i))=decide (i=0))
    (ownsA ownsB arithB : Int→Prop)
    (aGrant : ∀ i<u,ownsA (texSelectedArithReverseAddress c.headA i))
    (bGrant : ∀ i<u,ownsB (texSelectedArithReverseAddress c.headB i) ∧
      arithB (texSelectedArithReverseAddress c.headB i)) :
    let T:=texActualSelectedPhysicalArithmeticTable shortHi longHi widthLo widthHi putWord
    let R:=run T c
    (∀ t≤u,
      let x:=R t
      x.state=(if t=u then 7 else 3) ∧
      x.headA=texSelectedArithReverseAddress c.headA (min t (u-1)) ∧
      x.headB=texSelectedArithReverseAddress c.headB (min t (u-1)) ∧
      x.tapeA=c.tapeA ∧
      (∀ i<t,let z:=texSelectedArithReverseAddress c.headB i
        x.tapeB z=putWord (c.tapeB z) (decide (i+1=u)) (decide (i=0))) ∧
      (∀ z,(∀ i<t,z≠texSelectedArithReverseAddress c.headB i)→x.tapeB z=c.tapeB z) ∧
      ownsA x.headA ∧ ownsB x.headB ∧ arithB x.headB) ∧
    (∀ t<u,(R t).state=3) ∧ (R u).state=7 := by
  intro T R
  let A:=texSelectedArithReverseAddress c.headA
  let B:=texSelectedArithReverseAddress c.headB
  have orbit (t : Nat) (ht : t≤u) :
      let x:=R t
      x.state=(if t=u then 7 else 3) ∧ x.headA=A (min t (u-1)) ∧ x.headB=B (min t (u-1)) ∧
      x.tapeA=c.tapeA ∧
      (∀ i<t,x.tapeB (B i)=putWord (c.tapeB (B i)) (decide (i+1=u)) (decide (i=0))) ∧
      (∀ z,(∀ i<t,z≠B i)→x.tapeB z=c.tapeB z) := by
    induction t with
    | zero =>
      change c.state=(if 0=u then 7 else 3) ∧ c.headA=A (min 0 (u-1)) ∧
        c.headB=B (min 0 (u-1)) ∧ c.tapeA=c.tapeA ∧ _ ∧ _
      rw [ite_eq_right (Nat.ne_of_lt positive),Nat.zero_min]
      have zeroA : c.headA=A 0 := by change c.headA=c.headA-0; omega
      have zeroB : c.headB=B 0 := by change c.headB=c.headB-0; omega
      exact ⟨start,zeroA,zeroB,rfl,fun i no=>(Nat.not_lt_zero i no).elim,fun _ _=>rfl⟩
    | succ t ih =>
      have lt : t<u := by omega
      have vis : min t (u-1)=t := Nat.min_eq_left (by omega)
      let x:=R t
      obtain ⟨mode,atA,atB,tapeA,written,exterior⟩ := ih (by omega)
      have q : x.state=3 := by
        rw [ite_eq_right (Nat.ne_of_lt lt)] at mode
        exact mode
      have aNow : x.headA=A t := atA.trans (congrArg A vis)
      have bNow : x.headB=B t := atB.trans (congrArg B vis)
      have tapeNow : x.tapeA=c.tapeA := tapeA
      have rawB : x.tapeB (B t)=c.tapeB (B t) := by
        apply exterior
        intro i hi neq
        have eq := texSelectedArithReverseAddressInject neq
        omega
      have marks : widthLo (x.tapeA x.headA)=decide (t+1=u) ∧
          widthHi (x.tapeA x.headA)=decide (t=0) := by
        rw [aNow,tapeNow]
        exact source t lt
      let motion := if t+1=u then Motion.stay else .left
      have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
          (⟨if t+1=u then 7 else 3,x.tapeA x.headA,
              putWord (c.tapeB (B t)) (decide (t+1=u)) (decide (t=0)),motion,motion⟩ : Instruction 8 a b) := by
        unfold T texActualSelectedPhysicalArithmeticTable
        rw [q]
        rw [ite_eq_right (by decide : (3:Fin 8)≠0),ite_eq_right (by decide : (3:Fin 8)≠1),
          ite_eq_right (by decide : (3:Fin 8)≠2),ite_eq_left rfl]
        rw [marks.1,marks.2,bNow,rawB]
        by_cases last : t+1=u
        · simp [motion,last]
        · simp [motion,last]
      let next := min (t+1) (u-1)
      have nextA : A t+motion.delta=A next := by
        by_cases last : t+1=u
        · have fix : next=t := by dsimp [next]; omega
          rw [fix]
          simp [motion,last,Motion.delta]
        · have fix : next=t+1 := by dsimp [next]; omega
          rw [fix]
          have delta : motion.delta=(-1:Int) := by simp [motion,last,Motion.delta]
          rw [delta]
          unfold A texSelectedArithReverseAddress
          simp only [Int.ofNat_eq_natCast]
          omega
      have nextB : B t+motion.delta=B next := by
        by_cases last : t+1=u
        · have fix : next=t := by dsimp [next]; omega
          rw [fix]
          simp [motion,last,Motion.delta]
        · have fix : next=t+1 := by dsimp [next]; omega
          rw [fix]
          have delta : motion.delta=(-1:Int) := by simp [motion,last,Motion.delta]
          rw [delta]
          unfold B texSelectedArithReverseAddress
          simp only [Int.ofNat_eq_natCast]
          omega
      let val:=putWord (c.tapeB (B t)) (decide (t+1=u)) (decide (t=0))
      have stepEq : R (t+1)=⟨if t+1=u then 7 else 3,c.tapeA,
          overwrite x.tapeB (B t) val,A next,B next⟩ := by
        change step T x=_
        unfold step
        rw [row]
        change (⟨if t+1=u then 7 else 3,overwrite x.tapeA x.headA (x.tapeA x.headA),
          overwrite x.tapeB x.headB val,x.headA+motion.delta,x.headB+motion.delta⟩ : Configuration 8 a b)=_
        rw [texSelectedArithReverseEcho,tapeNow,aNow,bNow,nextA,nextB]
      rw [stepEq]
      refine ⟨rfl,rfl,rfl,rfl,?_,?_⟩
      · intro i hi
        by_cases last : i=t
        · subst i
          change overwrite x.tapeB (B t) val (B t)=val
          exact ite_eq_left rfl
        · have different : B i≠B t := fun eq=>last (texSelectedArithReverseAddressInject eq)
          change overwrite x.tapeB (B t) val (B i)=_
          rw [show overwrite x.tapeB (B t) val (B i)=x.tapeB (B i) from ite_eq_right different]
          exact written i (by omega)
      · intro z off
        change overwrite x.tapeB (B t) val z=c.tapeB z
        rw [show overwrite x.tapeB (B t) val z=x.tapeB z from ite_eq_right (off t (by omega))]
        exact exterior z (fun i hi=>off i (by omega))
  refine ⟨?_,?_,?_⟩
  · intro t ht
    obtain ⟨mode,atA,atB,tapeA,written,exterior⟩ := orbit t ht
    have jlt : min t (u-1)<u := by have h:=Nat.min_le_right t (u-1); omega
    refine ⟨mode,atA,atB,tapeA,written,exterior,?_,?_,?_⟩
    · rw [atA]
      exact aGrant _ jlt
    · rw [atB]
      exact (bGrant _ jlt).1
    · rw [atB]
      exact (bGrant _ jlt).2
  · intro t ht
    have h := (orbit t ht.le).1
    rw [ite_eq_right (Nat.ne_of_lt ht)] at h
    exact h
  · have h := (orbit u (Nat.le_refl _)).1
    rw [ite_eq_left rfl] at h
    exact h

end TwoTapes.Physical.Preparation

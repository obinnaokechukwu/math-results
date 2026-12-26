module

public import WindowUnaryFramePaintCore

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The original q21/q24 writer, not a substitute table: reverse the authorized
B low-end chart onto A and stop exactly at the first q25. -/
theorem unaryFramePaintActualReversePrefixPositions {a b p : Nat} (old : Table 24 a b)
    (C : UnaryFramePaintCodec a b p) (input : Configuration 26 a b)
    (L : Nat) (positive : 0<L) (entry : input.state=21)
    (chart : ∀ j<L, C.lowB (input.tapeB (input.headB-Int.ofNat j))=decide (j+1=L)) :
    let R := run (unaryFramePaintTable old C) input
    (∀ t<L, (R t).state≠25) ∧
    (R L).state=25 ∧
    (R L).headA=input.headA+Int.ofNat (L-1) ∧
    (R L).headB=input.headB-Int.ofNat (L-1) ∧
    (R L).tapeB=input.tapeB ∧
    (∀ j<L, let z := input.headA+Int.ofNat j
      (R L).tapeA z=C.stampA (input.tapeA z) (decide (j=0)) (decide (j+1=L))) ∧
    (∀ z, (∀ j<L, z≠input.headA+Int.ofNat j) → (R L).tapeA z=input.tapeA z) ∧
    (∀ t≤L,let k:=if t=L then L-1 else t
      (R t).headA=input.headA+Int.ofNat k ∧ (R t).headB=input.headB-Int.ofNat k ∧
      (R t).tapeB=input.tapeB) := by
  intro R
  let T := unaryFramePaintTable old C
  let A (j : Nat) := input.headA+Int.ofNat j
  let B (j : Nat) := input.headB-Int.ofNat j
  let q (t : Nat) : Fin 26 := if t=0 then 21 else if t=L then 25 else 24
  let k (t : Nat) := if t=L then L-1 else t
  let w (j : Nat) := C.stampA (input.tapeA (A j)) (decide (j=0)) (decide (j+1=L))
  have inj {i j : Nat} (h : A i=A j) : i=j := by
    change input.headA+(i : Int)=input.headA+(j : Int) at h
    omega
  have hA (t : Nat) : A (t+1)=A t+1 := by
    change input.headA+((t+1 : Nat) : Int)=input.headA+(t : Int)+1
    simp only [Int.natCast_add]
    omega
  have hB (t : Nat) : B (t+1)=B t+(-1) := by
    change input.headB-((t+1 : Nat) : Int)=input.headB-(t : Int)+(-1)
    simp only [Int.natCast_add]
    omega
  have hold (t : Int → Fin b) (z : Int) : overwrite t z (t z)=t := by
    funext i
    by_cases atCell : i=z <;> simp [overwrite,atCell]
  have invariant (t : Nat) (bound : t≤L) :
      (R t).state=q t ∧ (R t).headA=A (k t) ∧ (R t).headB=B (k t) ∧
      (R t).tapeB=input.tapeB ∧
      (∀ j<t, (R t).tapeA (A j)=w j) ∧
      (∀ z, (∀ j<t, z≠A j) → (R t).tapeA z=input.tapeA z) := by
    induction t with
    | zero =>
      refine ⟨?_,?_,?_,rfl,?_,?_⟩
      · change input.state=q 0
        simpa [q] using entry
      · change input.headA=A (k 0)
        simp [A,k,show 0≠L by omega]
      · change input.headB=B (k 0)
        simp [B,k,show 0≠L by omega]
      · intro j hj
        omega
      · intro z _
        rfl
    | succ t ih =>
      have hit : t<L := by omega
      obtain ⟨state,ha,hb,b,paid,rest⟩ := ih (by omega)
      have pre : t≠L := by omega
      have ha' : (R t).headA=A t := by simpa [k,pre] using ha
      have hb' : (R t).headB=B t := by simpa [k,pre] using hb
      have raw : (R t).tapeA (A t)=input.tapeA (A t) := by
        apply rest
        intro j hj clash
        have same := inj clash
        omega
      have seen : C.lowB ((R t).tapeB ((R t).headB))=decide (t+1=L) := by
        rw [b,hb']
        exact chart t hit
      let x := R t
      have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
          (if t+1=L then ⟨25,w t,x.tapeB x.headB,.stay,.stay⟩
            else ⟨24,w t,x.tapeB x.headB,.right,.left⟩) := by
        change unaryFramePaintTable old C (R t).state
          ((R t).tapeA (R t).headA) ((R t).tapeB (R t).headB)=_
        rw [state,ha',raw]
        have active : q t=21 ∨ q t=24 := by
          by_cases first : t=0 <;> simp [q,first,pre]
        have leftBit : decide (q t=21)=decide (t=0) := by
          by_cases first : t=0 <;> simp [q,first,pre,show (24 : Fin 26)≠21 by decide]
        simp only [unaryFramePaintTable,ite_eq_left active,leftBit,seen,w,x]
        by_cases last : t+1=L <;> simp [last]
      change (step T x).state=q (t+1) ∧ (step T x).headA=A (k (t+1)) ∧
        (step T x).headB=B (k (t+1)) ∧ (step T x).tapeB=input.tapeB ∧
        (∀ j<t+1, (step T x).tapeA (A j)=w j) ∧
        (∀ z, (∀ j<t+1, z≠A j) → (step T x).tapeA z=input.tapeA z)
      have chartPaid (j : Nat) (hj : j<t+1) :
          overwrite x.tapeA x.headA (w t) (A j)=w j := by
        change overwrite (R t).tapeA (R t).headA (w t) (A j)=w j
        rw [ha']
        by_cases eq : j=t
        · subst j
          simp [overwrite]
        · have ne : A j≠A t := fun h => eq (inj h)
          simp [overwrite,ne,paid j (by omega)]
      have outside (z : Int) (hz : ∀ j<t+1, z≠A j) :
          overwrite x.tapeA x.headA (w t) z=input.tapeA z := by
        change overwrite (R t).tapeA (R t).headA (w t) z=input.tapeA z
        rw [ha']
        simp [overwrite,hz t (by omega),rest z (fun j hj => hz j (by omega))]
      unfold step
      dsimp only
      rw [row]
      by_cases last : t+1=L
      · have atLast : L-1=t := by omega
        simp only [ite_eq_left last]
        refine ⟨?_,?_,?_,?_,chartPaid,outside⟩
        · simp [q,last,show L≠0 by omega]
        · change x.headA+0=A (k (t+1))
          simpa [x,k,last,atLast] using ha'
        · change x.headB+0=B (k (t+1))
          simpa [x,k,last,atLast] using hb'
        · exact (hold x.tapeB x.headB).trans b
      · simp only [ite_eq_right last]
        refine ⟨?_,?_,?_,?_,chartPaid,outside⟩
        · simp [q,last]
        · change x.headA+1=A (k (t+1))
          simp [x,k,last,hA,ha']
        · change x.headB+(-1)=B (k (t+1))
          simp [x,k,last,hB,hb']
        · exact (hold x.tapeB x.headB).trans b
  obtain ⟨st,ha,hb,keep,ink,outside⟩ := invariant L (Nat.le_refl _)
  refine ⟨?_,?_,?_,?_,keep,ink,outside,?_⟩
  · intro t ht
    rw [(invariant t (Nat.le_of_lt ht)).1]
    by_cases zero : t=0 <;> simp [q,zero,show t≠L by omega]
  · simpa [q,show L≠0 by omega] using st
  · simpa [k,A] using ha
  · simpa [k,B] using hb

  · intro t ht
    exact ⟨(invariant t ht).2.1,(invariant t ht).2.2.1,(invariant t ht).2.2.2.1⟩

end TwoTapes.Physical.Preparation

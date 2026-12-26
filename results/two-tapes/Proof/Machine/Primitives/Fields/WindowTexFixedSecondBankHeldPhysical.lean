module
public import WindowTexFixedSecondBankProjection

@[expose] public section
namespace TwoTapes.Physical.Preparation

theorem texFixedSecondLiftBankHoldsIfRawPrefixHolds {n a b x y : Nat}
    (P : TexFixedSecondBankLanes a b x y) (raw : Table n x y)
    (c : Configuration n a b) (z : Int) (cap : Nat) :
    let R := run (texFixedSecondLiftBank P raw) c
    let Q := run raw (texFixedSecondBankProject P c)
    ((∀ i≤cap,(Q i).tapeA z=(Q 0).tapeA z) → ∀ i≤cap,(R i).tapeA z=c.tapeA z) ∧
    ((∀ i≤cap,(Q i).tapeB z=(Q 0).tapeB z) → ∀ i≤cap,(R i).tapeB z=c.tapeB z) := by
  intro R Q
  constructor
  · intro holds i le
    induction i with
    | zero => rfl
    | succ i ih =>
      let s := R i
      let r := raw s.state (P.readA (s.tapeA s.headA)) (P.readB (s.tapeB s.headB))
      have prev := ih (Nat.le_of_succ_le le)
      have Coupled := texFixedSecondBankProjectRun P raw c i
      have prevQ : texFixedSecondBankProject P s=Q i := Coupled
      have stepQ : Q (i+1)=step raw (texFixedSecondBankProject P s) := by
        change step raw (Q i)=step raw (texFixedSecondBankProject P s)
        rw [prevQ]
      have later : (Q (i+1)).tapeA z=(Q i).tapeA z :=
        (holds (i+1) le).trans (holds i (Nat.le_of_succ_le le)).symm
      change (step (texFixedSecondLiftBank P raw) s).tapeA z=c.tapeA z
      by_cases hit : z=s.headA
      · rw [stepQ,←prevQ] at later
        change overwrite (P.readA∘s.tapeA) s.headA r.writeA z=P.readA (s.tapeA z) at later
        rw [overwrite,ite_eq_left hit,hit] at later
        change overwrite s.tapeA s.headA (if r.writeA=P.readA (s.tapeA s.headA)
          then s.tapeA s.headA else P.putA (s.tapeA s.headA) r.writeA) z=c.tapeA z
        rw [overwrite,ite_eq_left hit,ite_eq_left later,← hit]
        exact prev
      · change overwrite s.tapeA s.headA _ z=c.tapeA z
        rw [overwrite,ite_eq_right hit]
        exact prev
  · intro holds i le
    induction i with
    | zero => rfl
    | succ i ih =>
      let s := R i
      let r := raw s.state (P.readA (s.tapeA s.headA)) (P.readB (s.tapeB s.headB))
      have prev := ih (Nat.le_of_succ_le le)
      have prevQ : texFixedSecondBankProject P s=Q i :=
        texFixedSecondBankProjectRun P raw c i
      have stepQ : Q (i+1)=step raw (texFixedSecondBankProject P s) := by
        change step raw (Q i)=step raw (texFixedSecondBankProject P s)
        rw [prevQ]
      have later : (Q (i+1)).tapeB z=(Q i).tapeB z :=
        (holds (i+1) le).trans (holds i (Nat.le_of_succ_le le)).symm
      change (step (texFixedSecondLiftBank P raw) s).tapeB z=c.tapeB z
      by_cases hit : z=s.headB
      · rw [stepQ,←prevQ] at later
        change overwrite (P.readB∘s.tapeB) s.headB r.writeB z=P.readB (s.tapeB z) at later
        rw [overwrite,ite_eq_left hit,hit] at later
        change overwrite s.tapeB s.headB (if r.writeB=P.readB (s.tapeB s.headB)
          then s.tapeB s.headB else P.putB (s.tapeB s.headB) r.writeB) z=c.tapeB z
        rw [overwrite,ite_eq_left hit,ite_eq_left later,← hit]
        exact prev
      · change overwrite s.tapeB s.headB _ z=c.tapeB z
        rw [overwrite,ite_eq_right hit]
        exact prev

end TwoTapes.Physical.Preparation

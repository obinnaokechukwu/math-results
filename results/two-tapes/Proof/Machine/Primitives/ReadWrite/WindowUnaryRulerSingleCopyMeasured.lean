module

public import WindowUnaryRulerSingleCopyCore
import WindowUnaryRulerSingleCopyStep

public section

namespace TwoTapes.Physical.Preparation

/-- One full cross-tape copy. Every position is owned and the
destination ruler digit lies in its scratch lease. The source
and the protected destination projection are unchanged, even
though the destination bits started arbitrarily dirty. -/
theorem rulerSingleCopyMeasured {a b p : Nat} (D : RulerDoubleCodec a b p)
    (m : Nat) (c : Configuration 2 a b) (positive : 0<m) (entry : c.state=0)
    (source : rulerSourceCertified D m c)
    (ownsA ownsB scratchB : Int → Prop)
    (aRead : ∀ i : Nat, i<m → ownsA (c.headA+Int.ofNat i))
    (bGrant : ∀ i : Nat, i<m → ownsB (c.headB+Int.ofNat i) ∧ scratchB (c.headB+Int.ofNat i)) :
    let R := run (rulerSingleCopyTable D) c
    (∀ t : Nat, t≤m → RulerSingleCopyFrame D m t c (R t) ∧
      ownsA (R t).headA ∧ ownsB (R t).headB ∧ scratchB (R t).headB ∧
      (∀ z : Int, D.keptB ((R t).tapeB z)=D.keptB (c.tapeB z))) ∧
    (∀ t : Nat, t<m → (R t).state=0) ∧ (R m).state=1 := by
  intro R
  have frames (t : Nat) (ht : t≤m) : RulerSingleCopyFrame D m t c (R t) := by
    induction t with
    | zero =>
      have q : c.state=(if (0 : Nat)=m then 1 else 0) := by
        rw [ite_eq_right (Nat.ne_of_lt positive)]
        exact entry
      have atStart (P : Int) : P=P+Int.ofNat (min 0 (m-1)) := by
        rw [Nat.zero_min,show Int.ofNat 0=0 from rfl,Int.add_zero]
      change RulerSingleCopyFrame D m 0 c c
      exact ⟨q,atStart _,atStart _,rfl,fun i no => (Nat.not_lt_zero i no).elim,fun _ _ => rfl⟩
    | succ t ih =>
      change RulerSingleCopyFrame D m (t+1) c (step (rulerSingleCopyTable D) (R t))
      exact rulerSingleCopyStepFrame D m t c (R t) source (by omega) (ih (by omega))
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have frame := frames t ht
    have pos : min t (m-1)<m := by
      have bound := Nat.min_le_right t (m-1)
      omega
    refine ⟨frame,?_,?_,?_,?_⟩
    · rw [frame.atA]
      exact aRead _ pos
    · rw [frame.atB]
      exact (bGrant _ pos).1
    · rw [frame.atB]
      exact (bGrant _ pos).2
    · intro z
      by_cases inside : ∃ i : Nat, i<t ∧ z=c.headB+Int.ofNat i
      · obtain ⟨i,hi,rfl⟩ := inside
        rw [frame.written i hi]
        exact D.outKept _ _ _
      · have out (i : Nat) (hi : i<t) : z≠c.headB+Int.ofNat i := fun bad =>
          inside ⟨i,hi,bad⟩
        rw [frame.exterior z out]
  · intro t ht
    have q := (frames t (Nat.le_of_lt ht)).mode
    rw [ite_eq_right (Nat.ne_of_lt ht)] at q
    exact q
  · have q := (frames m (Nat.le_refl _)).mode
    rw [ite_eq_left rfl] at q
    exact q

end TwoTapes.Physical.Preparation

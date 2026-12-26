module

public import FairRationalCutCoverApprox

@[expose] public section

namespace FairRationalCut

/-- Finite least excluded grid index, paid by induction rather than
a global least-element axiom for the real completion. -/
private theorem leastExcludedBelow (P : Nat → Prop) (N : Nat)
    (h : ∃ k ≤ N, ¬ P k) :
    ∃ k ≤ N, (¬ P k) ∧ ∀ j < k, P j := by
  classical
  induction N with
  | zero =>
    obtain ⟨k, hk, no⟩ := h
    have e : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    exact ⟨0, Nat.le_refl 0, no, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ N ih =>
    by_cases earlier : ∃ k ≤ N, ¬ P k
    · obtain ⟨k, hk, no, first⟩ := ih earlier
      exact ⟨k, Nat.le_succ_of_le hk, no, first⟩
    · obtain ⟨k, hk, no⟩ := h
      have hkn : ¬ k ≤ N := fun h => earlier ⟨k,h,no⟩
      have e : k = N+1 := by omega
      subst k
      refine ⟨N+1, Nat.le_refl _, no, ?_⟩
      intro j hj
      exact Classical.byContradiction (fun absent => earlier ⟨j, Nat.le_of_lt_succ hj, absent⟩)

/-- A finite cut is bracketed by rational bounds no more than ε apart.
Finiteness is the literal outside-threshold premise. -/
theorem finiteCut_bracket (a : Cut) (q ε : Rat) (outside : ¬ a.lower q) (pos : 0 < ε) :
    ∃ l u, ∃ hl : 0 ≤ l, ofRat l hl ≤ a ∧ ¬ a.lower u ∧ u ≤ l+ε := by
  let kInt := (q/ε).floor + 1
  have hK : q/ε < (kInt : Rat) := Rat.lt_floor_add_one _
  have qn : 0 ≤ q := nonneg_of_not_lower outside
  have divn : (0 : Rat) ≤ q/ε := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg qn (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  have ki : 0 ≤ kInt :=
    Rat.intCast_nonneg.mp (Rat.le_trans divn (Rat.le_of_lt hK))
  let grid : Nat → Rat := fun n => (n : Rat)*ε
  have grid_above : q < grid kInt.toNat := by
    have hcast : ((kInt.toNat : Nat) : Rat) = (kInt : Rat) := by
      have hi : ((kInt.toNat : Nat) : Int) = kInt := Int.toNat_of_nonneg ki
      exact (Rat.intCast_natCast kInt.toNat).symm.trans
        (congrArg (fun z : Int => (z : Rat)) hi)
    change q < ((kInt.toNat : Nat) : Rat)*ε
    rw [hcast]
    exact (Rat.div_lt_iff pos).mp hK
  have outside_grid : ¬ a.lower (grid kInt.toNat) :=
    fun h => outside (a.down (Rat.le_of_lt grid_above) h)
  obtain ⟨k, _, not_k, prior⟩ := leastExcludedBelow
    (fun n => a.lower (grid n)) kInt.toNat ⟨kInt.toNat, Nat.le_refl _, outside_grid⟩
  cases k with
  | zero =>
    refine ⟨0,0,Rat.le_refl,zero_le a, ?_, ?_⟩
    · have zeroCast : ((0 : Nat) : Rat) = (0 : Rat) := rfl
      have hz : grid 0 = 0 := by
        change ((0 : Nat) : Rat)*ε = 0
        exact (congrArg (fun z : Rat => z*ε) zeroCast).trans (Rat.zero_mul ε)
      rw [hz] at not_k
      exact not_k
    · simpa only [Rat.zero_add] using Rat.le_of_lt pos
  | succ k =>
    have g0 : 0 ≤ grid k := Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt pos)
    refine ⟨grid k, grid (k+1), g0, ?_, not_k, ?_⟩
    · intro r hr
      exact a.down (Rat.le_of_lt hr) (prior k (Nat.lt_succ_self k))
    · have eq : grid (k+1) = grid k+ε := by
        change (((k+1 : Nat) : Rat)*ε) = (k : Rat)*ε+ε
        have oneCast : ((1 : Nat) : Rat) = (1 : Rat) := rfl
        calc
          _ = ((k : Rat)+((1 : Nat) : Rat))*ε :=
            congrArg (fun z : Rat => z*ε) (Rat.natCast_add k 1)
          _ = (k : Rat)*ε+((1 : Nat) : Rat)*ε := Rat.add_mul _ _ _
          _ = (k : Rat)*ε+ε := congrArg (fun z : Rat => (k : Rat)*ε+z)
            ((congrArg (fun z : Rat => z*ε) oneCast).trans (Rat.one_mul ε))
      rw [eq]
      exact Rat.le_refl

end FairRationalCut

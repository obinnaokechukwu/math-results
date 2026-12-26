module

public import TrailingOriginalCappedAfterAuthenticCrossingDebit
public import IndexedProductRetainedCrossingDebit

@[expose] public section

namespace TwoTapes.TrailingInput

open TwoTapes.StagedDecoder TwoTapes.ReplyCutResource

/-- Actual original crossed-product argument at one finite cap, using
the same real full bounded run for the gross/capped noncrossing events
and billed physical work. Row and column rate input slots mention the
literal original predicates, rather than a separately supplied trace
or a retained-sample normalization. -/
theorem trailing_original_actual_indexed_product_lower_from_marginals
    {p κ N b H a n samples : Nat} {Q Sym : Type}
    (M : TrailingMachine p Q (StoreTuple κ) Sym (Fin κ → Bool))
    (tables : Fin samples → CoinTable) (T K q D β den factor : Nat)
    (arity : b = 4 * a) (branch : 2 ≤ b) (positive : 0 < q)
    (dPositive : 0 < D) (depth : H ≤ D) (nonempty : 0 < n)
    (queryWidth : b ^ H * (4 * q) = N) (covered : N + N ≤ T)
    (crossingPaid : (4 * factor) * (N * H / b) ≤ H * (N / 2))
    (words : Fin n → Fin κ → Fin N → Bool)
    (global : Fin n → Nat → Fin κ → Nat)
    (errorCap : Fin H → Nat) (initial : ReplayState p Q Sym)
    (rows : ∀ (v : Parent b H) (j : Fin (2 * a)) i, samples ≤
      factor * indexEventCount (fun d : Fin samples =>
        trailingActualCappedGrossAccurate M (tables d) T K q (words i) (global i)
          errorCap initial v (middleChildSlot arity j)))
    (columns : ∀ (v : Parent b H) (j : Fin (2 * a)) d, (2 * factor) *
      indexEventCount (fun i : Fin n =>
        trailingOriginalCappedCheapNoncrossing M (tables d) T K q D β den (words i) (global i)
          errorCap initial v (middleChildSlot arity j)) ≤ n) :
    let source (i : Fin n) := paperBinaryStoreCommands N T (words i)
      (sourceLeafCommand (global i) N (4 * q))
    let charge (i : Fin n) (d : Fin samples) :=
      trailingCappedMeasuredCost M (source i) (tables d) T K (trailingInitial initial)
    ∃ i : Fin n, (H * (N / 2)) * samples ≤
      (4 * factor * (2 + ((4 * den) * (p * β + 1)) * p)) * sumFin (charge i) := by
  intro source charge
  let leaf := 4 * q
  let loss := N * H / b
  let cost := 2 + ((4 * den) * (p * β + 1)) * p
  let gross (i : Fin n) (d : Fin samples) :=
    trailingActualCappedGrossAccurate (b := b) M (tables d) T K q
      (words i) (global i) errorCap initial
  let hit (i : Fin n) (d : Fin samples) :=
    trailingOriginalCappedCheapNoncrossing (b := b) M (tables d) T K q D β den
      (words i) (global i) errorCap initial
  have included (i : Fin n) (d : Fin samples) (v : Parent b H) (j : Fin b) :
      hit i d v j → gross i d v j :=
    trailing_original_capped_noncrossing_implies_gross M (tables d) T K q D β den
      (words i) (global i) errorCap initial v j
  have same (i : Fin n) (d : Fin samples) :
      hit i d = fun v j => gross i d v j ∧ hit i d v j := by
    funext v j
    exact propext ⟨fun h => ⟨included i d v j h, h⟩, And.right⟩
  have point (i : Fin n) (d : Fin samples) : middleTrueWeight arity leaf (gross i d) ≤
      (cost * charge i d + loss) + middleTrueWeight arity leaf (fun v j => gross i d v j ∧ hit i d v j) := by
    rw [← same i d]
    exact trailing_original_capped_gross_resource_after_authentic_crossing M (tables d) T K q D β den
      arity branch positive dPositive depth queryWidth covered (words i) (global i) errorCap initial
  have reserve : (4 * factor) * loss ≤ H * ((b ^ H * leaf) / 2) := by
    calc
      _ ≤ H * (N / 2) := crossingPaid
      _ = _ := congrArg (fun width : Nat => H * (width / 2)) queryWidth.symm
  have rare (v : Parent b H) (j : Fin (2 * a)) (d : Fin samples) :
      (2 * factor) * indexEventCount (fun i : Fin n =>
        gross i d v (middleChildSlot arity j) ∧ hit i d v (middleChildSlot arity j)) ≤ n := by
    have smaller : indexEventCount (fun i : Fin n =>
        gross i d v (middleChildSlot arity j) ∧ hit i d v (middleChildSlot arity j)) ≤
        indexEventCount (fun i : Fin n => hit i d v (middleChildSlot arity j)) :=
      indexed_event_count_mono (fun _ h => h.2)
    exact Nat.le_trans (Nat.mul_le_mul_left (2 * factor) smaller) (columns v j d)
  have selected := some_indexed_input_has_middle_mean_after_crossing nonempty arity leaf
    factor cost loss charge gross hit reserve point rows rare
  simpa only [leaf, queryWidth] using selected

end TwoTapes.TrailingInput

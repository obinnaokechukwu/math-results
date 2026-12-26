module

public import ActualLabelTreeFibres
public import IndexedFintypeCountBridge
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Exact original independent data-word and complete label-tree population. -/

namespace TwoTapes.WindowList

open TwoTapes.BalancedRateWindows
open TwoTapes.ReplyCutResource

abbrev OriginalDataLabelPopulation (κ half r H N : Nat) :=
  (Fin κ → Fin N → Bool) × LabelTreeSample half (Fin κ → Fin r) H

noncomputable def originalDataLabelIndex (κ half r H N : Nat) :
    Fin (Fintype.card (OriginalDataLabelPopulation κ half r H N)) ≃ OriginalDataLabelPopulation κ half r H N :=
  (Fintype.equivFin _).symm

noncomputable def originalIndexedData (κ half r H N : Nat)
    (i : Fin (Fintype.card (OriginalDataLabelPopulation κ half r H N))) : Fin κ → Fin N → Bool :=
  (originalDataLabelIndex κ half r H N i).1

noncomputable def originalIndexedLabels (κ half r H N : Nat)
    (i : Fin (Fintype.card (OriginalDataLabelPopulation κ half r H N))) :
    LabelTreeSample half (Fin κ → Fin r) H :=
  (originalDataLabelIndex κ half r H N i).2

/-- Data are the original full words, independent of the complete set
of trees containing all node labels. No label sample is thrown away. -/
theorem original_data_label_population_card (κ half r H N : Nat) :
    Fintype.card (OriginalDataLabelPopulation κ half r H N) =
      2 ^ (κ * N) * Fintype.card (LabelTreeSample half (Fin κ → Fin r) H) := by
  change Fintype.card ((Fin κ → Fin N → Bool) × LabelTreeSample half (Fin κ → Fin r) H) = _
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin, ← Nat.pow_mul 2 N κ, Nat.mul_comm N κ]

/-- Exact count transfer from the actual original labels+data count to
an indexed predicate using the chosen source data/label enumerations.
This can instantiate the whole-input/coin resource theorem without putting
finite sum and physical trace implementation in one import closure. -/
theorem original_data_label_event_reindex (κ half r H N : Nat)
    (P : OriginalDataLabelPopulation κ half r H N → Prop) :
    indexEventCount (fun i => P (originalIndexedData κ half r H N i, originalIndexedLabels κ half r H N i)) = countWhere P := by
  exact reindexed_countWhere (originalDataLabelIndex κ half r H N) P

end TwoTapes.WindowList

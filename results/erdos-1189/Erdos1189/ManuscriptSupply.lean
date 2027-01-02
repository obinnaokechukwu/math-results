module
public import Erdos1189.ManuscriptTableExistence
public import Erdos1189.SupplyPhysicalRoster
public import Erdos1189.FixedSizeTail
import Mathlib.Tactic.Linarith

@[expose] public section
namespace Erdos1189
open Filter
open scoped Topology

/-- Lemma 5.2 of the manuscript, with the genuinely chosen parameters,
retained bins, and prime tuple labels from the actual table construction.
Both count and reciprocal mass refer to the same full integer roster.
The halved tolerance supplies the original stronger mass threshold. -/
theorem manuscript_supply (ε:ℝ) (he:0<ε) :
    ∃ C:ℝ,∃ K:ConstructionParameters (ε/2) C,∃ L:List ℝ,∃ J:ℕ,
      ∀ᶠ x:ℕ in atTop,∃ P:PrimeBinParameters,
        ∃ M:ManuscriptControlLabels P (x:ℝ) K.delta K.eta L,
          Nonempty (ManuscriptTableData (ε/2) C K x L J P M) ∧
          let R:=supplyFullModuli (large:=retainedLargeEmbedding P)
            (u:=fun a=>rawPrimeBinEnd P a.val) (x:=x)
            ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^K.lam⌋₊ M.labels.p
          (1-Real.log 2-ε/2)*(x:ℝ)≤(R.card:ℝ) ∧
            (3/2-Real.log 2-ε/2)*Real.log (x:ℝ)≤reciprocalMass R := by
  obtain ⟨C,K,L,J,hEvent⟩:=manuscript_table_data_eventually (ε/2) (by linarith)
  refine ⟨C,K,L,J,?_⟩
  filter_upwards [hEvent] with x hx
  obtain ⟨P,M,⟨T⟩⟩:=hx
  refine ⟨P,M,⟨T⟩,?_⟩
  dsimp only
  constructor
  · exact (mul_le_mul_of_nonneg_right (by linarith :
      1-Real.log 2-ε/2≤1-Real.log 2-(ε/2)/2) (Nat.cast_nonneg x)).trans T.hLarge
  · exact T.hMass.trans (reciprocalMass_mono
      (supplyMandatory_subset (large:=retainedLargeEmbedding P)
        (u:=fun a=>rawPrimeBinEnd P a.val) (x:=x)
        ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^K.lam⌋₊ M.labels.p))

end Erdos1189

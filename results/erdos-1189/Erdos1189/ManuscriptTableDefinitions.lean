module
public import Erdos1189.ControlPrimeManuscript
public import Erdos1189.BalancedCodeCounts
public import Erdos1189.ConstructionParameters
public import Erdos1189.ActualPatternTrace

@[expose] public section
namespace Erdos1189
open scoped Classical

/-- The literal small/large digit reservation size for each actual
retained bin. -/
noncomputable def manuscriptBinDigits (P:PrimeBinParameters) (D:ℕ) (a:RetainedPrimeBin P) : ℕ :=
  if ∃ j:Fin (retainedLargeIndex P).card,retainedLargeEmbedding P j=a then D else 1

/-- Balanced c_{pv} for the original actual prime labels. -/
noncomputable def manuscriptCodeCounts (P:PrimeBinParameters) (D:ℕ)
    (a:RetainedPrimeBin P) (q:RetainedPrimeCode P a) (v:Fin P.h) : ℕ :=
  balancedCodeCount (retainedPrimeLabel P a q) (manuscriptBinDigits P D a) P.h v

theorem manuscriptBinDigits_small (P:PrimeBinParameters) (D:ℕ) (a:RetainedPrimeBin P)
    (ha:∀ j:Fin (retainedLargeIndex P).card,retainedLargeEmbedding P j≠a) :
    manuscriptBinDigits P D a=1 := by
  unfold manuscriptBinDigits
  rw [ite_eq_right (fun ⟨j,hj⟩=>ha j hj)]

theorem manuscriptBinDigits_large (P:PrimeBinParameters) (D:ℕ) (j:Fin (retainedLargeIndex P).card) :
    manuscriptBinDigits P D (retainedLargeEmbedding P j)=D := by
  unfold manuscriptBinDigits
  rw [ite_eq_left ⟨j,rfl⟩]

end Erdos1189

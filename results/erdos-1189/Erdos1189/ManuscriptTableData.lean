module
public import Erdos1189.ManuscriptTableDefinitions
public import Erdos1189.RichPhysicalDenseStep
public import Erdos1189.ActualControlCapacity
public import Erdos1189.ActualTableOverhead
public import Erdos1189.ActualTableRoom
public import Erdos1189.ActualTupleIncrementBound
public import Erdos1189.ActualBinScaleBounds
public import Erdos1189.MainConstructionModel

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- The common literal table data shared by the existential and
the synchronized-density proofs. No choice of selected patterns is
stored here: all admissible multiplicity choices use the same
prime labels, code multiplicities and capacities. -/
structure ManuscriptTableData (ε C:ℝ) (K:ConstructionParameters ε C) (x:ℕ) (L:List ℝ)
    (J:ℕ) (P:PrimeBinParameters)
    (M:ManuscriptControlLabels P (x:ℝ) K.delta K.eta L) where
  baseTwo : 2≤⌊(x:ℝ)^K.delta⌋₊
  hBound : ∀ extra≤J,max (2^extra*⌊(x:ℝ)^K.delta⌋₊)
    (⌊(x:ℝ)^K.delta⌋₊*⌊(x:ℝ)^K.delta⌋₊)*⌊(x:ℝ)^K.delta⌋₊≤x
  hSq : ⌊(x:ℝ)^(1/2:ℝ)⌋₊*⌊(x:ℝ)^(1/2:ℝ)⌋₊≤x
  hH : 1≤⌊(x:ℝ)^K.lam⌋₊
  hHX : ⌊(x:ℝ)^K.lam⌋₊≤⌊(x:ℝ)^(1/2:ℝ)⌋₊
  hVX : ⌊(x:ℝ)^(2*K.mu)⌋₊≤⌊(x:ℝ)^(1/2:ℝ)⌋₊
  hReserved : ∀ p∈(reservedPrimeLabels (x:ℝ) L).toFinset,
    p.Prime ∧ ⌊(x:ℝ)^K.delta⌋₊<p ∧ p≤⌊(x:ℝ)^(1/2:ℝ)⌋₊ ∧
    p-1≤(boundedBaseDivisors ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^(1/2:ℝ)⌋₊).card
  hRequired : ∀ extra≤J,∀ A O:Finset ℕ,O⊆(reservedPrimeLabels (x:ℝ) L).toFinset→
    ∀ d∈requiredRootMultipliers ⌊(x:ℝ)^K.delta⌋₊ O
      (chosenAuxLevels ⌊(x:ℝ)^K.delta⌋₊ extra A),d≤⌊(x:ℝ)^(1/2:ℝ)⌋₊
  hAdjust : ∀ gap:ℕ,(gap:ℝ)≤(x:ℝ)/(8*(Real.log (x:ℝ))^2)→
    ∃ extra≤J,∃ A O:Finset ℕ,A⊆oddPrimeExtras ⌊(x:ℝ)^K.delta⌋₊ ∧
      O⊆(reservedPrimeLabels (x:ℝ) L).toFinset ∧
      extra+(∑ p∈A,(p-1))+(∑ p∈O,(p-1))=gap
  hRoot : ⌊(x:ℝ)^K.delta⌋₊+1≤M.labels.p .root-(retainedLargeIndex P).card ∧
    M.labels.p .root-(retainedLargeIndex P).card≤
      (boundedBaseDivisors ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^(1/2:ℝ)⌋₊).card
  hCode : ∀ a v,M.labels.p (.code a v)-retainedPrimeLevel P a≤
    (boundedBaseDivisors ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^(1/2:ℝ)⌋₊).card
  hRootSwitch : ∀ i,M.labels.p (.switch i)-1≤
    (boundedBaseDivisors ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^(1/2:ℝ)⌋₊).card
  hCodePrime : ∀ a q v,manuscriptCodeCounts P ⌊(x:ℝ)^K.mu⌋₊ a q v≤
    (boundedBaseDivisors ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^(1/2:ℝ)⌋₊).card
  hSwitchPrime : ⌊(x:ℝ)^K.mu⌋₊≤
    (boundedBaseDivisors ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^(2*K.mu)⌋₊).card
  hBin : ∀ a q,M.labels.p (.prime a q)≤rawPrimeBinEnd P a.val
  hEndpoint : ∀ a:RetainedPrimeBin P,0<rawPrimeBinEnd P a.val
  hRootProd : M.labels.p .root≤⌊(x:ℝ)^(1/2:ℝ)⌋₊
  hCodeProd : ∀ a v,M.labels.p (.code a v)≤⌊(x:ℝ)^(1/2:ℝ)⌋₊
  hRootSwitchProd : ∀ i,M.labels.p .root * M.labels.p (.switch i)≤⌊(x:ℝ)^(1/2:ℝ)⌋₊
  hCodePrimeProd : ∀ a q v,M.labels.p (.code a v) * M.labels.p (.prime a q)≤⌊(x:ℝ)^(1/2:ℝ)⌋₊
  hSwitchPrimeProd : ∀ i j:Fin (retainedLargeIndex P).card,∀ q:RetainedPrimeCode P (retainedLargeEmbedding P j),
    M.labels.p (.switch i) * M.labels.p (.prime (retainedLargeEmbedding P j) q) * ⌊(x:ℝ)^(2*K.mu)⌋₊≤x
  hFull : ∀ j,constructionWstar (actualFullCount (large:=retainedLargeEmbedding P)
    (u:=fun a=>rawPrimeBinEnd P a.val) (x:=x) ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^K.lam⌋₊) j+1<⌊(x:ℝ)^K.mu⌋₊
  hTuple : ∀ A:ConstructionType (retainedLargeEmbedding P) (fun a=>rawPrimeBinEnd P a.val) x,
    (Fintype.card (ConstructionTuple (RetainedPrimeCode P) A):ℝ)≤(x:ℝ)/(8*(Real.log (x:ℝ))^2)
  hSmall : ((supplyMandatoryModuli (large:=retainedLargeEmbedding P)
    (u:=fun a=>rawPrimeBinEnd P a.val) (x:=x) ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^K.lam⌋₊ M.labels.p).card:ℝ)+
      (Fintype.card (ConstructionControl (retainedLargeEmbedding P) (M.labels.p .root)
        (fun a v=>M.labels.p (.code a v)) (fun i=>M.labels.p (.switch i)) (retainedPrimeLevel P)
        ⌊(x:ℝ)^K.mu⌋₊ (manuscriptCodeCounts P ⌊(x:ℝ)^K.mu⌋₊)
        (constructionWstar (actualMandatoryCount (large:=retainedLargeEmbedding P)
          (u:=fun a=>rawPrimeBinEnd P a.val) (x:=x) ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^K.lam⌋₊))):ℝ)+
      primePowerCost (basePeriod ⌊(x:ℝ)^K.delta⌋₊)<ε*(x:ℝ)
  hLarge : (1-Real.log 2-ε/2)*(x:ℝ)≤
    ((supplyFullModuli (large:=retainedLargeEmbedding P) (u:=fun a=>rawPrimeBinEnd P a.val)
      (x:=x) ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^K.lam⌋₊ M.labels.p).card:ℝ)
  hTuples : ((supplyTupleRoster (large:=retainedLargeEmbedding P)
    (u:=fun a=>rawPrimeBinEnd P a.val) (x:=x) M.labels.p).card:ℝ)≤ε*(x:ℝ)
  hFullUpper : ((supplyFullModuli (large:=retainedLargeEmbedding P)
    (u:=fun a=>rawPrimeBinEnd P a.val) (x:=x) ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^K.lam⌋₊ M.labels.p).card:ℝ)≤
      (1-Real.log 2+ε)*(x:ℝ)
  hMass : (3/2-Real.log 2-ε)*Real.log (x:ℝ)≤
    reciprocalMass (supplyMandatoryModuli (large:=retainedLargeEmbedding P)
      (u:=fun a=>rawPrimeBinEnd P a.val) (x:=x) ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^K.lam⌋₊ M.labels.p)
  hI : ∀ w:ConstructionType (retainedLargeEmbedding P) (fun a=>rawPrimeBinEnd P a.val) x→ℕ,
    (∀ A,0<w A ∧ actualMandatoryCount ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^K.lam⌋₊ A≤w A ∧
      w A≤actualFullCount ⌊(x:ℝ)^K.delta⌋₊ ⌊(x:ℝ)^K.lam⌋₊ A)→
    RowIrreducible M.labels.p constructionRowSupport
      (Finset.univ:Finset (ConstructionRow w (M.labels.p .root)
        (fun a v=>M.labels.p (.code a v)) (fun i=>M.labels.p (.switch i))
        (retainedPrimeLevel P) ⌊(x:ℝ)^K.mu⌋₊ (manuscriptCodeCounts P ⌊(x:ℝ)^K.mu⌋₊)
        (constructionWstar w)))

end Erdos1189

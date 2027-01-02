module
public import Challenge.ControlGeometry

@[expose] public section

section

-- Statement dependency source: Erdos1189/ControlPrimeLabelsEventual.lean

namespace Erdos1189

open Filter Finset

open scoped Topology

structure ActualControlPrimeLabels (P:PrimeBinParameters) (x a₀ a₁:ℝ) (L:List ℝ) where
  p : ConstructionCoordinate (RetainedPrimeBin P) (RetainedPrimeCode P) P.h (retainedLargeIndex P).card→ℕ
  injective : Function.Injective p
  prime : ∀ i,(p i).Prime
  optionalAvoid : ∀ i,p i∉(reservedPrimeLabels x L).toFinset
  aboveBase : ∀ i,P.lo<(p i:ℝ)
  rootBounds : x^a₀/2<(p .root:ℝ) ∧ (p .root:ℝ)≤x^a₀
  codeBounds : ∀ a v,x^a₀/2<(p (.code a v):ℝ) ∧ (p (.code a v):ℝ)≤x^a₀
  switchBounds : ∀ i,x^a₁/2<(p (.switch i):ℝ) ∧ (p (.switch i):ℝ)≤x^a₁
  pattern : ∀ a q,p (.prime a q)=retainedPrimeLabel P a q

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ControlPrimeManuscript.lean

namespace Erdos1189

open Finset Filter

open scoped Topology

noncomputable def ActualControlPrimeLabels.roster {P:PrimeBinParameters} {x a₀ a₁:ℝ} {L:List ℝ}
    (A:ActualControlPrimeLabels P x a₀ a₁ L) : Finset ℕ :=
  univ.image A.p

structure ManuscriptControlLabels (P:PrimeBinParameters) (x δ η:ℝ) (L:List ℝ) where
  labels : ActualControlPrimeLabels P x (3*δ) (1/2-η/3) L
  rootLower : x^(2*δ)≤(labels.p .root:ℝ)
  codeLower : ∀ a v,x^(2*δ)≤(labels.p (.code a v):ℝ)
  switchLower : ∀ i,x^(1/2-η/2)≤(labels.p (.switch i):ℝ)
  disjointBaseOptional : Disjoint (Nat.primesLE ⌊x^δ⌋₊∪(reservedPrimeLabels x L).toFinset) labels.roster

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ManuscriptTableDefinitions.lean

namespace Erdos1189

open scoped Classical

noncomputable def manuscriptBinDigits (P:PrimeBinParameters) (D:ℕ) (a:RetainedPrimeBin P) : ℕ :=
  if ∃ j:Fin (retainedLargeIndex P).card,retainedLargeEmbedding P j=a then D else 1

noncomputable def manuscriptCodeCounts (P:PrimeBinParameters) (D:ℕ)
    (a:RetainedPrimeBin P) (q:RetainedPrimeCode P a) (v:Fin P.h) : ℕ :=
  balancedCodeCount (retainedPrimeLabel P a q) (manuscriptBinDigits P D a) P.h v

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ManuscriptControlIrreducible.lean

namespace Erdos1189

open Filter Finset

open scoped Topology BigOperators Classical

theorem manuscript_control_irreducible_eventually {ε C:ℝ} (K:ConstructionParameters ε C) :
    ∀ᶠ z:ℝ in atTop,∀ (P:PrimeBinParameters) (L:List ℝ)
      (M:ManuscriptControlLabels P z K.delta K.eta L),
      P.lo=z^K.delta→P.mid=z^K.alpha→P.hi=z^(1/2-K.eta)→P.β=1+K.theta→P.h=K.h→
      0<(retainedLargeIndex P).card→
      ∀ w:ConstructionType (retainedLargeEmbedding P) (fun a=>rawPrimeBinEnd P a.val) ⌊z⌋₊→ℕ,
      (∀ A,0<w A ∧ w A≤actualFullCount ⌊z^K.delta⌋₊ ⌊z^K.lam⌋₊ A)→
      RowIrreducible M.labels.p constructionRowSupport
        (univ : Finset (ConstructionRow w (M.labels.p .root) (fun a v=>M.labels.p (.code a v))
          (fun i=>M.labels.p (.switch i)) (retainedPrimeLevel P) ⌊z^K.mu⌋₊
          (manuscriptCodeCounts P ⌊z^K.mu⌋₊) (constructionWstar w))) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/CutoffCountingModel.lean

namespace Erdos1189

noncomputable def binaryEntropy (u:ℝ) : ℝ := -u*Real.log u-(1-u)*Real.log (1-u)

noncomputable def highCutoffRoster (x:ℕ) (γ:ℝ) : Finset (Finset ℕ) :=
  (cutoffRoster x).filter (fun S=>(3/2-Real.log 2-γ)*Real.log (x:ℝ)≤(reciprocalWeight S:ℝ))

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/MainConstructionModel.lean

namespace Erdos1189

open Filter

open scoped Topology

def DenseConstruction : Prop :=
  ∀ ε:ℝ,0<ε→ε<(1-Real.log 2)/2→∀ᶠ x:ℕ in atTop,
    ∀ k:ℕ, ε*(x:ℝ)≤(k:ℝ)→(k:ℝ)≤(1-Real.log 2-ε)*(x:ℝ)→
      ∃ S:Finset ℕ,Irreducible S∧S.card=k∧(∀ n∈S,n≤x)∧
        (3/2-Real.log 2-ε)*Real.log (x:ℝ)≤(reciprocalWeight S:ℝ)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/SupplyPhysicalRoster.lean

namespace Erdos1189

open Finset

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

abbrev SupplyTuple := ConstructionPatternKey (Q:=Q) (large:=large) (u:=u) (x:=x)

abbrev SupplyCell (Y H:ℕ) :=
  Σ j:SupplyTuple (Q:=Q) (large:=large) (u:=u) (x:=x),↥(actualPatternMultipliers Y H j.1)

noncomputable def supplyTupleValue (p:ConstructionCoordinate I Q h b→ℕ)
    (j:SupplyTuple (Q:=Q) (large:=large) (u:=u) (x:=x)) : ℕ :=
  ∏ i∈patternKeySupport (h:=h) j,p i

noncomputable def supplyFullModuli (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ) : Finset ℕ :=
  (univ:Finset (SupplyCell (large:=large) (u:=u) (x:=x) (Q:=Q) Y H)).image
    (fun z=>supplyTupleValue p z.1*z.2.val)

noncomputable def supplyMandatoryModuli (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ) : Finset ℕ :=
  ((univ:Finset (SupplyCell (large:=large) (u:=u) (x:=x) (Q:=Q) Y H)).filter
    (fun z=>z.2.val∈mandatoryPatternMultipliers Y H z.1.1)).image
    (fun z=>supplyTupleValue p z.1*z.2.val)

noncomputable def supplyTupleRoster (p:ConstructionCoordinate I Q h b→ℕ) : Finset ℕ :=
  (univ:Finset (SupplyTuple (Q:=Q) (large:=large) (u:=u) (x:=x))).image (supplyTupleValue p)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ManuscriptTableData.lean

namespace Erdos1189

open scoped BigOperators Classical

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

end





section

-- Statement dependency source: Erdos1189/ManuscriptMainEndpoints.lean

namespace Erdos1189

open Filter

open scoped Topology Asymptotics

theorem manuscript_main :
    ((fun k:ℕ=>(enumeratedm k:ℝ)) ~[atTop] (fun k:ℕ=>(k:ℝ)/(1-Real.log 2))) ∧
    ((fun k:ℕ=>(enumeratedR k:ℝ)) ~[atTop] (fun k:ℕ=>(3/2-Real.log 2)*Real.log (k:ℝ))) ∧
    ((fun x:ℕ=>(enumeratedCutoffR x:ℝ)) ~[atTop] (fun x:ℕ=>(3/2-Real.log 2)*Real.log (x:ℝ))) ∧
    DenseConstruction := by
  sorry

theorem manuscript_divisor_relaxation :
    (∀ k:ℕ,5≤k→enumeratedR k≤relaxedDivisorValue k) ∧
    (∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,
      |(relaxedDivisorValue k:ℝ)-((3/2-Real.log 2)*Real.log (k:ℝ)+Real.log (Real.log (k:ℝ))/2)|≤C) ∧
    Tendsto (fun k:ℕ=>((relaxedDivisorValue k:ℝ)-(enumeratedR k:ℝ))/Real.log (k:ℝ)) atTop (𝓝 0) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/CutoffPartition.lean

namespace Erdos1189

open Filter Finset

open scoped Topology

noncomputable def cutoffFamilyWeight (F:Finset (Finset ℕ)) (z:ℝ) : ℝ := ∑ S∈F,z^S.card

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/CutoffConcentration.lean

namespace Erdos1189

open Filter Finset

open scoped Topology

noncomputable def cutoffTailProbability (F:Finset (Finset ℕ)) (z:ℝ) (A:Finset (Finset ℕ)) : ℝ :=
  cutoffFamilyWeight A z/cutoffFamilyWeight F z

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ManuscriptCutoffTheorems.lean

namespace Erdos1189

open Filter Finset

open scoped Topology Asymptotics

theorem cutoff_density_equivalent (k:ℕ→ℕ) (t:ℝ) (ht:0<t) (htc:t<1-Real.log 2)
    (hSize:Tendsto (fun x:ℕ=>(k x:ℝ)/(x:ℝ)) atTop (𝓝 t)) :
    (fun x:ℕ=>Real.log (cutoffPolynomial x (k x):ℝ)) ~[atTop]
      (fun x:ℕ=>(1-Real.log 2)*(x:ℝ)*binaryEntropy (t/(1-Real.log 2))) := by
  sorry

theorem cutoff_density_high_equivalent (γ:ℝ) (hγ:0<γ) (k:ℕ→ℕ) (t:ℝ) (ht:0<t) (htc:t<1-Real.log 2)
    (hSize:Tendsto (fun x:ℕ=>(k x:ℝ)/(x:ℝ)) atTop (𝓝 t)) :
    (fun x:ℕ=>Real.log (((highCutoffRoster x γ).filter (fun S=>S.card=k x)).card:ℝ)) ~[atTop]
      (fun x:ℕ=>(1-Real.log 2)*(x:ℝ)*binaryEntropy (t/(1-Real.log 2))) := by
  sorry

theorem cutoff_partition_polynomial (z:ℝ) (hz:0<z) :
    Tendsto (fun x:ℕ=>Real.log ((cutoffPolynomial x).sum (fun k a=>(a:ℝ)*z^k))/(x:ℝ))
      atTop (𝓝 ((1-Real.log 2)*Real.log (1+z))) := by
  sorry

theorem cutoff_partition_high (γ:ℝ) (hγ:0<γ) (z:ℝ) (hz:0<z) :
    Tendsto (fun x:ℕ=>Real.log (cutoffFamilyWeight (highCutoffRoster x γ) z)/(x:ℝ))
      atTop (𝓝 ((1-Real.log 2)*Real.log (1+z))) := by
  sorry

theorem cutoff_concentration (z ε:ℝ) (hz:0<z) (he:0<ε) :
    ∃ δ:ℝ,0<δ∧∀ᶠ x:ℕ in atTop,
      cutoffTailProbability (cutoffRoster x) z ((cutoffRoster x).filter (fun S=>|(S.card:ℝ)/(x:ℝ)-(1-Real.log 2)*z/(1+z)| > ε))≤
        2*Real.exp (-δ*(x:ℝ)) := by
  sorry

theorem cutoff_concentration_high (γ:ℝ) (hγ:0<γ) (z ε:ℝ) (hz:0<z) (he:0<ε) :
    ∃ δ:ℝ,0<δ∧∀ᶠ x:ℕ in atTop,
      cutoffTailProbability (highCutoffRoster x γ) z ((highCutoffRoster x γ).filter (fun S=>|(S.card:ℝ)/(x:ℝ)-(1-Real.log 2)*z/(1+z)| > ε))≤
        2*Real.exp (-δ*(x:ℝ)) := by
  sorry

theorem cutoff_variable_size_count :
    Tendsto (fun x:ℕ=>Real.log ((cutoffRoster x).card:ℝ)/((x:ℝ)*Real.log 2)) atTop
      (𝓝 (1-Real.log 2)) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/OfficialPartIII.lean

namespace Erdos1189

open Filter Asymptotics

theorem official_sharp_reciprocal :
    maxReciprocalSum ~[atTop] (fun k : ℕ => (3/2-Real.log 2)*Real.log (k:ℝ)) := by
  sorry

theorem erdos_1189.parts.iii :
    maxReciprocalSum =Θ[atTop] erdos_1189.parts.iii.answer := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PrizeConclusion.lean

namespace Erdos1189

open Filter Asymptotics

open scoped Topology BigOperators

theorem enumeratedI_log_equivalent :
    (fun k : ℕ => Real.log (enumeratedI k:ℝ)) ~[atTop]
      (fun k : ℕ => (4*Real.sqrt areaTau/3)*(k:ℝ)^(3/2:ℝ)/Real.sqrt (Real.log (k:ℝ))) := by
  sorry

theorem erdos_1189 :

    ((fun k : ℕ => Real.log (irreducibleCount k:ℝ))
      ~[atTop] erdos_1189.parts.i.answer) ∧
    (∀ k : ℕ, (∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card=k) →
      IsLeast (largestModulus k) (erdos_1189.parts.ii.answer k).1 ∧
      IsGreatest (largestModulus k) (erdos_1189.parts.ii.answer k).2) ∧
    (maxReciprocalSum =Θ[atTop] erdos_1189.parts.iii.answer) ∧
    ({n : ℕ | IsIrreducibleCoveringSet (n.divisors.filter (1 < ·))}.Infinite) ∧
    (maxReciprocalSum ~[atTop] (fun k : ℕ => (3/2-Real.log 2)*Real.log (k:ℝ))) ∧

    (∀ k : ℕ, ∀ S : Finset ℕ,
      S ∈ irreducibleRoster k ↔ Irreducible S ∧ S.card = k) ∧
    (∀ V : Finset ℕ, ValidModuli V → ∀ S : Finset ℕ,
      S ∈ recurrenceModuli V ↔ S ⊆ V ∧ Irreducible S) ∧
    (∀ V : Finset ℕ, ValidModuli V → ∀ S ∈ recurrenceModuli V,
      ∃ a : ℕ → ℤ, Covers S a) ∧
    (∀ k : ℕ,
      enumeratedI k = (∑ e ∈ (qPolynomial k).support, qPolynomial k e) ∧
      enumeratedm k = minOrZero ((qPolynomial k).support.image Prod.fst) ∧
      enumeratedM k = maxOrZero ((qPolynomial k).support.image Prod.fst) ∧
      enumeratedR k = maxOrZero ((qPolynomial k).support.image Prod.snd)) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k : ℕ in atTop,
      |Real.log (enumeratedI k : ℝ) - primeArea (k : ℝ)| ≤
        C * (k : ℝ) * Real.log (k : ℝ)) ∧
    (primeArea ~[atTop]
      (fun s : ℝ => (4 * Real.sqrt areaTau / 3) *
        s ^ (3/2 : ℝ) / Real.sqrt (Real.log s))) ∧
    ((fun k : ℕ => Real.log (enumeratedI k : ℝ)) ~[atTop]
      (fun k : ℕ => (4 * Real.sqrt areaTau / 3) *
        (k : ℝ) ^ (3/2 : ℝ) / Real.sqrt (Real.log (k : ℝ)))) ∧

    (∀ S : Finset ℕ, Coverable S → 5 ≤ S.card) ∧
    (∀ k : ℕ, 5 ≤ k → enumeratedM k = 3 * 2^(k-3)) ∧
    (∀ k : ℕ, 5 ≤ k →
      ((maximumSets k).card : ℤ) = 2^(k-3) - (k : ℤ) + 2) ∧
    (∀ k : ℕ, 5 ≤ k → ∀ S : Finset ℕ, S ∈ maximumSets k ↔
      Irreducible S ∧ S.card = k ∧ modulusMaximum S = enumeratedM k) ∧
    ((fun k : ℕ => (enumeratedm k : ℝ)) ~[atTop]
      (fun k : ℕ => (k : ℝ) / (1 - Real.log 2))) ∧

    Set.Infinite {N : ℕ | Irreducible (nontrivialDivisors N)} ∧

    ((fun k : ℕ => (enumeratedR k : ℝ)) ~[atTop]
      (fun k : ℕ => (3/2 - Real.log 2) * Real.log (k : ℝ))) ∧

    (∀ k : ℕ, 5 ≤ k →
      (∃ S, Irreducible S ∧ S.card = k ∧
        modulusMaximum S = enumeratedm k) ∧
      (∀ S, Irreducible S → S.card = k →
        enumeratedm k ≤ modulusMaximum S) ∧
      (∃ S, Irreducible S ∧ S.card = k ∧
        modulusMaximum S = enumeratedM k) ∧
      (∀ S, Irreducible S → S.card = k →
        modulusMaximum S ≤ enumeratedM k) ∧
      (∃ S, Irreducible S ∧ S.card = k ∧
        reciprocalWeight S = enumeratedR k) ∧
      (∀ S, Irreducible S → S.card = k →
        reciprocalWeight S ≤ enumeratedR k)) ∧

    ((fun x : ℕ => (enumeratedCutoffR x : ℝ)) ~[atTop]
      (fun x : ℕ => (3/2 - Real.log 2) * Real.log (x : ℝ))) ∧
    (∀ ε : ℝ, 0 < ε → ε < (1 - Real.log 2)/2 →
      ∀ᶠ x : ℕ in atTop, ∀ k : ℕ,
        ε * (x : ℝ) ≤ (k : ℝ) →
        (k : ℝ) ≤ (1 - Real.log 2 - ε) * (x : ℝ) →
        ∃ S : Finset ℕ, Irreducible S ∧ S.card = k ∧
          modulusMaximum S ≤ x ∧
          (3/2 - Real.log 2 - ε) * Real.log (x : ℝ) ≤
            (reciprocalWeight S : ℝ)) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ManuscriptSupply.lean

namespace Erdos1189

open Filter

open scoped Topology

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
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/JointMainWitness.lean

namespace Erdos1189

open Filter Finset

open scoped Topology

theorem simultaneous_main_witness :
    ∃ S:ℕ→Finset ℕ,
      (∀ᶠ k:ℕ in atTop,Irreducible (S k)∧(S k).card=k) ∧
      Tendsto (fun k:ℕ=>(modulusMaximum (S k):ℝ)/(k:ℝ)) atTop (𝓝 (1/(1-Real.log 2))) ∧
      Tendsto (fun k:ℕ=>(reciprocalWeight (S k):ℝ)/Real.log (k:ℝ)) atTop (𝓝 (3/2-Real.log 2)) := by
  sorry

end Erdos1189

end

module
public import Challenge.FiniteTools

@[expose] public section

section

-- Statement dependency source: Erdos1189/SmallBinUniquePrime.lean

namespace Erdos1189

open scoped BigOperators Classical

theorem small_bin_sample_unique_prime {W Q:Type*} [Fintype W] [DecidableEq W]
    [Fintype Q] [DecidableEq Q] {P:Q → ℕ} (S:∀ q:Q,W → Finset (Fin (P q)))
    (h n:ℕ) (hh:0<h) (hn:0<n) (hQ:Fintype.card Q=n)
    (hP:∀ q,16*h*n≤P q) (hS:∀ q w,0<(S q w).card)
    (hcase:(∃ w,∀ q,¬(4*h*(S q w).card<P q)) ∨
      ∃ e:W≃Q,∀ w q,(4*h*(S q w).card<P q)↔e w=q) :
    ∃ (T:Finset W) (t:Q → Option (↥T)) (R:∀ q:Q,Finset (Fin (P q))),
      T.Nonempty ∧
      (∀ q w,t q=some w ↔ 4*h*(S q w.val).card<P q) ∧
      (∀ q,t q=none → R q=∅) ∧
      (∀ q w,t q=some w → Fintype.card (↥T)=n ∧
        R q⊆S q w.val ∧ (R q).card=min 2 (S q w.val).card) ∧
      (∀ q w,2*n≤(S q w.val\R q).card ∨ t q=some w) ∧
      (∀ q w,(reservedAlphabet (t q) (R q) (fun u:↥T=>S q u.val) w).Nonempty) ∧
      (∀ w q q',t q=some w → t q'=some w → q=q') := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/GlobalSmallSampleLaw.lean

namespace Erdos1189

open scoped BigOperators Classical

section Sample

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I → Type*}

variable [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]

variable {Code:I → Type*} [∀ a,Fintype (Code a)] [∀ a,DecidableEq (Code a)]

variable (T:∀ a:I,Finset (Code a))

variable (p:∀ a,Q a → ℕ)

variable (small:Finset I)

variable (t:∀ a,Q a → Option (↥(T a)))

variable (R:∀ a q,Finset (Fin (p a q)))

variable (S:∀ a q,Code a → Finset (Fin (p a q)))

noncomputable def globalCodeMass (z:∀ a,↥(T a)) : ℝ :=
  finiteProductMass (fun a (_:↥(T a))=>1/((T a).card:ℝ)) z

omit [∀ a,Fintype (Code a)] [∀ a,DecidableEq (Code a)] in
theorem globalCodeMass_total (hT:∀ a,(T a).Nonempty) :
    ∑ z:∀ a,↥(T a),globalCodeMass T z=1 := by
  sorry

noncomputable def globalSymbolMass (z:∀ a,↥(T a)) (q:Σ a:I,Q a) :
    Fin (p q.1 q.2) → ℝ :=
  if q.1∈small then
    uniformDigitMass (reservedAlphabet (t q.1 q.2) (R q.1 q.2)
      (fun y:↥(T q.1)=>S q.1 q.2 y.val) (z q.1))
  else uniformDigitMass Finset.univ

omit [Fintype I] [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] [∀ a,Fintype (Code a)] in
theorem globalSymbolMass_total (hp:∀ a q,0<p a q)
    (hA:∀ a∈small,∀ q z,
      (reservedAlphabet (t a q) (R a q) (fun y:↥(T a)=>S a q y.val) z).Nonempty)
    (z:∀ a,↥(T a)) (q:Σ a:I,Q a) :
    ∑ v:Fin (p q.1 q.2),globalSymbolMass T p small t R S z q v=1 := by
  sorry

end Sample

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/OfficialDefinitions.lean

namespace Erdos1189

open scoped BigOperators

def IsCoveringSet (M : Finset ℕ) : Prop :=
  (∀ m ∈ M, 1 < m) ∧ ∃ a : ℕ → ℤ, ∀ z : ℤ, ∃ m ∈ M, z ≡ a m [ZMOD m]

def IsIrreducibleCoveringSet (M : Finset ℕ) : Prop :=
  IsCoveringSet M ∧ ∀ N : Finset ℕ, N ⊂ M → ¬ IsCoveringSet N

noncomputable def irreducibleCount (k : ℕ) : ℕ :=
  {M : Finset ℕ | IsIrreducibleCoveringSet M ∧ M.card = k}.ncard

def largestModulus (k : ℕ) : Set ℕ :=
  {n | ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k ∧ IsGreatest (M : Set ℕ) n}

noncomputable def maxReciprocalSum (k : ℕ) : ℝ :=
  sSup {s : ℝ | ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k ∧
    s = ∑ m ∈ M, (m : ℝ)⁻¹}

noncomputable def bbmstTau : ℝ :=
  ∑' t : ℕ, Real.log (((t : ℝ) + 2) / ((t : ℝ) + 1)) ^ 2

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/AreaGreedy.lean

namespace Erdos1189

open Finset

open scoped BigOperators

noncomputable def segmentGain (j:ℕ) : ℝ := Real.log (1+1/(j:ℝ))

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/AreaModel.lean

namespace Erdos1189

open Finset MeasureTheory intervalIntegral

open scoped BigOperators

def AreaSegment := {q:ℕ×ℕ // q.1.Prime ∧ 5≤q.1 ∧ 0<q.2}

noncomputable def areaSegmentCost (q:AreaSegment) : ℝ := (q.val.1:ℝ)-1

noncomputable def areaSegmentGain (q:AreaSegment) : ℝ := segmentGain q.val.2

def areaHeights (s:ℝ) : Set ℝ :=
  {h | ∃ U:Finset AreaSegment,∃ x:AreaSegment→ℝ,
    (∀ q∈U,0≤x q∧x q≤1) ∧
    (∑ q∈U,areaSegmentCost q*x q)≤max s 0 ∧
    h=∑ q∈U,areaSegmentGain q*x q}

noncomputable def areaHeight (s:ℝ) : ℝ := sSup (areaHeights s)

noncomputable def primeArea (s:ℝ) : ℝ := ∫ u in 0..s,areaHeight u

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/AreaThresholdSums.lean

namespace Erdos1189

open Finset

open scoped BigOperators

noncomputable def areaTau : ℝ := ∑' n:ℕ,(segmentGain (n+1))^2

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/OfficialAnswers.lean

namespace Erdos1189

open Filter Asymptotics

open scoped BigOperators Topology

theorem official_tau_eq : bbmstTau=areaTau := by
  sorry

noncomputable def erdos_1189.parts.i.answer : ℕ → ℝ :=
  fun k => (4*Real.sqrt bbmstTau/3) * (k:ℝ)^(3/2:ℝ) / Real.sqrt (Real.log (k:ℝ))

noncomputable def erdos_1189.parts.ii.answer : ℕ → ℕ × ℕ :=
  fun k => (enumeratedm k,3*2^(k-3))

theorem erdos_1189.parts.ii (k : ℕ)
    (hk : ∃ M : Finset ℕ, IsIrreducibleCoveringSet M ∧ M.card = k) :
    IsLeast (largestModulus k) (erdos_1189.parts.ii.answer k).1 ∧
      IsGreatest (largestModulus k) (erdos_1189.parts.ii.answer k).2 := by
  sorry

noncomputable def erdos_1189.parts.iii.answer : ℕ → ℝ :=
  fun k => Real.log (k:ℝ)

theorem erdos_1189.parts.iv :
    {n : ℕ | IsIrreducibleCoveringSet (n.divisors.filter (1 < ·))}.Infinite := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/CutoffReciprocalSpec.lean

namespace Erdos1189

theorem cutoffRoster_nonempty (x : ℕ) (hx : 12≤x) :
    (cutoffRoster x).Nonempty := by
  sorry

theorem enumeratedCutoffR_spec (x : ℕ) (hx : 12≤x) :
    (∃ S, Irreducible S ∧ modulusMaximum S≤x ∧ reciprocalWeight S=enumeratedCutoffR x) ∧
    ∀ S, Irreducible S → modulusMaximum S≤x → reciprocalWeight S≤enumeratedCutoffR x := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/FinitePacking.lean

open scoped BigOperators

namespace Erdos1189

variable {ι : Type*} [DecidableEq ι]

def packWeight (w : ι→ℝ) (A : Finset ι) : ℝ := ∑ i∈A,w i

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PackedModuliCount.lean

open scoped BigOperators

namespace Erdos1189

def areaDigitWeight (N : ℕ) (i : Digit N) : ℝ :=
  if 5≤digitAlphabet N i then (digitAlphabet N i:ℝ)-2 else 0

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PackingLemma.lean

open scoped BigOperators

namespace Erdos1189

def shortModuli (N : ℕ) (U V : Finset (Digit N)) (L : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter fun n=>n∣N ∧ (U∩modulusSupport N n).Nonempty ∧
    (U∩modulusSupport N n).card≤L ∧ U∩modulusSupport N n⊆V

theorem pack_lemma_moduli (N k : ℕ) (hN : N≠0) (hk : 1≤k)
    (hDcard : Fintype.card (Digit N)≤k) (hP : ∀ p∈N.primeFactors,p≤k)
    (U V : Finset (Digit N)) (hV : V⊆U) (hVne : V.Nonempty)
    (hUlarge : ∀ i∈U,5≤digitAlphabet N i) (L : ℕ) (hL : 0<L)
    (hShort : (shortModuli N U V L).Nonempty)
    (t : ℝ) (ht : 0<t) (ht1 : t≤1) :
    Real.log ((shortModuli N U V L).card:ℝ) ≤
      areaHeight (packWeight (areaDigitWeight N) (Finset.univ\U)+t*packWeight (areaDigitWeight N) V) +
      1+Real.log (k:ℝ)+2*Real.log ((k:ℝ)+1)+(L:ℝ)*Real.log (4*Real.exp 1/t) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/TightPrimeExchange.lean

namespace Erdos1189

open Finset

def fullPrimeDigitWeight (p : ℕ) : ℚ := harmonic (p-1)/((p:ℚ)-1)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/DivisorRelaxationFinite.lean

namespace Erdos1189

noncomputable def firstDivisors (N k : ℕ) : Finset ℕ :=
  if h:k≤(nontrivialDivisors N).card then firstElements (nontrivialDivisors N) k h else ∅

def relaxedPeriods (k : ℕ) : Finset ℕ :=
  (Finset.range (2^(k-1)+1)).filter (fun N=>N≠0 ∧ primePowerCost N=k-1 ∧ k≤(nontrivialDivisors N).card)

noncomputable def relaxedWeights (k : ℕ) : Finset ℚ :=
  (relaxedPeriods k).image (fun N=>reciprocalWeight (firstDivisors N k))

noncomputable def relaxedDivisorValue (k : ℕ) : ℚ :=
  if h:(relaxedWeights k).Nonempty then (relaxedWeights k).max' h else 0

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/TightCutoffLoss.lean

namespace Erdos1189

open Finset Filter

open scoped Topology

noncomputable def fullPrimeSum (x:ℝ):ℝ:=∑ p∈Nat.primesLE ⌊x⌋₊,(fullPrimeDigitWeight p:ℝ)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ReciprocalExtrema.lean

namespace Erdos1189

noncomputable def tightRoster (k : ℕ) : Finset (Finset ℕ) :=
  (irreducibleRoster k).filter (fun S=>primePowerCost (commonPeriod S)=k-1)

noncomputable def enumeratedTightR (k : ℕ) : ℚ := maxOrZero ((tightRoster k).image reciprocalWeight)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/CutoffScaledCost.lean

namespace Erdos1189

open Filter Asymptotics

open scoped Topology

noncomputable def reciprocalScale (k : ℝ) : ℝ := Real.sqrt (k*Real.log k)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/TightFirstFormula.lean

namespace Erdos1189

open Filter

open scoped Topology

theorem tight_reciprocal_first_formula :
    Tendsto (fun k:ℕ=>(enumeratedTightR k:ℝ)-fullPrimeSum (reciprocalScale (k:ℝ))) atTop (𝓝 0) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/TightSecondFormula.lean

namespace Erdos1189

open Filter Finset

open scoped Topology

theorem tight_reciprocal_second_formula : ∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,
    |(enumeratedTightR k:ℝ)-(Real.log (k:ℝ)/2+
      (1/2+Real.eulerMascheroniConstant)*Real.log (Real.log (k:ℝ)))|≤C := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PatternSupportIdentity.lean

namespace Erdos1189

variable {I:Type*} [DecidableEq I] {Q:I→Type*}
  [∀ a,DecidableEq (Q a)] {b h:ℕ} {large:Fin b ↪ I} {u:I→ℕ} {x:ℕ}

abbrev ConstructionPatternKey (Q:I→Type*) :=
  Σ A:ConstructionType large u x,ConstructionTuple Q A

def patternKeySupport (k:ConstructionPatternKey (large:=large) (u:=u) (x:=x) Q) :
    Finset (ConstructionCoordinate I Q h b) :=
  k.1.val.attach.image (fun a=>.prime a.val (k.2 a))

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ConstructionSupportKeys.lean

namespace Erdos1189

variable {I:Type*} [DecidableEq I] {Q:I→Type*}
  [∀ a,DecidableEq (Q a)] {b h:ℕ} {large:Fin b ↪ I} {u:I→ℕ} {x:ℕ}

inductive ConstructionSupportKey {I:Type*} [DecidableEq I] (Q:I→Type*)
    {b:ℕ} (large:Fin b ↪ I) (u:I→ℕ) (x h:ℕ) where
  | pattern (A:ConstructionType large u x) (f:ConstructionTuple Q A)
  | root
  | code (a:I) (v:Fin h)
  | rootSwitch (i:Fin b)
  | codePrime (a:I) (q:Q a) (v:Fin h)
  | switchPrime (i:Fin b) (j:{j:Fin b // j ≤ i}) (q:Q (large j.val))

def constructionKeySupport :
    ConstructionSupportKey Q large u x h→Finset (ConstructionCoordinate I Q h b)
  | .pattern A f=>patternKeySupport ⟨A,f⟩
  | .root=>{.root}
  | .code a v=>{.code a v}
  | .rootSwitch i=>{.root,.switch i}
  | .codePrime a q v=>{.code a v,.prime a q}
  | .switchPrime i j q=>{.switch i,.prime (large j.val) q}

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ChosenAuxLevels.lean

namespace Erdos1189

open scoped BigOperators

def chosenAuxLevels (Y b:ℕ) (A:Finset ℕ) (p:ℕ) : ℕ :=
  if p∈Nat.primesLE Y then
    (basePeriod Y).factorization p+(if p=2 then b else if p∈A then 1 else 0)
  else 1

noncomputable def requiredRootMultipliers (Y:ℕ) (O:Finset ℕ) (E:ℕ→ℕ) : Finset ℕ :=
  ((Nat.primesLE Y).image (fun p=>p^E p))∪
    (if h:O.Nonempty then {O.max' h} else ∅)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/OptionalBandCost.lean

namespace Erdos1189

open scoped BigOperators Topology

open Filter

noncomputable def optionalBand (u:ℝ) : Finset ℕ := primeListInterval (u/2) u

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/OddPrimeExtras.lean

namespace Erdos1189

open scoped BigOperators

open Filter

def oddPrimeExtras (Y:ℕ) : Finset ℕ := (Nat.primesLE Y).erase 2

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ReservedBandScales.lean

namespace Erdos1189

open Filter

noncomputable def finalBandEndpoint (x:ℝ) : ℝ := Real.sqrt (x/Real.log x)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ReservedBandChain.lean

namespace Erdos1189

open Filter

def ValidReservedChain : ℝ→List ℝ→Prop
  | a,[]=>1/4<a ∧ a<1/2
  | a,d::ds=>a<d ∧ d<2*a ∧ ValidReservedChain d ds

noncomputable def reservedPrimeLabels (x:ℝ) : List ℝ→List ℕ
  | []=>(optionalBand (finalBandEndpoint x)).sort
  | d::ds=>(optionalBand (x^d)).sort++reservedPrimeLabels x ds

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ConstructionMultiplierSets.lean

namespace Erdos1189

open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

def actualPatternMultipliers (Y H:ℕ) (A:ConstructionType large u x) : Finset ℕ :=
  boundedBaseDivisors Y (min H (x/(∏ a∈A.val,u a)))

noncomputable def mandatoryPatternMultipliers (Y H:ℕ) (A:ConstructionType large u x) : Finset ℕ :=
  (actualPatternMultipliers Y H A).filter (fun d=>d=1 ∨
    (d:ℝ)≤(x:ℝ)/((∏ a∈A.val,(u a:ℝ))*Real.log (x:ℝ)))

variable (w:ConstructionType large u x→ℕ) (root:ℕ)
  (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ)
  (c:∀a,Q a→Fin h→ℕ) (W:Fin b→ℕ)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ActualPatternTrace.lean

namespace Erdos1189

open scoped BigOperators

variable {I:Type*} [Fintype I] [DecidableEq I]
  {b:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

noncomputable def actualMandatoryCount (Y H:ℕ) (A:ConstructionType large u x) : ℕ :=
  (mandatoryPatternMultipliers Y H A).card

def actualFullCount (Y H:ℕ) (A:ConstructionType large u x) : ℕ :=
  (actualPatternMultipliers Y H A).card

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PhysicalGapAdjustment.lean

namespace Erdos1189

open Filter

open scoped BigOperators Topology

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] {b h:ℕ}
  {large:Fin b↪I} {u:I→ℕ}

theorem physical_gap_adjustment (δ:ℝ) (forbidden:Finset ℝ)
    (hδ:0<δ) (hδ':δ<1/4) :
    ∃ L:List ℝ,ValidReservedChain δ L ∧ (∀ d∈L,d∉forbidden) ∧
    ∀ᶠ z:ℝ in atTop,
      let Y:=⌊z^δ⌋₊
      let X:=⌊z^(1/2:ℝ)⌋₊
      let x:=⌊z⌋₊
      let reserved:=(reservedPrimeLabels z L).toFinset
      ∀ (H V:ℕ) (C:Finset ℕ) (p:ConstructionCoordinate I Q h b→ℕ)
        (w:ConstructionType large u x→ℕ) (root:ℕ)
        (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ)
        (c:∀a,Q a→Fin h→ℕ) (W:Fin b→ℕ),
        (∀ p∈C,p.Prime)→Disjoint (Nat.primesLE Y∪reserved) C→
        Function.Injective p→(∀ i,p i∈C)→
        RowIrreducible p constructionRowSupport
          (Finset.univ:Finset (ConstructionRow w root s t l D c W))→
        H≤X→V≤X→
        (∀ A,actualMandatoryCount Y H A≤w A ∧ w A≤actualFullCount Y H A)→
        (Y+1≤root-b ∧ root-b≤(boundedBaseDivisors Y X).card)→
        (∀ a v,s a v-l a≤(boundedBaseDivisors Y X).card)→
        (∀ i,t i-1≤(boundedBaseDivisors Y X).card)→
        (∀ a q v,c a q v≤(boundedBaseDivisors Y X).card)→
        D≤(boundedBaseDivisors Y V).card→
        (∀ a,0<u a)→(∀ a q,p (.prime a q)≤u a)→
        p .root≤X→(∀ a v,p (.code a v)≤X)→
        (∀ i,p .root*p (.switch i)≤X)→
        (∀ a q v,p (.code a v)*p (.prime a q)≤X)→
        (∀ i j:Fin b,∀ q:Q (large j),p (.switch i)*p (.prime (large j) q)*V≤x)→
        ∀ gap:ℕ,(gap:ℝ)≤z/(8*(Real.log z)^2)→
        ∃ U:Finset ℕ,Irreducible U ∧ (∀ n∈U,n≤x) ∧
          U.card=Fintype.card (ConstructionRow w root s t l D c W)+
            primePowerCost (basePeriod Y)+gap ∧
          (∀ (A:ConstructionType large u x) (f:ConstructionTuple Q A) d,
            d∈mandatoryPatternMultipliers Y H A→
            (∏ i∈constructionKeySupport (h:=h) (.pattern A f),p i)*d∈U) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/SlackAnalytic.lean

namespace Erdos1189

open Filter Finset

open scoped Topology

theorem slack_reciprocal_uniform :
    ∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,∀ S:Finset ℕ,Irreducible S→S.card=k→
      (reciprocalWeight S:ℝ)≤Real.log (k:ℝ)/2+(1-Real.log 2)*
        Real.log ((k-primePowerCost (commonPeriod S):ℕ):ℝ)+C*Real.log (Real.log (k:ℝ)) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ReciprocalSlackLimits.lean

namespace Erdos1189

open Filter

open scoped Topology

theorem slack_near_maximum (S:ℕ→Finset ℕ)
    (hS:∀ᶠ k in atTop,Irreducible (S k)∧(S k).card=k)
    (hW:Tendsto (fun k:ℕ=>(reciprocalWeight (S k):ℝ)/Real.log (k:ℝ)) atTop (𝓝 (3/2-Real.log 2))) :
    Tendsto (fun k:ℕ=>Real.log ((k-primePowerCost (commonPeriod (S k)):ℕ):ℝ)/Real.log (k:ℝ)) atTop (𝓝 1) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/AreaCountLower.lean

namespace Erdos1189

open Filter

open scoped Topology

theorem area_count_error :
    ∃ C:ℝ,0≤C∧∀ᶠ k:ℕ in atTop,
      |Real.log (enumeratedI k:ℝ)-primeArea (k:ℝ)|≤C*(k:ℝ)*Real.log (k:ℝ) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PrimeAreaAsymptotic.lean

namespace Erdos1189

open Filter MeasureTheory intervalIntegral Asymptotics

open scoped Topology

theorem primeArea_asymptotic :
    primeArea ~[atTop] (fun s:ℝ=>(4*Real.sqrt areaTau/3)*s^(3/2:ℝ)/Real.sqrt (Real.log s)) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/OfficialPartI.lean

namespace Erdos1189

open Filter Asymptotics

theorem erdos_1189.parts.i :
    (fun k : ℕ ↦ Real.log (irreducibleCount k : ℝ)) ~[atTop] erdos_1189.parts.i.answer := by
  sorry

end Erdos1189

end

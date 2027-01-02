module
public import Challenge.Enumeration

@[expose] public section

section

-- Statement dependency source: Erdos1189/IntegerPolynomial.lean

namespace Erdos1189

theorem irreducibleRoster_nonempty (k : ℕ) (hk : 5≤k) : (irreducibleRoster k).Nonempty := by
  sorry

theorem enumeratedm_spec (k : ℕ) (hk : 5≤k) :
    (∃ S, Irreducible S ∧ S.card=k ∧ modulusMaximum S=enumeratedm k) ∧
    ∀ S, Irreducible S → S.card=k → enumeratedm k≤modulusMaximum S := by
  sorry

theorem enumeratedM_spec (k : ℕ) (hk : 5≤k) :
    (∃ S, Irreducible S ∧ S.card=k ∧ modulusMaximum S=enumeratedM k) ∧
    ∀ S, Irreducible S → S.card=k → modulusMaximum S≤enumeratedM k := by
  sorry

theorem enumeratedR_spec (k : ℕ) (hk : 5≤k) :
    (∃ S, Irreducible S ∧ S.card=k ∧ reciprocalWeight S=enumeratedR k) ∧
    ∀ S, Irreducible S → S.card=k → reciprocalWeight S≤enumeratedR k := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/MaximumCount.lean

namespace Erdos1189

theorem classification_unique (p a : ℕ) (hp : p.Prime) (hp3 : 3≤p)
    (S : Finset ℕ) (hS : ValidModuli S) (hd :∀ n∈S,n∣heightModulus p true a)
    (htop : heightModulus p true a∈S) (hcard : S.card=a+p) :
    Irreducible S ↔ ∃! B : Finset ℕ,
      B⊆Finset.range a ∧ p-1≤B.card ∧ S=equalityModuli p a B := by
  sorry

def equalityHeights (a : ℕ) : Finset (Finset ℕ) :=
  (Finset.range a).powerset.filter fun B=>2≤B.card

def maximumSets (k : ℕ) : Finset (Finset ℕ) :=
  (equalityHeights (k-3)).image (equalityModuli 3 (k-3))

theorem maximumSets_card (k : ℕ) (hk : 5≤k) :
    (maximumSets k).card=2^(k-3)-(k-2) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/MaximumConclusion.lean

namespace Erdos1189

theorem maximum_theorem (k : ℕ) (hk : 5≤k) :
    (∀ S : Finset ℕ, Coverable S → 5≤S.card) ∧
    enumeratedM k=3*2^(k-3) ∧
    ((maximumSets k).card : ℤ)=2^(k-3)-(k:ℤ)+2 ∧
    (∀ S : Finset ℕ,S∈maximumSets k ↔ Irreducible S ∧ S.card=k ∧ modulusMaximum S=enumeratedM k) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/InfiniteDivisorFamilies.lean

namespace Erdos1189

def nontrivialDivisors (N : ℕ) : Finset ℕ :=
  (Finset.Icc 2 N).filter fun n=>n∣N

theorem infinite_irreducible_divisor_family :
    Set.Infinite {N : ℕ | Irreducible (nontrivialDivisors N)} := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/AvailableCount.lean

namespace Erdos1189

open Finset

open scoped BigOperators

def availableModuli (X : ℕ) : Finset ℕ :=
  (Icc 2 X).filter (fun n => ∀ p ∈ n.primeFactors, p*p ≤ X)

noncomputable def reciprocalMass (S : Finset ℕ) : ℝ :=
  ∑ n ∈ S, (1:ℝ)/(n:ℝ)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/AvailableCardError.lean

namespace Erdos1189

open Finset

open scoped BigOperators

theorem availableModuli_card_error :
    ∃ C:ℝ,0≤C ∧ ∀ X:ℕ,4≤X→
      |((availableModuli X).card:ℝ)-(1-Real.log 2)*(X:ℝ)|≤C*(X:ℝ)/Real.log (X:ℝ) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/AvailableMassError.lean

namespace Erdos1189

open Finset

open scoped BigOperators

theorem availableModuli_mass_error :
    ∃ C:ℝ,0≤C∧∀ X:ℕ,4≤X→
      |reciprocalMass (availableModuli X)-(3/2-Real.log 2)*Real.log (X:ℝ)|≤C := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PrimeInterval.lean

namespace Erdos1189

open Finset

open scoped BigOperators

noncomputable def primeListInterval (a b:ℝ) : Finset ℕ :=
  Nat.primesLE ⌊b⌋₊ \ Nat.primesLE ⌊a⌋₊

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/MaximumReciprocalUpper.lean

namespace Erdos1189

theorem enumeratedR_upper :
    ∃ C:ℝ,0≤C∧∀ k:ℕ,4≤k→1≤Real.log (k:ℝ)→
      (enumeratedR k:ℝ)≤(3/2-Real.log 2)*Real.log (k:ℝ)+
        C*(1+Real.log (Real.log (k:ℝ))) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/CutoffPolynomialCore.lean

namespace Erdos1189

def cutoffUniverse (x : ℕ) : Finset ℕ := Finset.Icc 2 x

noncomputable def cutoffRoster (x : ℕ) : Finset (Finset ℕ) :=
  recurrenceModuli (cutoffUniverse x)

noncomputable def cutoffPolynomial (x : ℕ) : ℕ→₀ℕ :=
  ∑ S∈cutoffRoster x,Finsupp.single S.card 1

noncomputable def enumeratedCutoffR (x : ℕ) : ℚ :=
  maxOrZero ((cutoffRoster x).image reciprocalWeight)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/CutoffPolynomial.lean

namespace Erdos1189

theorem cutoffPolynomial_at_max (k : ℕ) (hk : 5≤k) :
    enumeratedI k=cutoffPolynomial (enumeratedM k) k := by
  sorry

theorem cutoffPolynomial_missing_count (k : ℕ) (hk : 5≤k) :
    ((Finset.range (enumeratedM k)).filter fun x=>cutoffPolynomial x k=0).card=enumeratedm k := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/TwoSurvivors.lean

namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

def twoDigitCost (p : ι→ℕ) (U : Finset ι) : ℕ := ∑ i∈U, (p i-2)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ShortTraceGroups.lean

namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

def shortContainedRows (support : ρ→Finset ι) (R : Finset ρ) (U V : Finset ι) (L : ℕ) : Finset ρ :=
  R.filter fun r => (U∩support r).Nonempty ∧ (U∩support r).card≤L ∧ U∩support r⊆V

theorem short_trace_group_cutoff (p : ι→ℕ) (hp : ∀ i,2≤p i)
    (support : ρ→Finset ι) (R : Finset ρ) (hI : RowIrreducible p support R)
    (U : Finset ι) (hU : U.Nonempty) (hused : U⊆usedDigits support R) :
    ∃ V : Finset ι,V.Nonempty ∧ V⊆U ∧ twoDigitCost p V <
      (shortContainedRows support R U V (Nat.clog 2 (2*R.card))).card := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/IntegerShortGroup.lean

namespace Erdos1189

theorem short_trace_group_integer (S : Finset ℕ) (hI : Irreducible S)
    (U : Finset (Digit (commonPeriod S))) (hU : U.Nonempty) :
    ∃ V : Finset (Digit (commonPeriod S)), V.Nonempty ∧ V⊆U ∧
      twoDigitCost (digitAlphabet (commonPeriod S)) V <
        (shortContainedRows (modulusSupport (commonPeriod S)) S U V (Nat.clog 2 (2*S.card))).card := by
  sorry

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

theorem short_trace_record (p : ι→ℕ) (hp : ∀ i,2≤p i)
    (support : ρ→Finset ι) (R : Finset ρ) (hI : RowIrreducible p support R)
    (U : Finset ι) (hU : U.Nonempty) (hused : U⊆usedDigits support R) :
    ∃ V : Finset ι, ∃ J : Finset ρ,
      V.Nonempty ∧ V⊆U ∧ U\V⊂U ∧
      twoDigitCost p V < (shortContainedRows support R U V (Nat.clog 2 (2*R.card))).card ∧
      J⊆shortContainedRows support R U V (Nat.clog 2 (2*R.card)) ∧
      J.card=twoDigitCost p V ∧
      (∀ r∈J,Disjoint (support r) (U\V)) ∧
      twoDigitCost p (U\V)+J.card=twoDigitCost p U := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/DivisorSupply.lean

namespace Erdos1189

open scoped BigOperators

def basePeriod (Y : ℕ) : ℕ := commonPeriod (Finset.Icc 1 Y)

def boundedBaseDivisors (Y X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter (fun n=>n∣basePeriod Y)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/DivisorSupplyEventual.lean

namespace Erdos1189

open scoped BigOperators

open Filter

theorem divisor_supply_eventually (δ:ℝ) (hδ:0<δ) (hδ':δ≤1/4) :
    ∃ c:ℝ,0<c ∧ ∀ᶠ x:ℝ in atTop,
      c*x^(1/2:ℝ) ≤ (boundedBaseDivisors ⌊x^δ⌋₊ ⌊x^(1/2:ℝ)⌋₊).card := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ConstructionRoster.lean

namespace Erdos1189

open scoped BigOperators

def patternLargeBins {I:Type*} [DecidableEq I] {b:ℕ}
    (large:Fin b ↪ I) (A:Finset I) : Finset (Fin b) :=
  Finset.univ.filter (fun j=>large j∈A)

abbrev ConstructionType {I:Type*} [DecidableEq I] {b:ℕ}
    (large:Fin b ↪ I) (u:I → ℕ) (x:ℕ) :=
  {A:Finset I // (patternLargeBins large A).Nonempty ∧ (∏ a∈A,u a)≤x}

def constructionLast {I:Type*} [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ} (A:ConstructionType large u x) : Fin b :=
  (patternLargeBins large A.val).max' A.property.1

abbrev ConstructionTuple {I:Type*} [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (Q:I → Type*) (A:ConstructionType large u x) :=
  ∀ a:↥A.val,Q a.val

abbrev ConstructionPattern {I:Type*} [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (Q:I → Type*) (w:ConstructionType large u x → ℕ) :=
  Σ A:ConstructionType large u x,ConstructionTuple Q A × Fin (w A)

inductive ConstructionCoordinate (I:Type u) (Q:I → Type v) (h b:ℕ)
  | root
  | code (a:I) (v:Fin h)
  | switch (j:Fin b)
  | prime (a:I) (q:Q a)

def constructionCoordinateEquiv {I:Type*} {Q:I → Type*} {h b:ℕ} :
    ConstructionCoordinate I Q h b ≃ Unit ⊕ (I × Fin h) ⊕ Fin b ⊕ (Σ a:I,Q a) where
  toFun
    | .root=>.inl ()
    | .code a v=>.inr (.inl (a,v))
    | .switch j=>.inr (.inr (.inl j))
    | .prime a q=>.inr (.inr (.inr ⟨a,q⟩))
  invFun
    | .inl _=>.root
    | .inr (.inl (a,v))=>.code a v
    | .inr (.inr (.inl j))=>.switch j
    | .inr (.inr (.inr ⟨a,q⟩))=>.prime a q
  left_inv := by intro c;cases c <;> rfl
  right_inv := by
    intro c
    rcases c with c|c
    · cases c; rfl
    · rcases c with c|c
      · rcases c with ⟨a,v⟩; rfl
      · rcases c with j|c
        · rfl
        · rcases c with ⟨a,q⟩; rfl

instance {I:Type*} [DecidableEq I] {Q:I → Type*} [∀ a,DecidableEq (Q a)] {h b:ℕ} :
    DecidableEq (ConstructionCoordinate I Q h b) := fun c c' =>
  decidable_of_iff (constructionCoordinateEquiv c=constructionCoordinateEquiv c')
    ⟨fun e=>constructionCoordinateEquiv.injective e,congrArg constructionCoordinateEquiv⟩

instance {I:Type*} [Fintype I] {Q:I → Type*} [∀ a,Fintype (Q a)] {h b:ℕ} :
    Fintype (ConstructionCoordinate I Q h b) :=
  Fintype.ofEquiv _ constructionCoordinateEquiv.symm

def constructionAlphabet {I:Type*} {Q:I → Type*} {h b:ℕ}
    (root:ℕ) (s:I → Fin h → ℕ) (t:Fin b → ℕ) (p:∀ a,Q a → ℕ) :
    ConstructionCoordinate I Q h b → ℕ
  | .root=>root
  | .code a v=>s a v
  | .switch j=>t j
  | .prime a q=>p a q

def constructionPatternSupport {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b h:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} (r:ConstructionPattern Q w) :
    Finset (ConstructionCoordinate I Q h b) :=
  r.1.val.attach.image (fun a=>.prime a.val (r.2.1 a))

abbrev ConstructionLabel {I:Type*} [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (j:Fin b) :=
  Σ A:{A:ConstructionType large u x // constructionLast A=j},Fin (w A.val)

noncomputable def constructionWstar {I:Type*} [Fintype I] [DecidableEq I] {b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (j:Fin b) : ℕ :=
  Fintype.card (ConstructionLabel w j)

abbrev ConstructionControl {I:Type*} {Q:I → Type*} {h b:ℕ}
    (large:Fin b ↪ I) (root:ℕ) (s:I → Fin h → ℕ) (t:Fin b → ℕ)
    (l:I → ℕ) (D:ℕ) (c:∀ a,Q a → Fin h → ℕ) (W:Fin b → ℕ) :=
  Fin (root-b) ⊕
  (Σ a:I,Σ v:Fin h,Fin (s a v-l a)) ⊕
  (Σ i:Fin b,Fin (t i-1)) ⊕
  (Σ a:I,Σ q:Q a,Σ v:Fin h,Fin (c a q v)) ⊕
  (Σ i:Fin b,Σ j:{j:Fin b // j ≤ i},Σ _q:Q (large j.val),
    Fin (D-W j.val-(if j.val < i then 1 else 0)))

def constructionControlSupport {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {h b:ℕ}
    {large:Fin b ↪ I} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ} :
    ConstructionControl large root s t l D c W →
      Finset (ConstructionCoordinate I Q h b)
  | .inl _=>{.root}
  | .inr (.inl ⟨a,v,_⟩)=>{.code a v}
  | .inr (.inr (.inl ⟨i,_⟩))=>{.root,.switch i}
  | .inr (.inr (.inr (.inl ⟨a,q,v,_⟩)))=>{.code a v,.prime a q}
  | .inr (.inr (.inr (.inr ⟨i,j,q,_⟩)))=>{.switch i,.prime (large j.val) q}

abbrev ConstructionRow {I:Type*} [DecidableEq I] {Q:I → Type*} {h b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (root:ℕ) (s:I → Fin h → ℕ) (t:Fin b → ℕ)
    (l:I → ℕ) (D:ℕ) (c:∀ a,Q a → Fin h → ℕ) (W:Fin b → ℕ) :=
  ConstructionPattern Q w ⊕ ConstructionControl large root s t l D c W

def constructionRowSupport {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {h b:ℕ}
    {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ} {w:ConstructionType large u x → ℕ}
    {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ} :
    ConstructionRow w root s t l D c W →
      Finset (ConstructionCoordinate I Q h b)
  | .inl r=>constructionPatternSupport r
  | .inr r=>constructionControlSupport r

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/CodeRestriction.lean

namespace Erdos1189

open scoped BigOperators

def codeApplicable {ρ:Type*} [DecidableEq ρ] {h:ℕ} {m:Fin h→ℕ}
    (R:Finset ρ) (B:Fin h→Finset ρ) (a:ρ→∀ v,Fin (m v))
    (w:∀ v,Fin (m v)) (v:Fin h) : Finset ρ :=
  (R∩B v).filter (fun r=>a r v=w v)

def codeExcluded {ρ:Type*} [DecidableEq ρ] {h P:ℕ} {m:Fin h→ℕ}
    (R:Finset ρ) (B:Fin h→Finset ρ) (a:ρ→∀ v,Fin (m v))
    (b:ρ→Fin P) (w:∀ v,Fin (m v)) : Finset (Fin P) :=
  ((Finset.univ : Finset (Fin h)).biUnion (codeApplicable R B a w)).image b

def codeSurvivors {ρ:Type*} [DecidableEq ρ] {h P:ℕ} {m:Fin h→ℕ}
    (R:Finset ρ) (B:Fin h→Finset ρ) (a:ρ→∀ v,Fin (m v))
    (b:ρ→Fin P) (w:∀ v,Fin (m v)) : Finset (Fin P) :=
  Finset.univ \ codeExcluded R B a b w

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/CodeWordCount.lean

namespace Erdos1189

open scoped BigOperators

def unaryCodeSurvivors {ρ:Type*} [DecidableEq ρ] {h:ℕ} {m:Fin h→ℕ}
    (R:Finset ρ) (U:Fin h→Finset ρ) (a:ρ→∀ v,Fin (m v)) (v:Fin h) :
    Finset (Fin (m v)) :=
  Finset.univ \ ((R∩U v).image (fun r=>a r v))

abbrev SurvivingCodeword {ρ:Type*} [DecidableEq ρ] {h:ℕ} {m:Fin h→ℕ}
    (R:Finset ρ) (U:Fin h→Finset ρ) (a:ρ→∀ v,Fin (m v)) :=
  ∀ v:Fin h,↥(unaryCodeSurvivors R U a v)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/SwitchActivation.lean

namespace Erdos1189

def switchApplicable {ρ:Type*} [DecidableEq ρ] {S:ℕ}
    (R B:Finset ρ) (a:ρ→Fin S) (v:Fin S) : Finset ρ :=
  (R∩B).filter (fun r=>a r=v)

def switchExcluded {ρ:Type*} [DecidableEq ρ] {S T:ℕ}
    (R B:Finset ρ) (a:ρ→Fin S) (b:ρ→Fin T) (v:Fin S) : Finset (Fin T) :=
  (switchApplicable R B a v).image b

def switchSurvivors {ρ:Type*} [DecidableEq ρ] {S T:ℕ}
    (R B:Finset ρ) (a:ρ→Fin S) (b:ρ→Fin T) (v:Fin S) : Finset (Fin T) :=
  Finset.univ \ switchExcluded R B a b v

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/SmallReservation.lean

namespace Erdos1189

open scoped BigOperators

noncomputable def uniformDigitMass {A:Type*} [DecidableEq A] (S:Finset A) (x:A) : ℝ :=
  if x∈S then 1/(S.card:ℝ) else 0

def reservedAlphabet {W A:Type*} [DecidableEq W] [DecidableEq A]
    (t:Option W) (R:Finset A) (S:W → Finset A) (w:W) : Finset A :=
  if t=some w then R else S w\R

noncomputable def reservationMarginal {W A:Type*} [Fintype W]
    [DecidableEq W] [DecidableEq A]
    (t:Option W) (R:Finset A) (S:W → Finset A) (x:A) : ℝ :=
  (∑ w:W,uniformDigitMass (reservedAlphabet t R S w) x)/(Fintype.card W:ℝ)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/FiniteProductMass.lean

namespace Erdos1189

open scoped BigOperators

noncomputable def finiteProductMass {I:Type*} [Fintype I]
    {A:I → Type*} (μ:∀ i,A i → ℝ) (w:∀ i,A i) : ℝ :=
  ∏ i,μ i (w i)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ControlBlocks.lean

namespace Erdos1189
open scoped BigOperators
def constructionBlock {R:Type*} {n:ℕ} (e:Fin n ↪ R) : Finset R :=
  Finset.univ.map e

section Blocks
variable {I:Type*} [DecidableEq I] {Q:I → Type*} [∀ a,DecidableEq (Q a)]
variable {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
variable {w:ConstructionType large u x → ℕ} {root:ℕ}
variable {s:I → Fin h → ℕ} {t:Fin b → ℕ} {l:I → ℕ}
variable {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}

local notation "Row" => ConstructionRow w root s t l D c W
local notation "Coord" => ConstructionCoordinate I Q h b

noncomputable def rootBlock : Finset Row := by
  classical
  exact constructionBlock ⟨fun k=>.inr (.inl k),by intro k k' hk;exact Sum.inl.inj (Sum.inr.inj hk)⟩

noncomputable def codeUnaryBlock (a:I) (v:Fin h) : Finset Row := by
  classical
  exact constructionBlock ⟨fun k=>.inr (.inr (.inl ⟨a,v,k⟩)),by
    intro k k' hk
    simp only [Sum.inr.inj_iff,Sum.inl.inj_iff,Sigma.mk.inj_iff,heq_eq_eq,true_and] at hk
    exact hk⟩

noncomputable def rootSwitchBlock (i:Fin b) : Finset Row := by
  classical
  exact constructionBlock ⟨fun k=>.inr (.inr (.inr (.inl ⟨i,k⟩))),by
    intro k k' hk
    simp only [Sum.inr.inj_iff,Sum.inl.inj_iff,Sigma.mk.inj_iff,heq_eq_eq,true_and] at hk
    exact hk⟩

noncomputable def codePrimeBlock (a:I) (q:Q a) (v:Fin h) : Finset Row := by
  classical
  exact constructionBlock ⟨fun k=>.inr (.inr (.inr (.inr (.inl ⟨a,q,v,k⟩)))),by
    intro k k' hk
    simp only [Sum.inr.inj_iff,Sum.inl.inj_iff,Sigma.mk.inj_iff,heq_eq_eq,true_and] at hk
    exact hk⟩


noncomputable def switchPrimeBlock (i:Fin b) (j:{j:Fin b // j ≤ i})
    (q:Q (large j.val)) : Finset Row := by
  classical
  exact constructionBlock ⟨fun k=>.inr (.inr (.inr (.inr (.inr ⟨i,j,q,k⟩)))),by
    intro k k' hk
    simp only [Sum.inr.inj_iff,Sigma.mk.inj_iff,heq_eq_eq,true_and] at hk
    exact hk⟩

end Blocks
end Erdos1189
end

section

-- Statement dependency source: Erdos1189/ControlReassignment.lean

namespace Erdos1189

open scoped BigOperators Classical

section Reassign

variable {I:Type*} [DecidableEq I] {Q:I → Type*} [∀ a,DecidableEq (Q a)]

variable {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}

variable {w:ConstructionType large u x → ℕ} {root:ℕ}

variable {s:I → Fin h → ℕ} {t:Fin b → ℕ} {l:I → ℕ}

variable {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}

local notation "Row" => ConstructionRow w root s t l D c W

local notation "BlockRoot" => rootBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)

local notation "BlockCode" => codeUnaryBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)

local notation "BlockSwitch" => rootSwitchBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)

local notation "BlockPrime" => codePrimeBlock (w:=w) (root:=root) (s:=s) (t:=t) (l:=l) (D:=D) (c:=c) (W:=W)

noncomputable def actualRootSurvivors (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) : Finset (Fin root) :=
  Finset.univ\((R∩BlockRoot).image (fun r=>a r .root))

abbrev ActualBinCodeword (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (A:I) :=
  SurvivingCodeword R (BlockCode A) (fun r v=>a r (.code A v))

noncomputable def actualCodeSurvivors (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (A:I) (q:Q A)
    (z:ActualBinCodeword p R a A) : Finset (Fin (p A q)) :=
  codeSurvivors R (BlockPrime A q) (fun r v=>a r (.code A v))
    (fun r=>a r (.prime A q)) (fun v=>(z v).val)

omit [∀ A,DecidableEq (Q A)] in


theorem actual_bin_bijection [∀ A,Fintype (Q A)]
    (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (A:I)
    (hs:∀ v,l A≤s A v) (hQ:Fintype.card (Q A)=(l A)^h)
    (hc:∀ q:Q A,(∑ v,c A q v)≤p A q)
    (hbig:∀ q:Q A,∀ v,2*p A q<4*h*c A q v) :
    (∃ z:ActualBinCodeword p R a A,∀ q:Q A,¬(4*h*(actualCodeSurvivors p R a A q z).card<p A q)) ∨
    ∃ e:ActualBinCodeword p R a A≃Q A,
      ∀ z q,(4*h*(actualCodeSurvivors p R a A q z).card<p A q)↔e z=q := by
  sorry

noncomputable def actualSwitchSurvivors (p:∀ a,Q a → ℕ) (R:Finset Row)
    (a:Row → Word (constructionAlphabet root s t p)) (i:Fin b) (z:Fin root) :
    Finset (Fin (t i)) :=
  switchSurvivors R (BlockSwitch i) (fun r=>a r .root) (fun r=>a r (.switch i)) z

end Reassign

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/BinCodeRoster.lean

namespace Erdos1189

open scoped Classical BigOperators

theorem actual_bin_allowed_code_roster {I:Type*} [DecidableEq I]
    {Q:I → Type*} [∀ a,Fintype (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (A:I) (hs:∀ v,l A≤s A v) (hl:0<l A)
    (hQ:Fintype.card (Q A)=(l A)^h)
    (hc:∀ q:Q A,(∑ v,c A q v)≤p A q)
    (hbig:∀ q:Q A,∀ v,2*p A q<4*h*c A q v) :
    let Code:=ActualBinCodeword p R a A
    ∃ (T:Finset Code) (selected:↥T → Option (Q A)),
      T.Nonempty ∧
      (∀ z q,4*h*(actualCodeSurvivors p R a A q z.val).card<p A q↔selected z=some q) ∧
      ((T.card=1 ∧ ∀ z,selected z=none) ∨
        ∃ e:↥T≃Q A,∀ z,selected z=some (e z)) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/SmallBinProbability.lean

namespace Erdos1189

open scoped BigOperators Classical

noncomputable def smallBinMass {W Q:Type*} [Fintype W] [DecidableEq W] [Fintype Q]
    {P:Q → ℕ} (t:Q → Option W) (R:∀ q:Q,Finset (Fin (P q)))
    (S:∀ q:Q,W → Finset (Fin (P q))) (z:W × (∀ q:Q,Fin (P q))) : ℝ :=
  (1/(Fintype.card W:ℝ))*finiteProductMass
    (fun q=>uniformDigitMass (reservedAlphabet (t q) (R q) (S q) z.1)) z.2

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ActualSmallBinProbability.lean

namespace Erdos1189

open scoped BigOperators Classical

theorem actual_small_bin_sample {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] [∀ a,Fintype (Q a)]
    {h b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {root:ℕ} {s:I → Fin h → ℕ} {t:Fin b → ℕ}
    {l:I → ℕ} {D:ℕ} {c:∀ a,Q a → Fin h → ℕ} {W:Fin b → ℕ}
    (p:∀ a,Q a → ℕ) (R:Finset (ConstructionRow w root s t l D c W))
    (a:ConstructionRow w root s t l D c W → Word (constructionAlphabet root s t p))
    (A:I) (n:ℕ) (hh:0<h) (hn:0<n)
    (hs:∀ v,l A≤s A v) (hQ:Fintype.card (Q A)=(l A)^h)
    (hnQ:Fintype.card (Q A)=n)
    (hc:∀ q:Q A,(∑ v,c A q v)<p A q)
    (hbig:∀ q:Q A,∀ v,2*p A q<4*h*c A q v)
    (hP:∀ q:Q A,16*h*n≤p A q) :
    let Code:=ActualBinCodeword p R a A
    let S:=fun (q:Q A) (z:Code)=>actualCodeSurvivors p R a A q z
    ∃ (T:Finset Code) (t':Q A → Option (↥T)) (res:∀ q:Q A,Finset (Fin (p A q))),
      T.Nonempty ∧
      (∀ q z,t' q=some z↔4*h*(S q z.val).card<p A q) ∧
      (∀ q,t' q=none → res q=∅) ∧
      (∀ q z,t' q=some z → Fintype.card (↥T)=n ∧
        res q⊆S q z.val ∧ (res q).card=min 2 (S q z.val).card) ∧
      (∀ q z,2*n≤(S q z.val\res q).card ∨ t' q=some z) ∧
      (∀ q z,(reservedAlphabet (t' q) (res q) (fun y:↥T=>S q y.val) z).Nonempty) := by
  sorry

theorem small_bin_sample_probability_bounds {Code Q:Type*}
    [Fintype Code] [DecidableEq Code] [Fintype Q] [DecidableEq Q]
    {P:Q → ℕ} (S:∀ q:Q,Code → Finset (Fin (P q)))
    (T:Finset Code) (t:Q → Option (↥T)) (R:∀ q:Q,Finset (Fin (P q)))
    (n:ℕ) (hn:0<n) (hT:T.Nonempty)
    (hEmpty:∀ q,t q=none → R q=∅)
    (hReserved:∀ q z,t q=some z → Fintype.card (↥T)=n ∧
      R q⊆S q z.val ∧ (R q).card=min 2 (S q z.val).card)
    (hFree:∀ q z,2*n≤(S q z.val\R q).card ∨ t q=some z)
    (hAvail:∀ q z,(reservedAlphabet (t q) (R q) (fun y:↥T=>S q y.val) z).Nonempty) :
    let mass:=smallBinMass t R (fun q (z:↥T)=>S q z.val)
    (∑ z:(↥T) × (∀ q:Q,Fin (P q)),mass z)=1 ∧
    ∀ q (a:Fin (P q)),
      (∑ z:(↥T) × (∀ q:Q,Fin (P q)),if z.2 q=a then mass z else 0)≤1/(n:ℝ) ∧
      (¬((R q).card=1 ∧ a∈R q) →
      (∑ z:(↥T) × (∀ q:Q,Fin (P q)),if z.2 q=a then mass z else 0)≤1/(2*(n:ℝ))) := by
  sorry

end Erdos1189

end

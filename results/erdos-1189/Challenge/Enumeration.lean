/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/- The following statement definitions are from Formal Conjectures,
   FormalConjectures/ErdosProblems/1189.lean, last file commit
   4888f1467af0660082df51a44b7b6254f681ac4f.
   This standalone adaptation uses stock Mathlib imports rather than the
   upstream registration attributes and FormalConjecturesUtil. -/
module

public import Lean.Elab.Tactic.Omega

public import Mathlib.Algebra.BigOperators.Field

public import Mathlib.Algebra.BigOperators.Fin

public import Mathlib.Algebra.BigOperators.Finsupp.Basic

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public import Mathlib.Algebra.BigOperators.Group.List.Defs

public import Mathlib.Algebra.BigOperators.Ring.Finset

public import Mathlib.Algebra.GCDMonoid.Finset

public import Mathlib.Algebra.GCDMonoid.Nat

public import Mathlib.Algebra.Order.BigOperators.Group.Finset

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

public import Mathlib.Algebra.Order.Field.Basic

public import Mathlib.Algebra.Order.Floor.Semifield

public import Mathlib.Algebra.Order.Floor.Semiring

public import Mathlib.Algebra.Ring.Divisibility.Basic

public import Mathlib.Algebra.Ring.GeomSum

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

public import Mathlib.Analysis.Calculus.Deriv.Slope

public import Mathlib.Analysis.Complex.Exponential

public import Mathlib.Analysis.Complex.ExponentialBounds

public import Mathlib.Analysis.Normed.Group.Tannery

public import Mathlib.Analysis.PSeries

public import Mathlib.Analysis.Real.Sqrt

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

public import Mathlib.Analysis.SpecialFunctions.Log.Sum

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public import Mathlib.Analysis.SpecialFunctions.Sqrt

public import Mathlib.Analysis.SpecificLimits.Basic

public import Mathlib.Basic.Real.Basic

public import Mathlib.Combinatorics.Hall.Finite

public import Mathlib.Data.Fin.Tuple.Basic

public import Mathlib.Data.Finset.Card

public import Mathlib.Data.Finset.Image

public import Mathlib.Data.Finset.Interval

public import Mathlib.Data.Finset.Max

public import Mathlib.Data.Finset.Powerset

public import Mathlib.Data.Finset.Sort

public import Mathlib.Data.Finset.Sum

public import Mathlib.Data.Finset.Union

public import Mathlib.Data.Fintype.BigOperators

public import Mathlib.Data.Fintype.Card

public import Mathlib.Data.Fintype.EquivFin

public import Mathlib.Data.Fintype.Fin

public import Mathlib.Data.Fintype.Option

public import Mathlib.Data.Fintype.Pi

public import Mathlib.Data.Fintype.Powerset

public import Mathlib.Data.Fintype.Prod

public import Mathlib.Data.Fintype.Sets

public import Mathlib.Data.Fintype.Sigma

public import Mathlib.Data.Int.Basic

public import Mathlib.Data.Int.ModEq

public import Mathlib.Data.List.Basic

public import Mathlib.Data.List.Nodup

public import Mathlib.Data.List.NodupEquivFin

public import Mathlib.Data.List.OfFn

public import Mathlib.Data.List.Pairwise

public import Mathlib.Data.Nat.Cast.Order.Field

public import Mathlib.Data.Nat.ChineseRemainder

public import Mathlib.Data.Nat.Choose.Basic

public import Mathlib.Data.Nat.Choose.Bounds

public import Mathlib.Data.Nat.Choose.Sum

public import Mathlib.Data.Nat.Factorization.Basic

public import Mathlib.Data.Nat.Factorization.Induction

public import Mathlib.Data.Nat.Find

public import Mathlib.Data.Nat.GCD.BigOperators

public import Mathlib.Data.Nat.Log

public import Mathlib.Data.Nat.ModEq

public import Mathlib.Data.Nat.Prime.Basic

public import Mathlib.Data.Nat.Prime.Infinite

public import Mathlib.Data.Nat.Prime.Pow

public import Mathlib.Data.Nat.PrimeFin

public import Mathlib.Data.Nat.Sqrt

public import Mathlib.Data.Nat.Totient

public import Mathlib.Data.Rat.Cast.Order

public import Mathlib.Data.Set.Card

public import Mathlib.Data.Set.Finite.Basic

public import Mathlib.Data.Set.Finite.Lattice

public import Mathlib.Data.ZMod.Basic

public import Mathlib.Logic.Equiv.Fin.Basic

public import Mathlib.Logic.Equiv.Prod

public import Mathlib.MeasureTheory.Function.Floor

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

public import Mathlib.NumberTheory.AbelSummation

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

public import Mathlib.NumberTheory.Chebyshev

public import Mathlib.NumberTheory.Divisors

public import Mathlib.NumberTheory.Harmonic.Bounds

public import Mathlib.NumberTheory.Harmonic.Defs

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

public import Mathlib.NumberTheory.LSeries.WeakPNT

public import Mathlib.NumberTheory.PrimeCounting

public import Mathlib.NumberTheory.Primorial

public import Mathlib.Order.Interval.Finset.Fin

public import Mathlib.Order.Interval.Finset.Nat

public import Mathlib.Order.Interval.Set.Infinite

public import Mathlib.Order.Prod.Lex.Basic

public import Mathlib.Tactic.FieldSimp

public import Mathlib.Tactic.FunProp

public import Mathlib.Tactic.IntervalCases

public import Mathlib.Tactic.Linarith

public import Mathlib.Tactic.NormNum

public import Mathlib.Tactic.Positivity

public import Mathlib.Tactic.Ring

public import Mathlib.Tactic.Tauto

public import Mathlib.Topology.Algebra.InfiniteSum.Real

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

public import Mathlib.Topology.UniformSpace.HeineCantor



@[expose] public section





section

-- Statement dependency source: Erdos1189/Basic.lean

namespace Erdos1189

def ValidModuli (S:Finset ℕ) : Prop := ∀ n∈S,2≤n

def Covers (S:Finset ℕ) (a:ℕ→ℤ) : Prop :=
  ∀ z:ℤ,∃ n∈S,(n:ℤ)∣z-a n

def Coverable (S:Finset ℕ) : Prop :=
  ValidModuli S ∧ ∃ a:ℕ→ℤ,Covers S a

def Irreducible (S:Finset ℕ) : Prop :=
  Coverable S ∧ ∀ T:Finset ℕ,T⊂S→¬Coverable T

def commonPeriod (S:Finset ℕ) : ℕ := S.lcm id

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/DigitModel.lean

namespace Erdos1189

open scoped BigOperators

universe u v

abbrev Word {ι:Type u} (p:ι→ℕ) := ∀ i,Fin (p i)

variable {ι:Type u} {ρ:Type v} {p:ι→ℕ}

def RowHits (support:ρ→Finset ι) (a:ρ→Word p) (r:ρ) (w:Word p) : Prop :=
  ∀ i∈support r,w i=a r i

def RowCovers (support:ρ→Finset ι) (R:Finset ρ) (a:ρ→Word p) : Prop :=
  ∀ w:Word p,∃ r∈R,RowHits support a r w

def RowCoverable (p:ι→ℕ) (support:ρ→Finset ι) (R:Finset ρ) : Prop :=
  ∃ a:ρ→Word p,RowCovers support R a

def RowIrreducible (p:ι→ℕ) (support:ρ→Finset ι) (R:Finset ρ) : Prop :=
  RowCoverable p support R ∧ ∀ T:Finset ρ,T⊂R→¬RowCoverable p support T

def usedDigits [DecidableEq ι] (support:ρ→Finset ι) (R:Finset ρ) : Finset ι :=
  R.biUnion support

def incidentRows [DecidableEq ι] (support:ρ→Finset ι) (R:Finset ρ) (U:Finset ι) : Finset ρ :=
  R.filter (fun r=>¬Disjoint (support r) U)

def digitCost (p:ι→ℕ) (U:Finset ι) : ℕ :=
  ∑ i∈U, (p i - 1)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/LocalHall.lean

namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

theorem local_hall (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i)
    (support : ρ → Finset ι) (R : Finset ρ) (hi : RowIrreducible p support R)
    (U : Finset ι) (hU : U.Nonempty) (hused : U ⊆ usedDigits support R) :
    1 + digitCost p U ≤ (incidentRows support R U).card := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/LocalEquality.lean

namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

theorem local_equality_singleton (p : ι → ℕ) (hp : ∀ i, 2 ≤ p i)
    (support : ρ → Finset ι) (R : Finset ρ) (hi : RowIrreducible p support R)
    (U : Finset ι) (hU : U.Nonempty) (hused : U ⊆ usedDigits support R)
    (heq : (incidentRows support R U).card = 1 + digitCost p U)
    (hmin : ∀ V : Finset ι, V ⊂ U → V.Nonempty →
      (incidentRows support R V).card ≠ 1 + digitCost p V) :
    ∃ i, U = {i} := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ContractCoverable.lean

namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

def contractSupport (support : ρ → Finset ι) (N : Finset ρ) (i : ι) (mark : ρ) (r : ρ) : Finset ι :=
  if r = mark then (N.biUnion support).erase i else support r

def contractRows (R N : Finset ρ) (mark : ρ) : Finset ρ := insert mark (R \ N)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/Contraction.lean

namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

theorem contract_irreducible_iff (p : ι → ℕ) (support : ρ → Finset ι)
    (R : Finset ρ) (i : ι) (mark : ρ)
    (hm : mark ∈ incidentRows support R {i})
    (hcard : (incidentRows support R {i}).card = p i) :
    RowIrreducible p support R ↔
      RowIrreducible p (contractSupport support (incidentRows support R {i}) i mark)
        (contractRows R (incidentRows support R {i}) mark) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/AuxiliaryEscape.lean

namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

structure AuxiliarySchedule (p : ι → ℕ) (support : ρ → Finset ι) (m : ℕ) where
  digit : Fin m → ι
  injective : Function.Injective digit
  rows : Fin m → Finset ρ
  card_rows : ∀ j, (rows j).card = p (digit j) - 1
  last_mem : ∀ j r, r ∈ rows j → digit j ∈ support r
  earlier : ∀ j r, r ∈ rows j → ∀ x ∈ support r,
    ∃ k : Fin m, k.val ≤ j.val ∧ digit k = x

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ExtensionModel.lean

namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

structure AuxiliaryExtension (p : ι → ℕ) (support : ρ → Finset ι) (m : ℕ)
    extends AuxiliarySchedule p support m where
  terminal : Finset ρ
  oldSupport : ρ → Finset ι
  disjoint_terminal : ∀ j, Disjoint terminal (rows j)
  old_exact : ∀ r∈terminal, ∀ i, i ∈ oldSupport r ↔ i ∈ support r ∧ ∀ j, digit j ≠ i
  reaches : ∀ j, (∃ r∈terminal, digit j ∈ support r) ∨
    ∃ k : Fin m, j.val<k.val ∧ ∃ r∈rows k, digit j ∈ support r

def AuxiliaryExtension.enlarged {p : ι → ℕ} {support : ρ → Finset ι} {m : ℕ}
    (E : AuxiliaryExtension p support m) : Finset ρ := E.terminal ∪ Finset.univ.biUnion E.rows

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/Extension.lean

namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

theorem extend_irreducible {p : ι → ℕ} {support : ρ → Finset ι} {m : ℕ}
    (E : AuxiliaryExtension p support m) (hp : ∀ i,2≤p i)
    (hI : RowIrreducible p E.oldSupport E.terminal) : RowIrreducible p support E.enlarged := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PrimeDigitModel.lean

namespace Erdos1189

open scoped BigOperators

def digitLocations (N:ℕ) : Finset (ℕ×ℕ) :=
  N.primeFactors.biUnion (fun p=>(Finset.Icc 1 (N.factorization p)).image (fun j=>(p,j)))

abbrev Digit (N:ℕ) := {q:ℕ×ℕ // q∈digitLocations N}

def digitAlphabet (N:ℕ) (i:Digit N) : ℕ := i.val.1

def digitLevel (N:ℕ) (i:Digit N) : ℕ := i.val.2

def modulusSupport (N n:ℕ) : Finset (Digit N) :=
  Finset.univ.filter (fun i=>digitAlphabet N i^digitLevel N i∣n)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/PrimePowerCost.lean

namespace Erdos1189

def primePowerCost (N : ℕ) : ℕ :=
  ∑ p ∈ N.factorization.support, N.factorization p * (p-1)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/IntegerSimpson.lean

namespace Erdos1189

theorem irreducible_primePowerCost (S : Finset ℕ) (hI : Irreducible S) :
    1 + primePowerCost (commonPeriod S) ≤ S.card := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/RecurrenceCore.lean

namespace Erdos1189

abbrev CoverTruthTable (ρ : Type*) := Finset (Finset ρ)

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ρ] [DecidableEq ρ]

noncomputable def emptyTruth : CoverTruthTable ρ := by
  classical
  exact Finset.univ.filter Finset.Nonempty

def fibreRows {p : ι → ℕ} (support : ρ → Finset ι) (i : ι)
    (b : ρ → Fin (p i)) (j : Fin (p i)) (R : Finset ρ) : Finset ρ :=
  R.filter (fun r => i ∉ support r ∨ b r = j)

noncomputable def truthStep {p : ι → ℕ} (support : ρ → Finset ι)
    (i : ι) (b : ρ → Fin (p i)) (f : CoverTruthTable ρ) :
    CoverTruthTable ρ := by
  classical
  exact Finset.univ.filter (fun R => ∀ j : Fin (p i), fibreRows support i b j R ∈ f)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/RecurrencePruning.lean

namespace Erdos1189

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ρ] [DecidableEq ρ]

noncomputable def rawTruthStep {p : ι → ℕ} (support : ρ → Finset ι)
    (i : ι) (S : Finset (CoverTruthTable ρ)) :
    Finset (CoverTruthTable ρ) := by
  classical
  exact S.biUnion fun f => (Finset.univ : Finset (ρ → Fin (p i))).image
    (fun b => truthStep support i b f)

noncomputable def maximalTruth (S : Finset (CoverTruthTable ρ)) :
    Finset (CoverTruthTable ρ) := by
  classical
  exact S.filter (fun f => ∀ g ∈ S, f ⊆ g → g ⊆ f)

noncomputable def recurrenceTruth {p : ι → ℕ} (support : ρ → Finset ι) :
    List ι → Finset (CoverTruthTable ρ)
  | [] => {emptyTruth}
  | i :: is => maximalTruth (rawTruthStep (p := p) support i (recurrenceTruth (p := p) support is))

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/RecurrenceEnumeration.lean

namespace Erdos1189

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ρ] [DecidableEq ρ]

noncomputable def finalTruth {p : ι → ℕ} (support : ρ → Finset ι)
    (is : List ι) : CoverTruthTable ρ := by
  classical
  exact (recurrenceTruth (p := p) support is).biUnion id

noncomputable def enumerateIrreducible {p : ι → ℕ}
    (support : ρ → Finset ι) (is : List ι) : Finset (Finset ρ) := by
  classical
  let F := finalTruth (p := p) support is
  exact F.filter fun R => ∀ T ∈ F, ¬ T ⊂ R

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/MaxProduct.lean

namespace Erdos1189

def costUniverse (k : ℕ) : Finset ℕ :=
  (Finset.Icc 2 (2^(k-1))).filter fun n => primePowerCost n ≤ k-1

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/IntegerEnumeration.lean

namespace Erdos1189

noncomputable def recurrenceModuli (V : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  let N := commonPeriod V
  let p := digitAlphabet N
  let support : V→Finset (Digit N) := fun n=>modulusSupport N n.val
  let is : List (Digit N) := (Finset.univ : Finset (Digit N)).toList
  exact (enumerateIrreducible (p:=p) support is).image
    (fun R=>R.image (fun n : V=>n.val))

theorem recurrenceModuli_spec (V : Finset ℕ) (hV : ValidModuli V) (S : Finset ℕ) :
    S∈recurrenceModuli V ↔ S⊆V ∧ Irreducible S := by
  sorry

theorem recurrenceModuli_witness (V : Finset ℕ) (hV : ValidModuli V) (S : Finset ℕ)
    (hS : S∈recurrenceModuli V) : ∃ a : ℕ→ℤ,Covers S a := by
  sorry

noncomputable def irreducibleRoster (k : ℕ) : Finset (Finset ℕ) :=
  (recurrenceModuli (costUniverse k)).filter fun S=>S.card=k

theorem irreducibleRoster_spec (k : ℕ) (S : Finset ℕ) :
    S∈irreducibleRoster k ↔ Irreducible S ∧ S.card=k := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ReciprocalWeight.lean

namespace Erdos1189

def reciprocalWeight (S : Finset ℕ) : ℚ := ∑ n ∈ S, (n:ℚ)⁻¹

noncomputable def firstElements (D : Finset ℕ) (k : ℕ) (h : k≤D.card) : Finset ℕ :=
  Finset.univ.map (D.orderEmbOfCardLe h).toEmbedding

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/IntegerPolynomialCore.lean

namespace Erdos1189

noncomputable def modulusMaximum (S : Finset ℕ) : ℕ :=
  if h:S.Nonempty then S.max' h else 0

noncomputable def minOrZero {α : Type*} [LinearOrder α] [Zero α] (S : Finset α) : α :=
  if h:S.Nonempty then S.min' h else 0

noncomputable def maxOrZero {α : Type*} [LinearOrder α] [Zero α] (S : Finset α) : α :=
  if h:S.Nonempty then S.max' h else 0

noncomputable def exponentPair (S : Finset ℕ) : ℕ×ℚ :=
  (modulusMaximum S,reciprocalWeight S)

noncomputable def qPolynomial (k : ℕ) : (ℕ×ℚ)→₀ℕ :=
  ∑ S∈irreducibleRoster k,Finsupp.single (exponentPair S) 1

theorem qPolynomial_apply (k : ℕ) (e : ℕ×ℚ) :
    qPolynomial k e = ((irreducibleRoster k).filter fun S=>exponentPair S=e).card := by
  sorry

theorem qPolynomial_support (k : ℕ) :
    (qPolynomial k).support=(irreducibleRoster k).image exponentPair := by
  sorry

noncomputable def enumeratedI (k : ℕ) : ℕ := (irreducibleRoster k).card

noncomputable def enumeratedm (k : ℕ) : ℕ :=
  minOrZero ((irreducibleRoster k).image modulusMaximum)

noncomputable def enumeratedM (k : ℕ) : ℕ :=
  maxOrZero ((irreducibleRoster k).image modulusMaximum)

noncomputable def enumeratedR (k : ℕ) : ℚ :=
  maxOrZero ((irreducibleRoster k).image reciprocalWeight)

theorem exact_polynomial_readback (k : ℕ) :
    enumeratedI k = (∑ e∈(qPolynomial k).support,qPolynomial k e) ∧
    enumeratedm k = minOrZero ((qPolynomial k).support.image Prod.fst) ∧
    enumeratedM k = maxOrZero ((qPolynomial k).support.image Prod.fst) ∧
    enumeratedR k = maxOrZero ((qPolynomial k).support.image Prod.snd) := by
  sorry

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/MarkedBinaryModel.lean

namespace Erdos1189

abbrev MarkedRow := Option (Bool × ℕ)

def pureRows (P : Finset ℕ) : Finset MarkedRow :=
  P.image (fun h => some (false,h))

def mixedRows (B : Finset ℕ) : Finset MarkedRow :=
  B.image (fun h => some (true,h))

def markedRows (P B : Finset ℕ) : Finset MarkedRow :=
  insert none (pureRows P ∪ mixedRows B)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/TwoPrimeLabels.lean

namespace Erdos1189

def heightModulus (p : ℕ) (b : Bool) (h : ℕ) : ℕ := 2^h * (if b then p else 1)

def markedModulus (p a : ℕ) : MarkedRow→ℕ
  | none => heightModulus p true a
  | some (b,h) => heightModulus p b h

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/MarkedClassification.lean

namespace Erdos1189

def omittedHeights (p : ℕ) (B : Finset ℕ) : Finset ℕ :=
  B.filter fun j => p-1 ≤ (B.filter fun h=>h<j).card

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/TwoPrimeClassificationBridge.lean

namespace Erdos1189

def classifiedModuli (p a : ℕ) (P B : Finset ℕ) : Finset ℕ :=
  (markedRows P B).image (markedModulus p a)

end Erdos1189

end





section

-- Statement dependency source: Erdos1189/ClassificationFamily.lean

namespace Erdos1189

def equalityModuli (p a : ℕ) (B : Finset ℕ) : Finset ℕ :=
  classifiedModuli p a (Finset.Icc 1 a \ omittedHeights p B) B

end Erdos1189

end

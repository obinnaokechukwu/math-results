module
public import Erdos1189.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi

@[expose] public section
namespace Erdos1189
open scoped BigOperators
universe u v

/-- A word has one genuine alphabet symbol at every coordinate.
Alphabets can have different sizes. -/
abbrev Word {ι:Type u} (p:ι→ℕ) := ∀ i,Fin (p i)

variable {ι:Type u} {ρ:Type v} {p:ι→ℕ}

/-- A row hits exactly when all the symbols in its finite support agree.
The empty support hits every word. -/
def RowHits (support:ρ→Finset ι) (a:ρ→Word p) (r:ρ) (w:Word p) : Prop :=
  ∀ i∈support r,w i=a r i

def RowCovers (support:ρ→Finset ι) (R:Finset ρ) (a:ρ→Word p) : Prop :=
  ∀ w:Word p,∃ r∈R,RowHits support a r w

/-- Rows are labelled; different labels may have identical supports. -/
def RowCoverable (p:ι→ℕ) (support:ρ→Finset ι) (R:Finset ρ) : Prop :=
  ∃ a:ρ→Word p,RowCovers support R a

/-- All proper sublists are forbidden from covering, even after arbitrary
reassignment at every retained row. -/
def RowIrreducible (p:ι→ℕ) (support:ρ→Finset ι) (R:Finset ρ) : Prop :=
  RowCoverable p support R ∧ ∀ T:Finset ρ,T⊂R→¬RowCoverable p support T

def usedDigits [DecidableEq ι] (support:ρ→Finset ι) (R:Finset ρ) : Finset ι :=
  R.biUnion support

def incidentRows [DecidableEq ι] (support:ρ→Finset ι) (R:Finset ρ) (U:Finset ι) : Finset ρ :=
  R.filter (fun r=>¬Disjoint (support r) U)

def digitCost (p:ι→ℕ) (U:Finset ι) : ℕ :=
  ∑ i∈U, (p i - 1)

theorem mem_usedDigits [DecidableEq ι] (support:ρ→Finset ι) (R:Finset ρ) (i:ι) :
    i∈usedDigits support R ↔ ∃ r∈R,i∈support r := by
  simp [usedDigits]

theorem mem_incidentRows [DecidableEq ι] (support:ρ→Finset ι) (R:Finset ρ) (U:Finset ι) (r:ρ) :
    r∈incidentRows support R U ↔ r∈R ∧ ¬Disjoint (support r) U := by
  simp [incidentRows]

/-- The original real alphabets admit a distinguished zero word. -/
def zeroWord (p:ι→ℕ) (hp:∀ i,2≤p i) : Word p :=
  fun i=>⟨0,lt_of_lt_of_le (by decide:0<2) (hp i)⟩

theorem rowHits_empty {support:ρ→Finset ι} {a:ρ→Word p} {r:ρ} (h:support r=∅) (w:Word p) :
    RowHits support a r w := by
  simp [RowHits,h]

theorem rowHits_agreement {support:ρ→Finset ι} {a:ρ→Word p} {r:ρ} {w v:Word p}
    (h:∀ i∈support r,w i=v i) : RowHits support a r w ↔ RowHits support a r v := by
  constructor
  · intro hw i hi
    exact (h i hi).symm.trans (hw i hi)
  · intro hv i hi
    exact (h i hi).trans (hv i hi)

theorem rowCovers_mono {support:ρ→Finset ι} {R T:Finset ρ} {a:ρ→Word p}
    (h:R⊆T) (hc:RowCovers support R a) : RowCovers support T a := by
  intro w
  obtain ⟨r,hr,hh⟩:=hc w
  exact ⟨r,h hr,hh⟩

theorem rowCoverable_mono {support:ρ→Finset ι} {R T:Finset ρ}
    (h:R⊆T) (hc:RowCoverable p support R) : RowCoverable p support T := by
  obtain ⟨a,ha⟩:=hc
  exact ⟨a,rowCovers_mono h ha⟩

theorem rowIrreducible_iff_erase [DecidableEq ρ] (support:ρ→Finset ι) (R:Finset ρ) :
    RowIrreducible p support R ↔
      RowCoverable p support R ∧ ∀ r∈R,¬RowCoverable p support (R.erase r) := by
  constructor
  · intro h
    exact ⟨h.1,fun r hr=>h.2 _ (Finset.erase_ssubset hr)⟩
  · rintro ⟨hR,hErase⟩
    refine ⟨hR,?_⟩
    intro T ht hT
    obtain ⟨r,hr,hsub⟩:=Finset.ssubset_iff_exists_subset_erase.mp ht
    exact hErase r hr (rowCoverable_mono hsub hT)

theorem rowIrreducible_subset_escape {support:ρ→Finset ι} {R T:Finset ρ}
    (hR:RowIrreducible p support R) (ht:T⊂R) (a:ρ→Word p) :
    ∃ w:Word p,∀ r∈T,¬RowHits support a r w := by
  classical
  by_contra h
  apply hR.2 T ht
  refine ⟨a,?_⟩
  intro w
  by_contra hn
  exact h ⟨w,fun r hr hh=>hn ⟨r,hr,hh⟩⟩

theorem rowCoverable_nonempty {support:ρ→Finset ι} {R:Finset ρ}
    (hp:∀ i,2≤p i) (h:RowCoverable p support R) : R.Nonempty := by
  obtain ⟨a,ha⟩:=h
  obtain ⟨r,hr,_⟩:=ha (zeroWord p hp)
  exact ⟨r,hr⟩

/-- Every row of an irreducible displayed covering has a private word.
The stronger reassignment property above supplies the escaping word. -/
theorem rowIrreducible_private [DecidableEq ρ] {support:ρ→Finset ι} {R:Finset ρ}
    (hR:RowIrreducible p support R) (a:ρ→Word p) (hc:RowCovers support R a)
    {r:ρ} (hr:r∈R) :
    ∃ w:Word p,RowHits support a r w ∧ ∀ s∈R,s≠r→¬RowHits support a s w := by
  obtain ⟨w,hw⟩:=rowIrreducible_subset_escape hR (Finset.erase_ssubset hr) a
  obtain ⟨s,hs,hh⟩:=hc w
  have he:s=r:=by
    by_contra hn
    exact hw s (Finset.mem_erase.mpr ⟨hn,hs⟩) hh
  exact ⟨w,he ▸ hh,fun t ht hn=>hw t (Finset.mem_erase.mpr ⟨hn,ht⟩)⟩

theorem exists_rowIrreducible_subset (support:ρ→Finset ι) (R:Finset ρ)
    (hR:RowCoverable p support R) : ∃ T:Finset ρ,T⊆R ∧ RowIrreducible p support T := by
  classical
  refine R.strongInductionOn (p:=fun U=>RowCoverable p support U→∃ T:Finset ρ,T⊆U∧RowIrreducible p support T) ?_ hR
  intro U ih hU
  by_cases h:∃ T:Finset ρ,T⊂U∧RowCoverable p support T
  · obtain ⟨T,ht,hT⟩:=h
    obtain ⟨V,hV,hI⟩:=ih T ht hT
    exact ⟨V,hV.trans (Finset.ssubset_iff_subset_ne.mp ht).1,hI⟩
  · exact ⟨U,Finset.Subset.rfl,⟨hU,fun T ht hT=>h ⟨T,ht,hT⟩⟩⟩

end Erdos1189

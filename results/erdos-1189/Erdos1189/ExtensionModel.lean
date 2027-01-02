module
public import Erdos1189.AuxiliaryForce

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

/-- A terminal list with ordered auxiliary ending groups. The chain condition
is the local equivalent of reachability of a terminal row: each auxiliary
digit is inspected there or by a strictly later ending group. -/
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

omit [DecidableEq ι] [DecidableEq ρ] in
theorem AuxiliarySchedule.row_group_unique {p : ι → ℕ} {support : ρ → Finset ι} {m : ℕ}
    (A : AuxiliarySchedule p support m) {j k : Fin m} {r : ρ}
    (hj : r∈A.rows j) (hk : r∈A.rows k) : j=k := by
  obtain ⟨l,hl,he⟩ := A.earlier k r hk _ (A.last_mem j r hj)
  obtain ⟨l',hl',he'⟩ := A.earlier j r hj _ (A.last_mem k r hk)
  have h1 := A.injective he
  have h2 := A.injective he'
  subst l l'
  exact Fin.ext (Nat.le_antisymm hl hl')

/-- A complete auxiliary escape forces all terminal rows to remain, and all
extra terminal prescriptions to agree on that escape. -/
theorem extension_terminal_forced {p : ι → ℕ} {support : ρ → Finset ι} {m : ℕ}
    (E : AuxiliaryExtension p support m) (hI : RowIrreducible p E.oldSupport E.terminal)
    (T : Finset ρ) (hT : T ⊆ E.enlarged) (a : ρ → Word p)
    (ha : RowCovers support T a) (w : Word p)
    (hw : AuxiliaryEscapes E.toAuxiliarySchedule T a m w) :
    ∀ r∈E.terminal, r∈T ∧ ∀ j : Fin m, E.digit j ∈ support r → w (E.digit j)=a r (E.digit j) := by
  classical
  let S := E.terminal.filter fun r => r∈T ∧ ∀ j : Fin m, E.digit j ∈ support r → w (E.digit j)=a r (E.digit j)
  have hS : S⊆E.terminal := Finset.filter_subset _ _
  have hCov : RowCovers E.oldSupport S a := by
    intro v
    let z : Word p := fun i => if ∃ j : Fin m, E.digit j=i then w i else v i
    have hz (j : Fin m) : z (E.digit j)=w (E.digit j) := ite_eq_left ⟨j,rfl⟩
    obtain ⟨r,hrT,hh⟩ := ha z
    have hr : r∈E.terminal := by
      rcases Finset.mem_union.mp (hT hrT) with hr | hr
      · exact hr
      · obtain ⟨j,_,hrj⟩ := Finset.mem_biUnion.mp hr
        exfalso
        apply hw j j.isLt r hrj hrT
        intro i hi
        obtain ⟨k,_,rfl⟩ := E.earlier j r hrj i hi
        exact (hz k).symm.trans (hh _ hi)
    refine ⟨r,Finset.mem_filter.mpr ⟨hr,hrT,fun j hj => (hz j).symm.trans (hh _ hj)⟩,?_⟩
    intro i hi
    obtain ⟨his,haux⟩ := (E.old_exact r hr i).mp hi
    have hne : ¬ ∃ j : Fin m, E.digit j=i := fun ⟨j,hj⟩ => haux j hj
    simpa [z,hne] using hh i his
  have heq : S=E.terminal := by
    by_contra hn
    exact hI.2 S (Finset.ssubset_iff_subset_ne.mpr ⟨hS,hn⟩) ⟨a,hCov⟩
  intro r hr
  exact (Finset.mem_filter.mp (heq.symm ▸ hr : r∈S)).2

end Erdos1189

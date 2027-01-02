module
public import Erdos1189.ExtensionCover

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

/-- Every covering selection of an extension of an irreducible terminal
list contains every row. This holds for arbitrary new prescriptions. -/
theorem extension_selection_full {p : ι → ℕ} {support : ρ → Finset ι} {m : ℕ}
    (E : AuxiliaryExtension p support m) (hp : ∀ i,2≤p i)
    (hI : RowIrreducible p E.oldSupport E.terminal)
    (T : Finset ρ) (hT : T⊆E.enlarged) (a : ρ → Word p)
    (ha : RowCovers support T a) : T=E.enlarged := by
  classical
  obtain ⟨w0,hw0,_⟩ := auxiliary_escape_extend E.toAuxiliarySchedule hp T a 0 (Nat.zero_le _) (zeroWord p hp)
    (by intro j hj; omega)
  let P (j : Fin m) : Prop := ∀ w, AuxiliaryEscapes E.toAuxiliarySchedule T a m w →
    w (E.digit j)=w0 (E.digit j)
  have hTerminal (w : Word p) (hw : AuxiliaryEscapes E.toAuxiliarySchedule T a m w) :=
    extension_terminal_forced E hI T hT a ha w hw
  have hAll : ∀ j, P j := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j,hj⟩ := hnot
    let F : Finset (Fin m) := Finset.univ.filter fun j => ¬P j
    have hF : F.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    let k := F.max' hF
    have hkF : k ∈ F := Finset.max'_mem F hF
    have hk : ¬P k := (Finset.mem_filter.mp hkF).2
    apply hk
    intro w hw
    rcases E.reaches k with ⟨r,hr,hkr⟩ | ⟨l,hkl,r,hr,hkr⟩
    · exact ((hTerminal w hw r hr).2 k hkr).trans ((hTerminal w0 hw0 r hr).2 k hkr).symm
    · have hl : P l := by
        by_contra hn
        have hlf : l∈F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
        have hle := Finset.le_max' _ _ hlf
        exact (not_le_of_gt ((show k < l from hkl))) hle
      have hne : E.digit k ≠ E.digit l := fun h => (Nat.ne_of_lt hkl) (congrArg Fin.val (E.injective h))
      have h1 := auxiliary_constant_forces E.toAuxiliarySchedule hp T a l w0 hl w hw r hr
      have h0 := auxiliary_constant_forces E.toAuxiliarySchedule hp T a l w0 hl w0 hw0 r hr
      exact (h1.2 _ hkr hne).trans (h0.2 _ hkr hne).symm
  refine Finset.Subset.antisymm hT ?_
  intro r hr
  rcases Finset.mem_union.mp hr with hr | hr
  · exact (hTerminal w0 hw0 r hr).1
  · obtain ⟨j,_,hrj⟩ := Finset.mem_biUnion.mp hr
    exact (auxiliary_constant_forces E.toAuxiliarySchedule hp T a j w0 (hAll j) w0 hw0 r hrj).1

/-- Exact ordered auxiliary extension lemma of the manuscript. -/
theorem extend_irreducible {p : ι → ℕ} {support : ρ → Finset ι} {m : ℕ}
    (E : AuxiliaryExtension p support m) (hp : ∀ i,2≤p i)
    (hI : RowIrreducible p E.oldSupport E.terminal) : RowIrreducible p support E.enlarged := by
  refine ⟨extension_coverable E hp hI.1,?_⟩
  intro T hT hCov
  obtain ⟨a,ha⟩ := hCov
  exact (Finset.ssubset_iff_subset_ne.mp hT).2
    (extension_selection_full E hp hI T (Finset.ssubset_iff_subset_ne.mp hT).1 a ha)

end Erdos1189

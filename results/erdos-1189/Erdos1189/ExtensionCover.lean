module
public import Erdos1189.ExtensionModel
public import Mathlib.Data.Finset.Max

@[expose] public section
namespace Erdos1189

variable {ι ρ : Type*} [DecidableEq ι] [DecidableEq ρ]

/-- The enlarged list covers by assigning nonzero symbols bijectively at
each last auxiliary digit and zero at its earlier inspected digits. -/
theorem extension_coverable {p : ι → ℕ} {support : ρ → Finset ι} {m : ℕ}
    (E : AuxiliaryExtension p support m) (hp : ∀ i,2≤p i)
    (h : RowCoverable p E.oldSupport E.terminal) : RowCoverable p support E.enlarged := by
  classical
  obtain ⟨a0,ha0⟩ := h
  let zero := zeroWord p hp
  let NZ (j : Fin m) : Finset (Fin (p (E.digit j))) := Finset.univ.erase (zero (E.digit j))
  let e (j : Fin m) : ↥(E.rows j) ≃ ↥(NZ j) := Finset.equivOfCardEq (by
    rw [E.card_rows j]
    simp [NZ])
  let auxAssign (j : Fin m) (r : ↥(E.rows j)) : Word p := Function.update zero (E.digit j) (e j r).val
  let a : ρ → Word p := fun r => if h : ∃ j : Fin m, r∈E.rows j then
    auxAssign (Classical.choose h) ⟨r,Classical.choose_spec h⟩
    else fun i => if ∃ j : Fin m, E.digit j=i then zero i else a0 r i
  have hAux (j : Fin m) (r : ρ) (hr : r∈E.rows j) :
      a r=auxAssign j ⟨r,hr⟩ := by
    let h : ∃ k : Fin m, r∈E.rows k := ⟨j,hr⟩
    have he : Classical.choose h = j := E.toAuxiliarySchedule.row_group_unique (Classical.choose_spec h) hr
    change (if h : ∃ k : Fin m,r∈E.rows k then auxAssign (Classical.choose h) ⟨r,Classical.choose_spec h⟩ else _) = _
    rw [dite_eq_left h]
    have hcongr (k : Fin m) (hk : r∈E.rows k) (hkj : k=j) :
        auxAssign k ⟨r,hk⟩ = auxAssign j ⟨r,hr⟩ := by
      subst k
      rfl
    exact hcongr _ (Classical.choose_spec h) he
  have hTerm (r : ρ) (hr : r∈E.terminal) :
      a r = fun i => if ∃ j : Fin m, E.digit j=i then zero i else a0 r i := by
    have hn : ¬ ∃ j : Fin m,r∈E.rows j := fun ⟨j,hj⟩ => Finset.disjoint_left.mp (E.disjoint_terminal j) hr hj
    exact dite_eq_right hn
  refine ⟨a,fun w => ?_⟩
  let F : Finset (Fin m) := Finset.univ.filter fun j => w (E.digit j) ≠ zero (E.digit j)
  by_cases hF : F.Nonempty
  · let j := F.min' hF
    have hjF : j∈F := Finset.min'_mem _ _
    have hj : w (E.digit j) ≠ zero (E.digit j) := (Finset.mem_filter.mp hjF).2
    let r : ↥(E.rows j) := (e j).symm ⟨w (E.digit j),Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩⟩
    refine ⟨r.val,Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,r.property⟩),?_⟩
    intro i hi
    obtain ⟨k,hkj,rfl⟩ := E.earlier j r.val r.property i hi
    rw [hAux j r.val r.property]
    by_cases he : k=j
    · subst k
      simp [auxAssign,r]
    · have hlt : k<j := by
        have hn : k.val≠j.val := fun h => he (Fin.ext h)
        change k.val<j.val
        omega
      have hkF : k∉F := fun hk => (not_le_of_gt hlt) (Finset.min'_le _ _ hk)
      have hk : w (E.digit k)=zero (E.digit k) := by
        by_contra hn
        exact hkF (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
      simpa only [auxAssign,Function.update_of_ne (fun h => he (E.injective h))] using hk
  · obtain ⟨r,hr,hh⟩ := ha0 w
    refine ⟨r,Finset.mem_union_left _ hr,?_⟩
    intro i hi
    rw [hTerm r hr]
    by_cases haux : ∃ j : Fin m, E.digit j=i
    · obtain ⟨j,rfl⟩ := haux
      have hz : w (E.digit j)=zero (E.digit j) := by
        by_contra hn
        exact hF ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩⟩
      simpa only [ite_eq_left (show ∃ k : Fin m,E.digit k=E.digit j from ⟨j,rfl⟩)] using hz
    · simpa only [ite_eq_right haux] using hh i ((E.old_exact r hr i).mpr ⟨hi,fun j hj=>haux ⟨j,hj⟩⟩)

end Erdos1189

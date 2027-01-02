module
public import Erdos1189.PhysicalAuxSchedule
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.NodupEquivFin
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- The actual prime-power coordinate roster restricted to auxiliary
primes, in increasing lexicographic prime/level order. -/
theorem ordered_aux_digits_exists (N:ℕ) (S:Finset ℕ) :
    ∃ m:ℕ,∃ e:Fin m ↪ Digit N,
      (∀ j,digitAlphabet N (e j)∈S) ∧
      (∀ i:Digit N,digitAlphabet N i∈S→∃ j,e j=i) ∧
      ∀ k j:Fin m,
        (digitAlphabet N (e k)<digitAlphabet N (e j) ∨
          (digitAlphabet N (e k)=digitAlphabet N (e j) ∧
            digitLevel N (e k)≤digitLevel N (e j))) → k.val≤j.val := by
  classical
  let key : Digit N ↪ Lex (ℕ×ℕ) :=
    ⟨fun i=>toLex i.val,fun a b h=>Subtype.ext ((toLex : ℕ×ℕ ≃ Lex (ℕ×ℕ)).injective h)⟩
  let T : Finset (Digit N):=Finset.univ.filter (fun i=>digitAlphabet N i∈S)
  let L:=(T.map key).sort
  have hN:L.Nodup:=Finset.sort_nodup _ _
  have hGet (j:Fin L.length) : L.get j∈T.map key:=
    (Finset.mem_sort _).mp (List.get_mem _ _)
  let e0 (j:Fin L.length):Digit N:=Classical.choose (Finset.mem_map.mp (hGet j))
  have he0 (j:Fin L.length) : e0 j∈T ∧ key (e0 j)=L.get j:=
    Classical.choose_spec (Finset.mem_map.mp (hGet j))
  let e:Fin L.length ↪ Digit N:=⟨e0,fun j k h=>hN.get_inj_iff.mp
    ((he0 j).2.symm.trans ((congrArg key h).trans (he0 k).2))⟩
  refine ⟨L.length,e,?_ ,?_ ,?_⟩
  · intro j
    exact (Finset.mem_filter.mp (he0 j).1).2
  · intro i hi
    have ht:i∈T:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
    have hL:key i∈L:=(Finset.mem_sort _).mpr (Finset.mem_map.mpr ⟨i,ht,rfl⟩)
    obtain ⟨j,hj⟩:=List.mem_iff_get.mp hL
    exact ⟨j,key.injective ((he0 j).2.trans hj)⟩
  · intro k j hk
    have hle:key (e k)≤key (e j):=Prod.Lex.toLex_le_toLex.mpr hk
    by_contra hne
    have hjk:j.val<k.val:=by omega
    have hsort:L.Pairwise (·<·):=(Finset.sortedLT_sort _).pairwise
    have hlt:L.get j<L.get k:=hsort.rel_getElem_of_lt j.isLt k.isLt hjk
    rw [←(he0 j).2,←(he0 k).2] at hlt
    exact (not_le_of_gt hlt) hle

end Erdos1189

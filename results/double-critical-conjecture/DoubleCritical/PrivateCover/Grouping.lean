module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Basic

/-! Exact grouping of q fibers into m groups, each of size one or two,
when 0 < m ≤ q ≤ 2m (Lemma 3.1, grouping paragraph). -/

@[expose] public section
namespace DoubleCritical.PrivateCover

def groupIndex {q m : ℕ} (hm : 0<m) (i : Fin q) : Fin m :=
  ⟨i.val % m,Nat.mod_lt _ hm⟩

theorem groupIndex_surjective {q m : ℕ} (hm : 0<m) (hmq : m≤q) :
    Function.Surjective (groupIndex (q:=q) hm) := by
  intro a
  refine ⟨⟨a.val,lt_of_lt_of_le a.isLt hmq⟩,?_⟩
  apply Fin.ext
  exact Nat.mod_eq_of_lt a.isLt

theorem groupIndex_fiber_iff {q m : ℕ} (hm : 0<m) (hq : q≤2*m)
    (i : Fin q) (a : Fin m) :
    groupIndex hm i=a ↔ i.val=a.val ∨ i.val=a.val+m := by
  rw [Fin.ext_iff]
  change i.val % m=a.val ↔ _
  have hiq := i.isLt
  have ha := a.isLt
  by_cases hi : i.val<m
  · rw [Nat.mod_eq_of_lt hi]
    omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt hi)]
    rw [Nat.mod_eq_of_lt (show i.val-m<m by omega)]
    omega

/-- An exact fiber is a singleton or a pair of distinct indices;
no empty group or third index can occur. -/
theorem groupIndex_fiber_single_or_pair {q m : ℕ} (hm : 0<m)
    (hmq : m≤q) (hq : q≤2*m) (a : Fin m) :
    ∃ u : Fin q,
      {i | groupIndex hm i=a}={u} ∨
      ∃ v : Fin q, u≠v ∧ {i | groupIndex hm i=a}={u,v} := by
  let u : Fin q := ⟨a.val,lt_of_lt_of_le a.isLt hmq⟩
  refine ⟨u,?_⟩
  by_cases h : a.val+m<q
  · let v : Fin q := ⟨a.val+m,h⟩
    right
    refine ⟨v,?_,?_⟩
    · intro he
      have hev := congrArg Fin.val he
      change a.val=a.val+m at hev
      omega
    · ext i
      simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
      rw [groupIndex_fiber_iff hm hq,Fin.ext_iff,Fin.ext_iff]
  · left
    ext i
    simp only [Set.mem_ofPred_eq,Set.mem_singleton_iff]
    rw [groupIndex_fiber_iff hm hq,Fin.ext_iff]
    have hi := i.isLt
    change (i.val=a.val ∨ i.val=a.val+m) ↔ i.val=a.val
    omega

/-- Actual grouping for arbitrary finite fiber and letter types via
finite bijections. Its one/two-fiber property is obtained by transporting
groupIndex_fiber_single_or_pair along these bijections. -/
noncomputable def groupFibers (E U : Type*) [Fintype E] [Fintype U]
    (hm : 0<Fintype.card U) : E→U :=
  fun x => (Fintype.equivFin U).symm
    (groupIndex hm (Fintype.equivFin E x))

theorem groupFibers_surjective (E U : Type*) [Fintype E] [Fintype U]
    (hm : 0<Fintype.card U) (h : Fintype.card U≤Fintype.card E) :
    Function.Surjective (groupFibers E U hm) := by
  intro a
  obtain ⟨x,hx⟩ := groupIndex_surjective hm h (Fintype.equivFin U a)
  refine ⟨(Fintype.equivFin E).symm x,?_⟩
  simp [groupFibers,hx]

end DoubleCritical.PrivateCover

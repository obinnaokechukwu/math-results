module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! # Exact level size by a unit coefficient pivot (§5.1).
This uses a generic finite field, so the three-element field can be
instantiated once its separately verified field module is available.
No rank or uniformity assumption is taken: the pivot is solved explicitly. -/

@[expose] public section

open scoped BigOperators
namespace DoubleCritical.LinearLevels

universe u
variable {E : Type u} [Field E]
abbrev Word (d : ℕ) (E : Type u) := Fin d → E

def eval {d : ℕ} (c x : Word d E) : E := ∑ j, c j * x j

abbrev Rest {d : ℕ} (i : Fin d) (E : Type u) := {j : Fin d // j ≠ i} → E

def restrict {d : ℕ} (i : Fin d) (x : Word d E) : Rest i E := fun j => x j.val

def restSum {d : ℕ} (c : Word d E) (i : Fin d) (r : Rest i E) : E :=
  ∑ j ∈ Finset.univ.erase i, if h : j ≠ i then c j * r ⟨j,h⟩ else 0

def restore {d : ℕ} (c : Word d E) (i : Fin d) (a : E) (r : Rest i E) : Word d E :=
  fun j => if h : j=i then a-restSum c i r else r ⟨j,h⟩

theorem eval_split {d : ℕ} (c x : Word d E) (i : Fin d) :
    eval c x = restSum c i (restrict i x) + c i*x i := by
  unfold eval restSum
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hne := (Finset.mem_erase.mp hj).1
  simp [restrict,hne]

theorem restSum_restore {d : ℕ} (c : Word d E) (i : Fin d) (a : E) (r : Rest i E) :
    restSum c i (restrict i (restore c i a r)) = restSum c i r := by
  unfold restSum
  apply Finset.sum_congr rfl
  intro j hj
  have hne := (Finset.mem_erase.mp hj).1
  simp [restrict,restore,hne]

theorem restore_level {d : ℕ} (c : Word d E) (i : Fin d) (hc : c i=1)
    (a : E) (r : Rest i E) : eval c (restore c i a r)=a := by
  have hr : restore c i a r i = a - restSum c i r := by simp [restore]
  calc
    eval c (restore c i a r) = restSum c i r + (a - restSum c i r) := by
      rw [eval_split _ _ i,restSum_restore,hc,one_mul,hr]
    _ = a := by ring

def levelEquiv {d : ℕ} (c : Word d E) (i : Fin d) (hc : c i=1) (a : E) :
    {x : Word d E // eval c x=a} ≃ Rest i E where
  toFun x := restrict i x.val
  invFun r := ⟨restore c i a r,restore_level c i hc a r⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    by_cases hj : j=i
    · subst j
      have he := eval_split c x.val i
      rw [x.property,hc,one_mul] at he
      change restore c i a (restrict i x.val) i = x.val i
      calc
        _ = a - restSum c i (restrict i x.val) := by simp [restore]
        _ = x.val i := (sub_eq_iff_eq_add).2 (he.trans (add_comm _ _))
    · simp [restore,restrict,hj]
  right_inv r := by
    funext j
    simp [restrict,restore,j.property]

omit [Field E] in
theorem rest_card {d : ℕ} [Fintype E] (i : Fin d) :
    Fintype.card (Rest i E) = Fintype.card E ^ (d-1) := by
  classical
  have h : Fintype.card {j : Fin d // j=i}=1 := Fintype.card_subtype_eq i
  have h' := Fintype.card_subtype_compl (fun j : Fin d => j=i)
  rw [h,Fintype.card_fin] at h'
  rw [Fintype.card_fun,h']


theorem level_card {d : ℕ} [Fintype E] [DecidableEq E] (c : Word d E) (i : Fin d)
    (hc : c i=1) (a : E) :
    Fintype.card {x : Word d E // eval c x=a}=Fintype.card E^(d-1) := by
  rw [Fintype.card_congr (levelEquiv c i hc a),rest_card]

/-- Equality of all other coordinates, and equality of the linear value,
determines the pivot coordinate when its coefficient equals one. -/
theorem pivot_unique {d : ℕ} (c x y : Word d E) (i : Fin d) (hc : c i=1)
    (hoff : ∀ j, j≠i → x j=y j) (he : eval c x=eval c y) : x i=y i := by
  have hr : restrict i x=restrict i y := by funext j; exact hoff j.val j.property
  rw [eval_split c x i, eval_split c y i,hc,one_mul,one_mul,hr] at he
  exact add_left_cancel he

end DoubleCritical.LinearLevels

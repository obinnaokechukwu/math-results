module

public import DoubleCritical.LinearLevels

/-! # Intersections of two linear levels (§5.1).
Two forms with a triangular pair of unit/zero pivots determine the two
missing coordinates. Hence their common level injects into the other d−2
coordinates; over the three-element field this gives p/3. -/

@[expose] public section

open scoped BigOperators
namespace DoubleCritical.LinearLevels

universe u
variable {E : Type u} [Field E]

abbrev RestTwo {d : ℕ} (i j : Fin d) (E : Type u) :=
  {l : Fin d // l≠i ∧ l≠j} → E

def restrictTwo {d : ℕ} (i j : Fin d) (x : Word d E) : RestTwo i j E :=
  fun l => x l.val

/-- If a coefficient is zero at i, the equality of all remaining coordinates
except j suffices to equate the rest sum at j. -/
theorem restSum_eq_except_zero {d : ℕ} (g x y : Word d E) (i j : Fin d)
    (hzero : g i=0) (hoff : ∀ l, l≠i → l≠j → x l=y l) :
    restSum g j (restrict j x)=restSum g j (restrict j y) := by
  unfold restSum
  apply Finset.sum_congr rfl
  intro l hl
  have hlj := (Finset.mem_erase.mp hl).1
  by_cases hli : l=i
  · subst l
    simp [restrict,hzero,hlj]
  · simp [restrict,hlj,hoff l hli hlj]

theorem two_pivots_unique {d : ℕ} (c g x y : Word d E) {i j : Fin d}
    (hij : i≠j) (hci : c i=1) (hgi : g i=0) (hgj : g j=1)
    (hoff : ∀ l, l≠i → l≠j → x l=y l)
    (hc : eval c x=eval c y) (hg : eval g x=eval g y) : x=y := by
  have _ : i≠j := hij
  have hrest := restSum_eq_except_zero g x y i j hgi hoff
  have hj : x j=y j := by
    rw [eval_split g x j,eval_split g y j,hgj,one_mul,one_mul,hrest] at hg
    exact add_left_cancel hg
  have hi : x i=y i := pivot_unique c x y i hci (by
    intro l hl
    by_cases hlj : l=j
    · simpa [hlj] using hj
    · exact hoff l hl hlj) hc
  funext l
  by_cases hli : l=i
  · simpa [hli] using hi
  · by_cases hlj : l=j
    · simpa [hlj] using hj
    · exact hoff l hli hlj

theorem restrictTwo_injective_on_levels {d : ℕ} (c g : Word d E) {i j : Fin d}
    (hij : i≠j) (hci : c i=1) (hgi : g i=0) (hgj : g j=1) (a b : E) :
    Function.Injective (fun x : {x : Word d E // eval c x=a ∧ eval g x=b} =>
      restrictTwo i j x.val) := by
  intro x y he
  apply Subtype.ext
  apply two_pivots_unique c g _ _ hij hci hgi hgj
  · intro l hli hlj
    exact congrFun he ⟨l,hli,hlj⟩
  · exact x.property.1.trans y.property.1.symm
  · exact x.property.2.trans y.property.2.symm

omit [Field E] in
theorem restTwo_card {d : ℕ} [Fintype E] (i j : Fin d) (hij : i≠j) :
    Fintype.card (RestTwo i j E)=Fintype.card E^(d-2) := by
  classical
  have he : (Finset.univ.filter (fun l : Fin d => l≠i ∧ l≠j)) =
      (Finset.univ.erase i).erase j := by
    ext l
    simp [and_comm]
  have hc : Fintype.card {l : Fin d // l≠i ∧ l≠j}=d-2 := by
    rw [Fintype.card_subtype,he]
    calc
      _ = d-1-1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)]
        rw [Finset.card_erase_of_mem (Finset.mem_univ i),Finset.card_univ,Fintype.card_fin]
      _ = d-2 := Nat.sub_sub d 1 1
  rw [Fintype.card_fun,hc]

theorem two_level_card_le {d : ℕ} [Fintype E] [DecidableEq E] (c g : Word d E) {i j : Fin d}
    (hij : i≠j) (hci : c i=1) (hgi : g i=0) (hgj : g j=1) (a b : E) :
    Fintype.card {x : Word d E // eval c x=a ∧ eval g x=b} ≤ Fintype.card E^(d-2) := by
  rw [← restTwo_card i j hij]
  exact Fintype.card_le_of_injective _ (restrictTwo_injective_on_levels c g hij hci hgi hgj a b)

end DoubleCritical.LinearLevels

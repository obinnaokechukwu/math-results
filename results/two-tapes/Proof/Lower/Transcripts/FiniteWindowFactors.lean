module

public import FiniteCountAlgebra
public import UniformFiber

import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod

@[expose] public section

/-! Exact two completion factors for disjoint window lists in the data matrix. -/

namespace TwoTapes.WindowList

open scoped BigOperators

/-- The actual disjoint windows determine a joint coordinate embedding. -/
private def addressEmbedding {N l s : Nat} (a : Fin s → WindowStart N l)
    (hd : DisjointWindows a) : Fin s × Fin l ↪ Fin N where
  toFun p := (a p.1).addr p.2
  inj' := by
    rintro ⟨i,u⟩ ⟨j,v⟩ he
    have hval : (a i).val.val + u.val = (a j).val.val + v.val := congrArg Fin.val he
    have hij : i = j := by
      by_contra hne
      have hu := u.isLt
      have hv := v.isLt
      rcases hd hne with hsep | hsep <;> omega
    subst j
    have huv : u = v := Fin.ext (Nat.add_left_cancel hval)
    subst v
    rfl

/-- A fixed bank on pairwise disjoint windows factors exactly: each window
independently ranges over the bank, and unselected cells contribute
the free complement factor.  The bank itself can be a union over advice. -/
theorem count_window_bank {N l s : Nat} (a : Fin s → WindowStart N l)
    (hd : DisjointWindows a) (P : Bits l → Prop) :
    countWhere (fun x : Bits N => ∀ j, P (window (a j) x)) =
      (countWhere P) ^ s * 2 ^ (N - s * l) := by
  classical
  let ix : Fin s × Fin l ≃ Fin (s * l) := finProdFinEquiv
  let emb := addressEmbedding a hd
  let e : Fin (s * l) ↪ Fin N := ix.symm.toEmbedding.trans emb
  let Q (v : Bits (s * l)) : Prop := ∀ i, P (fun j => v (ix (i,j)))
  have hrow (x : Bits N) (i : Fin s) :
      (fun j : Fin l => restrict e x (ix (i,j))) = window (a i) x := by
    funext j
    change x (emb (ix.symm (ix (i,j)))) = x (emb (i,j))
    exact congrArg (fun r => x (emb r)) (ix.symm_apply_apply (i,j))
  have hform (x : Bits N) :
      (∀ i, P (window (a i) x)) ↔ Q (restrict e x) := by
    constructor
    · intro h i
      rw [hrow]
      exact h i
    · intro h i
      rw [← hrow x i]
      exact h i
  let splitRows : Bits (s * l) ≃ (Fin s → Bits l) :=
    (ix.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)
  let rowsEqv : {x : Bits (s * l) // Q x} ≃
      {r : Fin s → Bits l // ∀ j, P (r j)} :=
    splitRows.subtypeEquiv (fun _ => Iff.rfl)
  have hQ : countWhere Q = (countWhere P) ^ s := calc
    _ = Fintype.card {x : Bits (s * l) // Q x} := countWhere_eq_card Q _
    _ = Fintype.card {r : Fin s → Bits l // ∀ j, P (r j)} := Fintype.card_congr rowsEqv
    _ = countWhere (fun r : Fin s → Bits l => ∀ j, P (r j)) := (countWhere_eq_card _ _).symm
    _ = _ := by
      rw [countWhere_forall (fun _ : Fin s => P), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
  calc
    _ = countWhere (fun x => Q (restrict e x)) := countWhere_congr hform
    _ = countWhere Q * 2 ^ (N - s * l) :=
      countWhere_constant_fibers (restrict e) Q _ (count_restrict_fiber e)
    _ = _ := by rw [hQ]

/-- Selecting one word of the data matrix leaves all the other words free. -/
theorem count_one_word {κ N : Nat} (i : Fin κ) (P : Bits N → Prop) :
    countWhere (fun x : Fin κ → Bits N => P (x i)) =
      countWhere P * 2 ^ ((κ - 1) * N) := by
  classical
  let Q (j : Fin κ) (w : Bits N) : Prop := j = i → P w
  have hproj (x : Fin κ → Bits N) : P (x i) ↔ (∀ j, Q j (x j)) := by
    constructor
    · intro hx j hj
      subst j
      exact hx
    · intro hx
      exact hx i rfl
  have hbits : Fintype.card (Bits N) = 2 ^ N := by
    change Fintype.card (Fin N → Bool) = _
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  let v (j : Fin κ) : Nat := if j = i then countWhere P else 2 ^ N
  have hv (j : Fin κ) : countWhere (Q j) = v j := by
    by_cases hji : j = i
    · subst j
      change countWhere (Q i) = (if i = i then countWhere P else 2 ^ N)
      rw [ite_eq_left rfl]
      exact countWhere_congr fun _ => ⟨fun h => h rfl, fun h _ => h⟩
    · change countWhere (Q j) = (if j = i then countWhere P else 2 ^ N)
      rw [ite_eq_right hji]
      calc
        _ = countWhere (fun _ : Bits N => True) :=
          countWhere_congr fun _ => ⟨fun _ => trivial, fun _ h => False.elim (hji h)⟩
        _ = _ := countWhere_true.trans hbits
  have herase : (∏ j ∈ (Finset.univ : Finset (Fin κ)).erase i, v j) =
      (2 ^ N) ^ (κ - 1) := calc
    _ = ∏ _j ∈ (Finset.univ : Finset (Fin κ)).erase i, (2 : Nat) ^ N := by
      apply Finset.prod_congr rfl
      intro j hj
      exact ite_eq_right (Finset.mem_erase.mp hj).1
    _ = _ := by
      rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
  calc
    _ = countWhere (fun x : Fin κ → Bits N => ∀ j, Q j (x j)) := countWhere_congr hproj
    _ = ∏ j : Fin κ, countWhere (Q j) := countWhere_forall Q
    _ = ∏ j : Fin κ, v j := Finset.prod_congr rfl fun j _ => hv j
    _ = (∏ j ∈ (Finset.univ : Finset (Fin κ)).erase i, v j) * v i :=
      (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm
    _ = _ := by
      rw [herase]
      have hi : v i = countWhere P := ite_eq_left rfl
      rw [hi, ← Nat.pow_mul, Nat.mul_comm N (κ - 1)]
      exact Nat.mul_comm _ _

end TwoTapes.WindowList

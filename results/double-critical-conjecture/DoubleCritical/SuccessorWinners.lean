module

public import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

/-! §4 report retention on a finite cyclic index alphabet. Kept labels are
all reported labels, not just a selected subfamily of them. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

def cyclicSucc {ell : ℕ} (i : Fin ell) : Fin ell :=
  ⟨(i.val+1)%ell,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def cyclicPred {ell : ℕ} (i : Fin ell) : Fin ell :=
  if h : i.val = 0 then ⟨ell-1, by have := i.isLt; omega⟩
  else ⟨i.val-1, by have := i.isLt; omega⟩

theorem cyclicSucc_pred {ell : ℕ} (i : Fin ell) : cyclicSucc (cyclicPred i)=i := by
  apply Fin.ext
  unfold cyclicPred
  split
  · rename_i h
    change (ell-1+1)%ell=i.val
    have he : ell-1+1=ell := by have := i.isLt; omega
    rw [he,Nat.mod_self,h]
  · rename_i h
    change (i.val-1+1)%ell=i.val
    have he : i.val-1+1=i.val := by omega
    rw [he,Nat.mod_eq_of_lt i.isLt]

theorem cyclicSucc_ne_self {ell : ℕ} (h : 2≤ell) (i : Fin ell) :
    cyclicSucc i ≠ i := by
  intro e
  have ev : (i.val+1)%ell=i.val := congrArg Fin.val e
  by_cases k : i.val+1<ell
  · rw [Nat.mod_eq_of_lt k] at ev
    omega
  · have hi : i.val+1=ell := by have := i.isLt; omega
    rw [hi,Nat.mod_self] at ev
    omega

theorem cyclicPred_ne_succ {ell : ℕ} (h : 3≤ell) (i : Fin ell) :
    cyclicPred i ≠ cyclicSucc i := by
  intro e
  have ev := congrArg Fin.val e
  unfold cyclicPred cyclicSucc at ev
  split at ev
  · rename_i h0
    change ell-1=(i.val+1)%ell at ev
    rw [h0] at ev
    rw [Nat.mod_eq_of_lt (by omega : 0+1<ell)] at ev
    omega
  · rename_i hn
    change i.val-1=(i.val+1)%ell at ev
    by_cases k : i.val+1<ell
    · rw [Nat.mod_eq_of_lt k] at ev
      omega
    · have hi : i.val+1=ell := by have := i.isLt; omega
      rw [hi,Nat.mod_self] at ev
      omega

/-- A nonempty successor-closed subset of a cyclic alphabet contains
every index. We explicitly walk from a given index to any other index,
so no primitivity or cyclic group axiom is necessary. -/
theorem cyclic_closed_all {ell : ℕ} (P : Fin ell → Prop)
    (x : Fin ell) (hx : P x)
    (hnext : ∀ i, P i → P (cyclicSucc i)) : ∀ i, P i := by
  have hp : 0<ell := Nat.zero_lt_of_lt x.isLt
  have walk : ∀ k : ℕ, P ⟨(x.val+k)%ell,Nat.mod_lt _ hp⟩ := by
    intro k
    induction k with
    | zero =>
      have e : (⟨(x.val+0)%ell,Nat.mod_lt _ hp⟩ : Fin ell)=x := by
        apply Fin.ext
        simp [Nat.mod_eq_of_lt x.isLt]
      exact e.symm ▸ hx
    | succ k ih =>
      have h := hnext _ ih
      have e : cyclicSucc (⟨(x.val+k)%ell,Nat.mod_lt _ hp⟩ : Fin ell) =
          ⟨(x.val+(k+1))%ell,Nat.mod_lt _ hp⟩ := by
        apply Fin.ext
        change (((x.val+k)%ell)+1)%ell=(x.val+(k+1))%ell
        rw [Nat.mod_add_mod,Nat.add_assoc]
      exact e ▸ h
  intro i
  let k := ell-x.val+i.val
  have he : (⟨(x.val+k)%ell,Nat.mod_lt _ hp⟩ : Fin ell)=i := by
    apply Fin.ext
    change (x.val+k)%ell=i.val
    have hdate : x.val+k=ell+i.val := by dsimp [k]; have := x.isLt; omega
    rw [hdate,Nat.add_mod_left,Nat.mod_eq_of_lt i.isLt]
  exact he ▸ walk k

def Kept {L : Type*} {b ell : ℕ} (r : Fin b → L × Fin ell) (g : Fin b) : Prop :=
  ¬ ∃ h : Fin b, r h=((r g).1,cyclicSucc (r g).2)

/-- Since the successor orbit has ell indices but there are only b
groups, at least one occurrence of each reported label is kept. -/
theorem exists_kept_label {L : Type*} {b ell : ℕ} (r : Fin b → L × Fin ell)
    (hbl : b<ell) (l : L) (hex : ∃ g, (r g).1=l) :
    ∃ g, (r g).1=l ∧ Kept r g := by
  classical
  by_contra hnone
  let Occ := fun i : Fin ell => ∃ g : Fin b, r g=(l,i)
  obtain ⟨g,hg⟩ := hex
  have ho : Occ (r g).2 := ⟨g,Prod.ext hg rfl⟩
  have step : ∀ i, Occ i → Occ (cyclicSucc i) := by
    intro i hi
    obtain ⟨g,hg⟩ := hi
    have hfirst : (r g).1=l := congrArg Prod.fst hg
    have hs : ¬ Kept r g := fun hk => hnone ⟨g,hfirst,hk⟩
    unfold Kept at hs
    obtain ⟨j,hj⟩ := Classical.not_not.mp hs
    exact ⟨j,by simpa [hg] using hj⟩
  have hall := cyclic_closed_all Occ (r g).2 ho step
  let S := (Finset.univ : Finset (Fin b)).image (fun k => (r k).2)
  have hsub : (Finset.univ : Finset (Fin ell)) ⊆ S := by
    intro i _
    obtain ⟨k,hk⟩ := hall i
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,congrArg Prod.snd hk⟩
  have hcard : ell≤S.card := by simpa using Finset.card_le_card hsub
  have hcard' : S.card≤b := by
    simpa [S] using (Finset.card_image_le (s := (Finset.univ : Finset (Fin b))) (f := fun k => (r k).2))
  omega

/-- At a word where only the distinguished group reports (l,i) and
every competing l has predecessor index, that group is kept and every
other occurrence of l is suppressed. -/
theorem isolated_index {L : Type*} {b ell : ℕ} (r : Fin b → L × Fin ell)
    (he : 3≤ell) (g : Fin b) (l : L) (i : Fin ell)
    (hg : r g=(l,i))
    (hother : ∀ k, k≠g → (r k).1=l → r k=(l,cyclicPred i)) :
    Kept r g ∧ ∀ k, k≠g → (r k).1=l → ¬ Kept r k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := h
    have hk' : r k=(l,cyclicSucc i) := by simpa [hg] using hk
    by_cases eq : k=g
    · subst k
      rw [hg] at hk'
      exact cyclicSucc_ne_self (by omega) i (congrArg Prod.snd hk').symm
    · have hl : (r k).1=l := congrArg Prod.fst hk'
      have hp := hother k eq hl
      exact cyclicPred_ne_succ he i (congrArg Prod.snd (hp.symm.trans hk'))
  · intro k hkg hl hk
    apply hk
    refine ⟨g,?_⟩
    rw [hother k hkg hl,cyclicSucc_pred]
    exact hg

end DoubleCritical.ProductIsolation

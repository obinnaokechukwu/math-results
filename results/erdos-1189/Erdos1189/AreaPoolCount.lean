module
public import Erdos1189.IntegerPolynomialCore
public import Erdos1189.Extension
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Ordered pools of actual integer moduli, with true digit-support
geometry. The pool index is recoverable as the latest digit. No
covering assignment or choice of subsets is counted as a separate
modulus set. -/
structure AreaPoolSchedule (N m:ℕ) where
  digit : Fin m→Digit N
  injective : Function.Injective digit
  pool : Fin m→Finset ℕ
  pool_valid : ∀ j r,r∈pool j→2≤r∧r∣N
  last_mem : ∀ j r,r∈pool j→digit j∈modulusSupport N r
  earlier : ∀ j r,r∈pool j→∀ x∈modulusSupport N r,
    ∃ k:Fin m,k.val≤j.val∧digit k=x
  terminal : Finset ℕ
  terminal_valid : ∀ r∈terminal,2≤r∧r∣N
  terminal_disjoint : ∀ j,Disjoint terminal (pool j)
  terminal_reaches : ∀ j,∃ r∈terminal,digit j∈modulusSupport N r
  oldSupport : ℕ→Finset (Digit N)
  old_exact : ∀ r∈terminal,∀ i, i∈oldSupport r↔
    i∈modulusSupport N r∧∀ j,digit j≠i
  terminal_irreducible : RowIrreducible (digitAlphabet N) oldSupport terminal

def AreaPoolSchedule.choiceRoster {N m:ℕ} (A:AreaPoolSchedule N m) (j:Fin m) :
    Finset (Finset ℕ) := (A.pool j).powersetCard (digitAlphabet N (A.digit j)-1)

noncomputable def AreaPoolSchedule.extension {N m:ℕ} (A:AreaPoolSchedule N m)
    (c:∀ j,↥(A.choiceRoster j)) : AuxiliaryExtension (digitAlphabet N) (modulusSupport N) m :=
  { digit:=A.digit
    injective:=A.injective
    rows:=fun j=>(c j).val
    card_rows:=fun j=>(mem_powersetCard.mp (c j).property).2
    last_mem:=fun j r hr=>A.last_mem j r ((mem_powersetCard.mp (c j).property).1 hr)
    earlier:=fun j r hr=>A.earlier j r ((mem_powersetCard.mp (c j).property).1 hr)
    terminal:=A.terminal
    oldSupport:=A.oldSupport
    disjoint_terminal:=fun j=>(A.terminal_disjoint j).mono_right (mem_powersetCard.mp (c j).property).1
    old_exact:=A.old_exact
    reaches:=fun j=>Or.inl (A.terminal_reaches j) }

theorem AreaPoolSchedule.pool_disjoint {N m:ℕ} (A:AreaPoolSchedule N m)
    {i j:Fin m} (hne:i≠j) : Disjoint (A.pool i) (A.pool j) := by
  apply disjoint_left.mpr
  intro r hi hj
  obtain ⟨k,hk,he⟩:=A.earlier j r hj _ (A.last_mem i r hi)
  obtain ⟨l,hl,hf⟩:=A.earlier i r hi _ (A.last_mem j r hj)
  have hk' := A.injective he
  have hl' := A.injective hf
  subst k l
  exact hne (Fin.ext (Nat.le_antisymm hk hl))

theorem AreaPoolSchedule.extension_readback {N m:ℕ} (A:AreaPoolSchedule N m)
    (c:∀ j,↥(A.choiceRoster j)) (j:Fin m) :
    (A.extension c).enlarged∩A.pool j=(c j).val := by
  classical
  apply Subset.antisymm
  · intro r hr
    obtain ⟨hrE,hrP⟩:=mem_inter.mp hr
    rcases mem_union.mp hrE with ht|hh
    · exact False.elim (disjoint_left.mp (A.terminal_disjoint j) ht hrP)
    · obtain ⟨i,_,hi⟩:=mem_biUnion.mp hh
      change r∈(c i).val at hi
      have hiP: r∈A.pool i:=(mem_powersetCard.mp (c i).property).1 hi
      have he:i=j:=by
        by_contra hn
        exact disjoint_left.mp (A.pool_disjoint hn) hiP hrP
      subst i
      exact hi
  · intro r hr
    exact mem_inter.mpr ⟨mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨j,mem_univ _,hr⟩)),
      (mem_powersetCard.mp (c j).property).1 hr⟩

theorem AreaPoolSchedule.extension_valid {N m:ℕ} (A:AreaPoolSchedule N m)
    (c:∀ j,↥(A.choiceRoster j)) :
    ∀ r∈(A.extension c).enlarged,2≤r∧r∣N := by
  intro r hr
  rcases mem_union.mp hr with ht|hh
  · exact A.terminal_valid r ht
  · obtain ⟨j,_,hj⟩:=mem_biUnion.mp hh
    exact A.pool_valid j r ((mem_powersetCard.mp (c j).property).1 hj)

theorem AreaPoolSchedule.extension_card {N m:ℕ} (A:AreaPoolSchedule N m)
    (c:∀ j,↥(A.choiceRoster j)) :
    (A.extension c).enlarged.card=A.terminal.card+∑ j:Fin m,(digitAlphabet N (A.digit j)-1) := by
  classical
  let E:=A.extension c
  have hDis:Disjoint E.terminal (univ.biUnion E.rows):=by
    apply disjoint_left.mpr
    intro r hr hb
    obtain ⟨j,_,hj⟩:=mem_biUnion.mp hb
    exact disjoint_left.mp (E.disjoint_terminal j) hr hj
  have hPair:Set.PairwiseDisjoint (↑(univ:Finset (Fin m))) E.rows:=by
    intro i _ j _ hne
    apply disjoint_left.mpr
    intro r hi hj
    exact hne (E.toAuxiliarySchedule.row_group_unique hi hj)
  change (E.terminal∪univ.biUnion E.rows).card=_
  rw [card_union_of_disjoint hDis,card_biUnion hPair]
  congr 1
  exact sum_congr rfl (fun j _=>E.card_rows j)

/-- Actual independent choices at each ordered segment yield distinct
irreducible sets and the precise product of binomial counts. -/
theorem area_pool_count {N m:ℕ} (hN:0<N) (A:AreaPoolSchedule N m) :
    (∏ j:Fin m,Nat.choose (A.pool j).card (digitAlphabet N (A.digit j)-1))
      ≤enumeratedI (A.terminal.card+∑ j:Fin m,(digitAlphabet N (A.digit j)-1)) := by
  classical
  let k:=A.terminal.card+∑ j:Fin m,(digitAlphabet N (A.digit j)-1)
  let f:(∀ j,↥(A.choiceRoster j))→↥(irreducibleRoster k):=fun c=>
    let S:=(A.extension c).enlarged
    have hv:ValidModuli S:=fun r hr=>(A.extension_valid c r hr).1
    have hd:∀ r∈S,r∣N:=fun r hr=>(A.extension_valid c r hr).2
    have hI:Irreducible S:=
      ((primeDigitEncoding S N hv hN hd).irreducible_iff hv Subset.rfl).mpr
        (extend_irreducible (A.extension c) (digitAlphabet_ge_two N) A.terminal_irreducible)
    ⟨S,(irreducibleRoster_spec k S).mpr ⟨hI,A.extension_card c⟩⟩
  have hf:Function.Injective f:=by
    intro c d he
    have he' : (A.extension c).enlarged=(A.extension d).enlarged:=congrArg Subtype.val he
    funext j
    apply Subtype.ext
    rw [←A.extension_readback c j,←A.extension_readback d j,he']
  have h:=Fintype.card_le_of_injective f hf
  rw [Fintype.card_pi] at h
  have hJ (j:Fin m) : Fintype.card ↥(A.choiceRoster j)=Nat.choose (A.pool j).card (digitAlphabet N (A.digit j)-1) := by
    rw [Fintype.card_coe,AreaPoolSchedule.choiceRoster,card_powersetCard]
  simp_rw [hJ] at h
  rw [Fintype.card_coe] at h
  change _≤(irreducibleRoster k).card
  exact h

end Erdos1189

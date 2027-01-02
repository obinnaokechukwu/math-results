module
public import Erdos1189.AreaOrderPoolSchedule
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Two distinct actual rows on one binary coordinate form a terminal
irreducible list, including arbitrary reassignment of any proper subset. -/
theorem area_binary_pair {ι ρ:Type*} [DecidableEq ι] [DecidableEq ρ]
    (p:ι→ℕ) (hp:∀ i,2≤p i) (t:ι) (ht:p t=2) {a b:ρ} (hne:a≠b) :
    RowIrreducible p (fun _ :ρ=>({t}:Finset ι)) {a,b} := by
  let A:ρ→Word p:=fun r i=>⟨if r=a then 0 else 1,by split <;> have :=hp i <;> omega⟩
  apply (rowIrreducible_iff_erase _ _).mpr
  constructor
  · refine ⟨A,?_⟩
    intro w
    have htval:(w t).val=0∨(w t).val=1:=by
      have hh: (w t).val<p t:=(w t).isLt
      omega
    rcases htval with h0|h1
    · refine ⟨a,mem_insert_self _ _,?_⟩
      intro i hi
      have he:i=t:=mem_singleton.mp hi
      subst i
      exact Fin.ext (by simp [A,h0])
    · refine ⟨b,mem_insert_of_mem (mem_singleton_self _),?_⟩
      intro i hi
      have he:i=t:=mem_singleton.mp hi
      subst i
      exact Fin.ext (by simp [A,h1,hne.symm])
  · intro r hr hcov
    obtain ⟨F,hF⟩:=hcov
    obtain ⟨s,hs⟩:=rowCoverable_nonempty hp ⟨F,hF⟩
    let w:Word p:=fun i=>⟨if (F s i).val=0 then 1 else 0,by split <;> have :=hp i <;> omega⟩
    obtain ⟨r',hr',h'⟩:=hF w
    have hcard:(({a,b}:Finset ρ).erase r).card=1:=by
      rw [card_erase_of_mem hr,card_insert_of_notMem (by simpa using hne),card_singleton]
    have hEq: r'=s:=by
      have hh:({s,r'}:Finset ρ)⊆({a,b}:Finset ρ).erase r:=by
        intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl <;> assumption
      by_contra hn
      have hle:=card_le_card hh
      rw [card_insert_of_notMem (by simpa using Ne.symm hn),card_singleton,hcard] at hle
      omega
    subst r'
    have hh:=congrArg Fin.val (h' t (mem_singleton_self _))
    change (if (F s t).val=0 then 1 else 0)=(F s t).val at hh
    split at hh <;> omega

def primeOrderTerminalRow {m:ℕ} (p:Fin m→ℕ) : ℕ := 2^(primeOrderCount p m 2+1)

theorem primeOrderTerminalRow_valid {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime) :
    2≤primeOrderTerminalRow p∧primeOrderTerminalRow p∣primeOrderPeriod p := by
  unfold primeOrderTerminalRow
  constructor
  · rw [pow_succ]
    have hh:=Nat.mul_le_mul_right 2 (show 1≤(2:ℕ)^primeOrderCount p m 2 from Nat.pow_pos (by decide))
    simpa using hh
  · apply (Nat.prime_two.pow_dvd_iff_le_factorization (primeOrderPeriod_pos p hp).ne').mpr
    rw [primeOrderPeriod_factorization p hp,ite_eq_left rfl]

theorem primeOrderTerminal_distinct {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime)
    (hOdd:∃ i,p i≠2) : primeOrderTerminalRow p≠primeOrderPeriod p := by
  obtain ⟨i,hi⟩:=hOdd
  intro he
  have hh:=congrArg (fun N:ℕ=>N.factorization (p i)) he
  have h0: (primeOrderTerminalRow p).factorization (p i)=0:=by
    unfold primeOrderTerminalRow
    rw [Nat.Prime.factorization_pow Nat.prime_two,Finsupp.single_apply]
    simp [hi]
  rw [h0,primeOrderPeriod_factorization p hp,ite_eq_right hi,add_zero] at hh
  have hL:=primeOrderCount_mono p (show i.val+1≤m from i.isLt) (p i)
  rw [primeOrderCount_succ,ite_eq_left rfl] at hL
  omega

theorem primeOrderTerminal_mem {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime)
    (r:ℕ) (hr:r∈({primeOrderTerminalRow p,primeOrderPeriod p}:Finset ℕ)) :
    primeOrderTerminalDigit p hp∈modulusSupport (primeOrderPeriod p) r := by
  apply (mem_modulusSupport _ _ _).mpr
  change primeOrderTerminalRow p∣r
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl
  · exact dvd_rfl
  · exact (primeOrderTerminalRow_valid p hp).2

noncomputable def primeOrderAreaSchedule {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime)
    (hOdd:∃ i,p i≠2) : AreaPoolSchedule (primeOrderPeriod p) m where
  digit:=primeOrderDigit p hp
  injective:=primeOrderDigit_injective p hp
  pool:=primeOrderPool p
  pool_valid:=fun i r hr=>primeOrderPool_valid p hp i hr
  last_mem:=fun i r hr=>primeOrderPool_last_mem p hp i hr
  earlier:=fun i r hr x hx=>primeOrderPool_earlier p hp i hr x hx
  terminal:={primeOrderTerminalRow p,primeOrderPeriod p}
  terminal_valid:=by
    intro r hr
    simp only [mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact primeOrderTerminalRow_valid p hp
    · exact ⟨(primeOrderTerminalRow_valid p hp).1.trans
        (Nat.le_of_dvd (primeOrderPeriod_pos p hp) (primeOrderTerminalRow_valid p hp).2),dvd_rfl⟩
  terminal_disjoint:=by
    intro i
    apply disjoint_left.mpr
    intro r ht hr
    obtain ⟨j,_,hj⟩:=primeOrderPool_earlier p hp i hr _
      (primeOrderTerminal_mem p hp r ht)
    exact primeOrderTerminalDigit_not_aux p hp j hj
  terminal_reaches:=by
    intro j
    refine ⟨primeOrderPeriod p,mem_insert_of_mem (mem_singleton_self _),?_⟩
    apply (mem_modulusSupport _ _ _).mpr
    exact ((digit_prime _ _).pow_dvd_iff_le_factorization (primeOrderPeriod_pos p hp).ne').mpr
      (digitLevel_le _ _)
  oldSupport:=fun _=>{primeOrderTerminalDigit p hp}
  old_exact:=by
    intro r hr x
    constructor
    · intro hx
      have he:x=primeOrderTerminalDigit p hp:=mem_singleton.mp hx
      subst x
      exact ⟨primeOrderTerminal_mem p hp r hr,primeOrderTerminalDigit_not_aux p hp⟩
    · rintro ⟨_,hx⟩
      rcases primeOrderDigit_complete p hp x with h|⟨j,hj⟩
      · exact mem_singleton.mpr h
      · exact False.elim (hx j hj)
  terminal_irreducible:=area_binary_pair (digitAlphabet (primeOrderPeriod p))
    (digitAlphabet_ge_two _) (primeOrderTerminalDigit p hp) rfl (primeOrderTerminal_distinct p hp hOdd)

/-- Exact finite lower count from the literal ordered prime sequence
with the final extra binary digit and two distinct terminal rows. -/
theorem prime_order_area_count {m:ℕ} (p:Fin m→ℕ) (hp:∀ i,(p i).Prime)
    (hOdd:∃ i,p i≠2) :
    (∏ j:Fin m,Nat.choose (primeOrderMultiplier p j).divisors.card (p j-1))
      ≤ enumeratedI (2+∑ j:Fin m,(p j-1)) := by
  let A:=primeOrderAreaSchedule p hp hOdd
  have h:=area_pool_count (primeOrderPeriod_pos p hp) A
  have hT:A.terminal.card=2:=by
    change ({primeOrderTerminalRow p,primeOrderPeriod p}:Finset ℕ).card=2
    rw [card_insert_of_notMem (by simpa using primeOrderTerminal_distinct p hp hOdd),card_singleton]
  have hJ (j:Fin m):(A.pool j).card=(primeOrderMultiplier p j).divisors.card:=
    primeOrderPool_card p hp j
  have hp' (j:Fin m):digitAlphabet (primeOrderPeriod p) (A.digit j)=p j:=rfl
  simp_rw [hT,hJ,hp'] at h
  exact h

end Erdos1189

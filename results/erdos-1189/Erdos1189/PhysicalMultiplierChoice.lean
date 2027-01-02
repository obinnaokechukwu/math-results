module
public import Erdos1189.ModulusIdentity
public import Mathlib.Data.Fintype.Card
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

theorem basePeriod_eq_valid (Y:ℕ) :
    basePeriod Y=commonPeriod (Finset.Icc 2 Y) := by
  apply Nat.dvd_antisymm
  · apply period_dvd
    intro n hn
    have h:=Finset.mem_Icc.mp hn
    by_cases he:n=1
    · simp [he]
    · exact modulus_dvd_period (Finset.mem_Icc.mpr ⟨by omega,h.2⟩)
  · apply period_dvd
    intro n hn
    have h:=Finset.mem_Icc.mp hn
    exact dvd_basePeriod (by omega) h.2

/-- Every prime dividing an actual base-period multiplier is indeed
one of the earlier small primes through Y. -/
theorem base_divisor_prime_le {Y d p:ℕ} (hd:d∣basePeriod Y)
    (hp:p∈d.primeFactors) : p≤Y := by
  have hpd:p∣basePeriod Y:=(Nat.dvd_of_mem_primeFactors hp).trans hd
  rw [basePeriod_eq_valid] at hpd
  have hS:ValidModuli (Finset.Icc 2 Y):=fun n hn=>(Finset.mem_Icc.mp hn).1
  have h1:p^1∣commonPeriod (Finset.Icc 2 Y):=by simpa using hpd
  obtain ⟨n,hn,hpn⟩:=primePow_dvd_period_find _ hS (Nat.prime_of_mem_primeFactors hp)
    (by decide : 0<1) h1
  have hpn':p∣n:=by simpa using hpn
  exact (Nat.le_of_dvd (by have h:=hS n hn;omega) hpn').trans
    (Finset.mem_Icc.mp hn).2

theorem boundedBaseDivisors_prime_le {Y X d p:ℕ}
    (hd:d∈boundedBaseDivisors Y X) (hp:p∈d.primeFactors) : p≤Y :=
  base_divisor_prime_le (Finset.mem_filter.mp hd).2 hp

/-- Choose exactly the requested number of distinct permitted
multipliers while preserving every mandatory one. -/
theorem extend_mandatory_multipliers (A M:Finset ℕ) (k:ℕ)
    (hM:M⊆A) (hk:M.card≤k) (hkA:k≤A.card) :
    ∃ T:Finset ℕ,M⊆T ∧ T⊆A ∧ T.card=k := by
  have hdiff:k-M.card≤(A\M).card:=by
    rw [Finset.card_sdiff_of_subset hM]
    omega
  obtain ⟨U,hU,hcard⟩:=Finset.exists_subset_card_eq hdiff
  have hdisj:Disjoint M U:=by
    apply Finset.disjoint_left.mpr
    intro p hpM hpU
    exact (Finset.mem_sdiff.mp (hU hpU)).2 hpM
  refine ⟨M∪U,Finset.subset_union_left,?_ ,?_⟩
  · exact Finset.union_subset hM (hU.trans Finset.sdiff_subset)
  · rw [Finset.card_union_of_disjoint hdisj,hcard]
    omega

/-- A new optional prime gets p−1 distinct base multipliers, or,
if the earlier optional prime must be inspected, p−2 base
multipliers and that exact predecessor. The predecessor cannot
duplicate a base multiplier. -/
theorem optional_multiplier_choice (Y X p:ℕ) (hp:p.Prime) (hpY:Y<p)
    (hSupply:p-1≤(boundedBaseDivisors Y X).card)
    (prev:Option ℕ)
    (hPrev:∀ q,prev=some q→q.Prime ∧ Y<q ∧ q<p) :
    ∃ M:Finset ℕ,M.card=p-1 ∧
      (∀ q∈M,0<q ∧ (q∈boundedBaseDivisors Y X ∨ prev=some q) ∧
        ∀ r∈q.primeFactors,r<p) ∧
      (∀ q,prev=some q→q∈M) := by
  classical
  have hbase (q:ℕ) (hq:q∈boundedBaseDivisors Y X):
      0<q ∧ ∀ r∈q.primeFactors,r<p :=
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1,
      fun r hr=>(boundedBaseDivisors_prime_le hq hr).trans_lt hpY⟩
  cases prev with
  | none=>
    obtain ⟨M,hM,hc⟩:=Finset.exists_subset_card_eq hSupply
    exact ⟨M,hc,fun q hq=>⟨(hbase q (hM hq)).1,Or.inl (hM hq),(hbase q (hM hq)).2⟩,
      by simp⟩
  | some q=>
    have hq:=hPrev q rfl
    have hn:q∉boundedBaseDivisors Y X:=by
      intro h
      exact (not_le_of_gt hq.2.1) (boundedBaseDivisors_prime_le h hq.1.mem_primeFactors_self)
    have hh:p-2≤(boundedBaseDivisors Y X).card:=by omega
    obtain ⟨T,hT,hc⟩:=Finset.exists_subset_card_eq hh
    have hqT:q∉T:=fun h=>hn (hT h)
    refine ⟨insert q T,?_ ,?_ ,?_⟩
    · rw [Finset.card_insert_of_notMem hqT,hc]
      have h:=hp.two_le
      omega
    · intro r hr
      rcases Finset.mem_insert.mp hr with hr|hr
      · subst r
        exact ⟨hq.1.pos,Or.inr rfl,fun r' hr'=> (Nat.le_of_mem_primeFactors hr').trans_lt hq.2.2⟩
      · exact ⟨(hbase r (hT hr)).1,Or.inl (hT hr),(hbase r (hT hr)).2⟩
    · intro r hr
      have he:q=r:=Option.some.inj hr
      subst r
      exact Finset.mem_insert_self _ _

end Erdos1189

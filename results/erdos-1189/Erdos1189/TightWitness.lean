module
public import Erdos1189.TightAuxiliaryRows
public import Erdos1189.Extension
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Actual terminal lcm and auxiliary groups, in the original modulus
coordinates. The condition that the terminal row is distinct is explicit. -/
noncomputable def tightExtension (N : ℕ) (hN : N≠0)
    (hTop : ∀ i : Digit N,N∉tightAuxRows N i) :
    AuxiliaryExtension (digitAlphabet N) (modulusSupport N) (digitLocations N).card where
  digit := tightDigitOrder N
  injective := tightDigitOrder_injective N
  rows := fun j=>tightAuxRows N (tightDigitOrder N j)
  card_rows := fun j=>tightAuxRows_card N (tightDigitOrder N j)
  last_mem := fun j _ h=>tightAuxRows_support_self N (tightDigitOrder N j) h
  earlier := by
    intro j r hr i hi
    obtain ⟨k,rfl⟩:=tightDigitOrder_surjective N i
    exact ⟨k,tightDigitOrder_index_le N k j (tightAuxRows_support_earlier N _ _ hr hi),rfl⟩
  terminal := {N}
  oldSupport := fun _=>∅
  disjoint_terminal := by
    intro j
    exact Finset.disjoint_left.mpr (fun r hr hm=>hTop (tightDigitOrder N j) ((Finset.mem_singleton.mp hr) ▸ hm))
  old_exact := by
    intro r _ i
    constructor
    · simp
    · rintro ⟨_,h⟩
      obtain ⟨j,hj⟩:=tightDigitOrder_surjective N i
      exact (h j hj).elim
  reaches := by
    intro j
    refine Or.inl ⟨N,Finset.mem_singleton_self _,?_⟩
    exact (mem_modulusSupport N N _).mpr (((digit_prime N _).pow_dvd_iff_le_factorization hN).mpr (digitLevel_le N _))

/-- One empty-support terminal row is irreducible, including all
possible reassignments and deletions. -/
theorem empty_terminal_irreducible (N : ℕ) :
    RowIrreducible (digitAlphabet N) (fun _ : ℕ=> (∅:Finset (Digit N))) {N} := by
  apply (rowIrreducible_iff_erase _ _).mpr
  refine ⟨⟨fun _=>zeroWord (digitAlphabet N) (digitAlphabet_ge_two N),?_⟩,?_⟩
  · intro w
    refine ⟨N,Finset.mem_singleton_self _,?_⟩
    simp [RowHits]
  · intro r hr h
    have he : r=N:=Finset.mem_singleton.mp hr
    subst r
    have hne := rowCoverable_nonempty (digitAlphabet_ge_two N) h
    simp at hne

/-- The genuine finite tight lower witness exists whenever N contains the
smaller multipliers and differs from the auxiliary rows. No classification
assumption is used; irreducibility is the proved ordered extension theorem. -/
theorem tight_witness (N : ℕ) (hN : 2≤N)
    (hSmall : ∀ i : Digit N,∀ d,1≤d→d<digitAlphabet N i→d∣N)
    (hTop : ∀ i : Digit N,N∉tightAuxRows N i) :
    ∃ S : Finset ℕ, Irreducible S ∧ commonPeriod S=N ∧
      S.card=primePowerCost N+1 ∧
      reciprocalWeight S=(N:ℚ)⁻¹+∑ i:Digit N,
        ((digitAlphabet N i^digitLevel N i:ℕ):ℚ)⁻¹*harmonic (digitAlphabet N i-1) := by
  classical
  let E:=tightExtension N (by omega) hTop
  let S:=E.enlarged
  let R:=Finset.univ.biUnion E.rows
  have hS : ValidModuli S := by
    intro n hn
    rcases Finset.mem_union.mp hn with hn|hn
    · have he : n=N:=Finset.mem_singleton.mp hn
      exact he.symm ▸ hN
    · obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp hn
      exact tightAuxRows_valid N (E.digit j) hj
  have hD : ∀ n∈S,n∣N := by
    intro n hn
    rcases Finset.mem_union.mp hn with hn|hn
    · exact (Finset.mem_singleton.mp hn).symm ▸ (dvd_rfl : N∣N)
    · obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp hn
      exact tightAuxRows_dvd N (by omega) (E.digit j) (hSmall (E.digit j)) hj
  have hI : Irreducible S :=
    ((primeDigitEncoding S N hS (by omega) hD).irreducible_iff hS Finset.Subset.rfl).mpr
      (extend_irreducible E (digitAlphabet_ge_two N) (empty_terminal_irreducible N))
  have hTopS : N∈S := Finset.mem_union.mpr (Or.inl (Finset.mem_singleton_self _))
  have hPeriod : commonPeriod S=N := Nat.dvd_antisymm (period_dvd hD) (modulus_dvd_period hTopS)
  have hDis : Disjoint E.terminal R := by
    refine Finset.disjoint_left.mpr ?_
    intro n hn hm
    obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp hm
    exact Finset.disjoint_left.mp (E.disjoint_terminal j) hn hj
  have hRowsDis : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (digitLocations N).card))) E.rows := by
    intro a _ b _ hab
    refine Finset.disjoint_left.mpr ?_
    intro n ha hb
    exact hab (E.toAuxiliarySchedule.row_group_unique ha hb)
  let e : Fin (digitLocations N).card ≃ Digit N:=Equiv.ofBijective (tightDigitOrder N)
    ⟨tightDigitOrder_injective N,tightDigitOrder_surjective N⟩
  have hc : ∑ j : Fin (digitLocations N).card, (digitAlphabet N (E.digit j)-1)=primePowerCost N := by
    rw [←digitCost_univ N]
    exact Fintype.sum_equiv e _ _ (fun _=>rfl)
  have hCard : S.card=primePowerCost N+1 := by
    change (E.terminal∪R).card=primePowerCost N+1
    rw [Finset.card_union_of_disjoint hDis,Finset.card_biUnion hRowsDis]
    rw [Finset.sum_congr rfl (fun j _=>E.card_rows j),hc]
    change 1+primePowerCost N=primePowerCost N+1
    omega
  have hw : reciprocalWeight S=(N:ℚ)⁻¹+∑ i:Digit N,
      ((digitAlphabet N i^digitLevel N i:ℕ):ℚ)⁻¹*harmonic (digitAlphabet N i-1) := by
    change reciprocalWeight (E.terminal∪R)=_
    unfold reciprocalWeight
    rw [Finset.sum_union hDis,Finset.sum_biUnion hRowsDis]
    change (∑ n ∈ ({N}:Finset ℕ),(n:ℚ)⁻¹)+(∑ j:Fin (digitLocations N).card,reciprocalWeight (E.rows j))=_
    rw [Finset.sum_singleton]
    congr 1
    calc
      _=∑ j:Fin (digitLocations N).card,((digitAlphabet N (E.digit j)^digitLevel N (E.digit j):ℕ):ℚ)⁻¹*
          harmonic (digitAlphabet N (E.digit j)-1) := Finset.sum_congr rfl (fun j _=>tightAuxRows_weight N (E.digit j))
      _=_ := Fintype.sum_equiv e _ _ (fun _=>rfl)
  exact ⟨S,hI,hPeriod,hCard,hw⟩

end Erdos1189

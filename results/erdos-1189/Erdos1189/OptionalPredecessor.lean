module
public import Erdos1189.PhysicalAmbientPeriod
public import Mathlib.Data.Finset.Max
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189

/-- Actual preceding optional prime in increasing order. -/
def optionalPredecessor (O:Finset ℕ) (q:ℕ) : Option ℕ :=
  let L:=O.filter (fun p=>p<q)
  if h:L.Nonempty then some (L.max' h) else none

theorem optional_predecessor_mem {O:Finset ℕ} {q p:ℕ}
    (h:optionalPredecessor O q=some p) : p∈O ∧ p<q := by
  let L:=O.filter (fun p=>p<q)
  change (if h:L.Nonempty then some (L.max' h) else none)=some p at h
  split at h
  · rename_i hL
    have he:=Option.some.inj h
    rw [←he]
    exact Finset.mem_filter.mp (Finset.max'_mem _ hL)
  · contradiction

/-- Every optional prime is either last or is the actual predecessor
of a larger chosen prime. Thus the manuscript's chain cannot strand
any selected optional digit. -/
theorem optional_prime_last_or_predecessor (O:Finset ℕ) (p:ℕ) (hp:p∈O) :
    (∀ q∈O,q≤p) ∨ ∃ q∈O,p<q ∧ optionalPredecessor O q=some p := by
  classical
  let U:=O.filter (fun q=>p<q)
  by_cases hU:U.Nonempty
  · right
    let q:=U.min' hU
    have hq: q∈O ∧ p<q:=Finset.mem_filter.mp (Finset.min'_mem _ hU)
    let L:=O.filter (fun r=>r<q)
    have hpL:p∈L:=Finset.mem_filter.mpr ⟨hp,hq.2⟩
    have hL:L.Nonempty:=⟨p,hpL⟩
    have hmax:L.max' hL=p:=by
      apply le_antisymm
      · have hr:=Finset.mem_filter.mp (Finset.max'_mem L hL)
        by_contra hn
        have hgt:p<L.max' hL:=by omega
        have hU':L.max' hL∈U:=Finset.mem_filter.mpr ⟨hr.1,hgt⟩
        have hle:q≤L.max' hL:=Finset.min'_le U _ hU'
        omega
      · exact Finset.le_max' L p hpL
    refine ⟨q,hq.1,hq.2,?_⟩
    unfold optionalPredecessor
    change (if h:L.Nonempty then some (L.max' h) else none)=some p
    rw [dite_eq_left hL,hmax]
  · left
    intro q hq
    by_contra hn
    exact hU ⟨q,Finset.mem_filter.mpr ⟨hq,by omega⟩⟩

/-- Simultaneously choose all actual ending multipliers for selected
large optional primes, including their exact predecessor where it
exists. Existence comes from the actual base-divisor supply sizes. -/
theorem optional_all_multiplier_choices (Y X:ℕ) (O:Finset ℕ)
    (hO:∀ p∈O,p.Prime ∧ Y<p)
    (hSupply:∀ p∈O,p-1≤(boundedBaseDivisors Y X).card) :
    ∃ M:ℕ→Finset ℕ,∀ p∈O,
      (M p).card=p-1 ∧
      (∀ q∈M p,0<q ∧
        (q∈boundedBaseDivisors Y X ∨ optionalPredecessor O p=some q) ∧
        ∀ r∈q.primeFactors,r<p) ∧
      (∀ q,optionalPredecessor O p=some q→q∈M p) := by
  classical
  have hEach (p:ℕ) (hp:p∈O) : ∃ M:Finset ℕ,M.card=p-1 ∧
      (∀ q∈M,0<q ∧ (q∈boundedBaseDivisors Y X ∨ optionalPredecessor O p=some q) ∧
        ∀ r∈q.primeFactors,r<p) ∧
      (∀ q,optionalPredecessor O p=some q→q∈M):=
    optional_multiplier_choice Y X p (hO p hp).1 (hO p hp).2
      (hSupply p hp) (optionalPredecessor O p) (fun q he=>
        let h:=optional_predecessor_mem he
        ⟨(hO q h.1).1,(hO q h.1).2,h.2⟩)
  let M (p:ℕ):Finset ℕ:=if hp:p∈O then Classical.choose (hEach p hp) else ∅
  refine ⟨M,fun p hp=>?_⟩
  unfold M
  rw [dite_eq_left hp]
  exact Classical.choose_spec (hEach p hp)

end Erdos1189

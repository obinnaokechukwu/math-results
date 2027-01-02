module
public import Erdos1189.OptionalPhysicalBounds
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter
open scoped BigOperators

/-- Convert the actual selected duplicate-free list into the
two genuine optional prime sets (old odd digits and new primes).
Their literal costs are preserved exactly. -/
theorem selected_optional_sets {Y:ℕ} {L M:List ℕ}
    (hM:M.Sublist ((oddPrimeExtras Y).sort++L))
    (hN:M.Nodup) :
    ∃ A O:Finset ℕ,A⊆oddPrimeExtras Y ∧ O⊆L.toFinset ∧
      (M.map (fun p=>p-1)).sum=(∑ p∈A,(p-1))+(∑ p∈O,(p-1)) := by
  classical
  let F:=M.toFinset
  let O:=F\oddPrimeExtras Y
  let A:=F∩oddPrimeExtras Y
  have hA:A⊆oddPrimeExtras Y:=Finset.inter_subset_right
  have hO:O⊆L.toFinset:=by
    intro p hp
    have h:=Finset.mem_sdiff.mp hp
    have hpM:p∈M:=List.mem_toFinset.mp h.1
    have hpAll:=hM.subset hpM
    rcases List.mem_append.mp hpAll with h'|h'
    · exact False.elim (h.2 ((Finset.mem_sort _).mp h'))
    · exact List.mem_toFinset.mpr h'
  have hAO:Disjoint A O:=by
    apply Finset.disjoint_left.mpr
    intro p hpA hpO
    exact (Finset.mem_sdiff.mp hpO).2 (Finset.mem_inter.mp hpA).2
  have hUnion:A∪O=F:=by
    ext p
    simp only [A,O,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    by_cases he:p∈oddPrimeExtras Y <;> simp [he]
  refine ⟨A,O,hA,hO,?_⟩
  rw [←Finset.sum_union hAO,hUnion]
  exact (List.sum_toFinset _ hN).symm

/-- The actual optional adjustment as sets, with exact binary count.
This is the direct arithmetic input to the physical construction. -/
theorem optional_set_adjustment (δ:ℝ) (forbidden:Finset ℝ)
    (hδ:0<δ) (hδ':δ<1/4) :
    ∃ L:List ℝ,ValidReservedChain δ L ∧ (∀ d∈L,d∉forbidden) ∧
      ∃ J:ℕ,∀ᶠ x:ℝ in atTop,∀ k:ℕ,
      (k:ℝ)≤x/(8*(Real.log x)^2) →
      ∃ b≤J,∃ A O:Finset ℕ,
        A⊆oddPrimeExtras ⌊x^δ⌋₊ ∧ O⊆(reservedPrimeLabels x L).toFinset ∧
        b+(∑ p∈A,(p-1))+(∑ p∈O,(p-1))=k := by
  obtain ⟨L,hL,hF,J,hJ⟩:=exact_optional_adjustment δ forbidden hδ hδ'
  refine ⟨L,hL,hF,J,?_⟩
  filter_upwards [hJ] with x hJ k hk
  obtain ⟨B,M,hB,hBN,hM,hMN,hcost⟩:=hJ k hk
  obtain ⟨A,O,hA,hO,he⟩:=selected_optional_sets hM hMN
  have hb:B.length≤J:=by simpa using hB.length_le
  refine ⟨B.length,hb,A,O,hA,hO,?_⟩
  have hBcost:(B.map (fun _=>(1:ℕ))).sum=B.length:=by simp
  rw [hBcost,he] at hcost
  omega

/-- Real-valued positive-step bound: the true integer gap fits
exactly the real bound, with no extra rounding term. -/
theorem first_size_crossing_real (s:ℕ→ℕ) (n k:ℕ) (B:ℝ)
    (_hB:0≤B) (hstart:s 0<k) (hend:k≤s n)
    (hstep:∀ i<n,(s (i+1):ℝ)≤s i+B) :
    ∃ i<n,s i<k ∧ k≤s (i+1) ∧ ((k-s i:ℕ):ℝ)≤B := by
  have hStepN:∀ i<n,s (i+1)≤s i+⌈B⌉₊:=by
    intro i hi
    have hh: (s (i+1):ℝ)≤(s i:ℝ)+(⌈B⌉₊:ℝ):=
      (hstep i hi).trans (add_le_add (le_refl _) (Nat.le_ceil B))
    exact_mod_cast hh
  obtain ⟨i,hi,hbelow,habove,_⟩:=
    first_size_crossing s n k ⌈B⌉₊ hstart hend hStepN
  refine ⟨i,hi,hbelow,habove,?_⟩
  rw [Nat.cast_sub hbelow.le]
  have hAbove:(k:ℝ)≤s (i+1):=by exact_mod_cast habove
  linarith [hstep i hi]

/-- Exact optional-set filling after a signed first crossing under
the original real positive-step bound. -/
theorem exact_optional_set_crossing (δ:ℝ) (forbidden:Finset ℝ)
    (hδ:0<δ) (hδ':δ<1/4) :
    ∃ L:List ℝ,ValidReservedChain δ L ∧ (∀ d∈L,d∉forbidden) ∧
      ∃ J:ℕ,∀ᶠ x:ℝ in atTop,
        ∀ (s:ℕ→ℕ) (n k:ℕ) (B:ℝ),0≤B→s 0<k→k≤s n→
          (∀ i<n,(s (i+1):ℝ)≤s i+B)→B≤x/(8*(Real.log x)^2)→
          ∃ i<n, s i<k ∧ k≤s (i+1) ∧
          ∃ b≤J,∃ A O:Finset ℕ,
            A⊆oddPrimeExtras ⌊x^δ⌋₊ ∧ O⊆(reservedPrimeLabels x L).toFinset ∧
            s i+b+(∑ p∈A,(p-1))+(∑ p∈O,(p-1))=k := by
  obtain ⟨L,hL,hF,J,hJ⟩:=optional_set_adjustment δ forbidden hδ hδ'
  refine ⟨L,hL,hF,J,?_⟩
  filter_upwards [hJ] with x hJ s n k B hB hstart hend hstep hBound
  obtain ⟨i,hi,hbelow,habove,hgap⟩:=first_size_crossing_real s n k B hB hstart hend hstep
  obtain ⟨b,hb,A,O,hA,hO,hcost⟩:=hJ (k-s i) (hgap.trans hBound)
  exact ⟨i,hi,hbelow,habove,b,hb,A,O,hA,hO,by omega⟩

end Erdos1189

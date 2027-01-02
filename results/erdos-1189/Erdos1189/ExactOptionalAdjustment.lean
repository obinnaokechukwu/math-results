module
public import Erdos1189.ReservedBandDistinct
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Filter

/-- Exact gap-free choice from the actual reserved intervals,
avoiding the given finite control exponents, and the actual binary
extra levels. Both selected lists have no repeated labels. -/
theorem exact_optional_adjustment (δ:ℝ) (forbidden:Finset ℝ)
    (hδ:0<δ) (hδ':δ<1/4) :
    ∃ L:List ℝ,ValidReservedChain δ L ∧ (∀ d∈L,d∉forbidden) ∧
      ∃ J:ℕ,∀ᶠ x:ℝ in atTop,∀ k:ℕ,
        (k:ℝ)≤x/(8*(Real.log x)^2) →
        ∃ B M:List ℕ,
          B.Sublist (List.range J) ∧ B.Nodup ∧
          M.Sublist ((oddPrimeExtras ⌊x^δ⌋₊).sort++reservedPrimeLabels x L) ∧ M.Nodup ∧
          (B.map (fun _ => (1:ℕ))).sum+(M.map (fun p=>p-1)).sum=k := by
  obtain ⟨L,hL,hAvoid⟩:=reserved_chain_avoiding_exists forbidden δ hδ hδ'
  obtain ⟨J,hJ⟩:=optional_cost_adjustment_eventually δ L hδ hL
  refine ⟨L,hL,hAvoid,J,?_⟩
  filter_upwards [hJ,all_optional_odd_labels_nodup_eventually δ L hδ hL] with x hJ hN k hk
  obtain ⟨b,hb,M,hM,he⟩:=hJ k hk
  obtain ⟨B,hB,hBe⟩:=binary_extras_select J b hb
  exact ⟨B,M,hB,hB.nodup List.nodup_range,hM,hM.nodup hN,
    by rw [hBe,he]⟩

/-- At the first crossing of any actual nonmonotone size sequence,
the preceding size plus genuinely selected optional row blocks is
exactly k. A bounded positive step suffices. The source of such a
step in the paper is the physical construction size identity. -/
theorem exact_adjusted_crossing (δ:ℝ) (forbidden:Finset ℝ)
    (hδ:0<δ) (hδ':δ<1/4) :
    ∃ L:List ℝ,ValidReservedChain δ L ∧ (∀ d∈L,d∉forbidden) ∧
      ∃ J:ℕ,∀ᶠ x:ℝ in atTop,
        ∀ (s:ℕ→ℕ) (n k bound:ℕ),s 0<k → k≤s n →
          (∀ i<n,s (i+1)≤s i+bound) →
          (bound:ℝ)≤x/(8*(Real.log x)^2) →
          ∃ i<n,∃ B M:List ℕ,
            s i<k ∧ k≤s (i+1) ∧
            B.Sublist (List.range J) ∧ B.Nodup ∧
            M.Sublist ((oddPrimeExtras ⌊x^δ⌋₊).sort++reservedPrimeLabels x L) ∧ M.Nodup ∧
            s i+(B.map (fun _ => (1:ℕ))).sum+(M.map (fun p=>p-1)).sum=k := by
  obtain ⟨L,hL,hAvoid,J,hJ⟩:=exact_optional_adjustment δ forbidden hδ hδ'
  refine ⟨L,hL,hAvoid,J,?_⟩
  filter_upwards [hJ] with x hJ s n k bound hstart hend hstep hbound
  obtain ⟨i,hi,hbelow,habove,hgap⟩:=first_size_crossing s n k bound hstart hend hstep
  have hgap':((k-s i:ℕ):ℝ)≤bound:=by exact_mod_cast hgap
  obtain ⟨B,M,hB,hBN,hM,hMN,hcost⟩:=hJ (k-s i) (hgap'.trans hbound)
  exact ⟨i,hi,B,M,hbelow,habove,hB,hBN,hM,hMN,by omega⟩

end Erdos1189

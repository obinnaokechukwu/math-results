module
public import Erdos1189.PrefixFiberCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

@[expose] public section
open scoped BigOperators
namespace Erdos1189

/-- Only primes at least five are paid at the modified digit cost. -/
def areaDigitWeight (N : ℕ) (i : Digit N) : ℝ :=
  if 5≤digitAlphabet N i then (digitAlphabet N i:ℝ)-2 else 0

theorem areaDigitWeight_nonneg (N : ℕ) (i : Digit N) : 0≤areaDigitWeight N i := by
  unfold areaDigitWeight
  split
  · rename_i h
    have h' : (5:ℝ)≤digitAlphabet N i := by exact_mod_cast h
    linarith
  · exact le_rfl

/-- Actual packing names and prefix fibers bound the finite roster of
moduli with a short trace inside V. The numerical premise is a bound on
the product for each affordable retained digit roster, to be instantiated
by the fractional-height estimate. Nothing is assumed about the result
of the packing or about the number of moduli in any fiber. -/
theorem packed_moduli_count_of_bound (N : ℕ) (hN : N≠0)
    (R : Finset ℕ) (U V : Finset (Digit N)) (hV : V⊆U) (hVne : V.Nonempty)
    (hUlarge : ∀ i∈U,5≤digitAlphabet N i)
    (L : ℕ) (hL : 0<L) (t H : ℝ) (ht : 0<t) (ht1 : t≤1) (hH : 0≤H)
    (hR : ∀ n∈R,n≠0 ∧ n∣N ∧ U∩modulusSupport N n⊆V ∧ (U∩modulusSupport N n).card≤L)
    (hNumeric : ∀ D : Finset (Digit N),
      packWeight (areaDigitWeight N) D ≤ packWeight (areaDigitWeight N) (Finset.univ\U) +
        t*packWeight (areaDigitWeight N) V →
      ((∏ p∈N.primeFactors,((digitFiber D p).card+1) : ℕ) : ℝ)≤H) :
    (R.card:ℝ)≤(4*Real.exp 1/t)^L*H := by
  classical
  let w := areaDigitWeight N
  let m := packWeight w V
  let P := N.primeFactors
  let Base : Finset (Digit N) := Finset.univ\U
  have hM : 0<m := by
    obtain ⟨i,hi⟩ := hVne
    have hw : 0<w i := by
      have hlarge := hUlarge i (hV hi)
      have hlarge' : (5:ℝ)≤digitAlphabet N i := by exact_mod_cast hlarge
      simp only [w,areaDigitWeight,ite_eq_left hlarge]
      linarith
    exact hw.trans_le (Finset.single_le_sum (f:=w) (fun i _=>areaDigitWeight_nonneg N i) hi)
  have hL' : 0<(L:ℝ) := by exact_mod_cast hL
  let B := t*m/(L:ℝ)
  have hB : 0<B := by dsimp [B]; positivity
  have hBL : B*(L:ℝ)=t*m := div_mul_cancel₀ _ (ne_of_gt hL')
  obtain ⟨G,hG,hCap,hSize⟩ := split_packing V w (areaDigitWeight_nonneg N) B hB
  let X := V.filter fun i=>B<w i
  let Universe := X.disjSum G
  have hNsize : (Universe.card:ℝ)*B≤3*m+B := by
    simpa [Universe,Finset.card_disjSum,Nat.cast_add,X,m] using hSize
  have hNbound : (Universe.card:ℝ)*t≤4*(L:ℝ) := by
    have h1 : ((Universe.card:ℝ)*t)*m≤(3*(L:ℝ)+t)*m := by
      calc
        ((Universe.card:ℝ)*t)*m = ((Universe.card:ℝ)*B)*(L:ℝ) := by rw [mul_assoc,← hBL]; ring
        _ ≤ (3*m+B)*(L:ℝ) := mul_le_mul_of_nonneg_right hNsize hL'.le
        _ = (3*(L:ℝ)+t)*m := by nlinarith [hBL]
    have h2 := le_of_mul_le_mul_right h1 hM
    have hL1 : (1:ℝ)≤L := by exact_mod_cast hL
    linarith
  let Names := Universe.powerset.filter fun C=>C.card≤L
  let name : ℕ→Finset (Digit N⊕Finset (Digit N)) := fun n=>packNames X G (U∩modulusSupport N n)
  have hSpec (n : ℕ) (hn : n∈R) := packing_names_spec V w B hB.le G hG hCap
    (U∩modulusSupport N n) (hR n hn).2.2.1 L (hR n hn).2.2.2
  have hMaps : (↑R : Set ℕ).MapsTo name Names := by
    intro n hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hSpec n hn).1,(hSpec n hn).2.1⟩
  have hFiber (C : Finset (Digit N⊕Finset (Digit N))) (hC : C∈Names) :
      ((R.filter fun n=>name n=C).card:ℝ)≤H := by
    let F := R.filter fun n=>name n=C
    by_cases hF : F.Nonempty
    · obtain ⟨n,hnF⟩ := hF
      have hnR := (Finset.mem_filter.mp hnF).1
      have hnC := (Finset.mem_filter.mp hnF).2
      have hSelV : selectedCheap C⊆V := by
        rw [← hnC]
        exact (hSpec n hnR).2.2.2.2.1
      have hSelCost : packWeight w (selectedCheap C)≤(L:ℝ)*B := by
        rw [← hnC]
        exact (hSpec n hnR).2.2.2.2.2
      let D := Base∪selectedCheap C
      have hDis : Disjoint Base (selectedCheap C) := Finset.disjoint_left.mpr fun i hi hs =>
        (Finset.mem_sdiff.mp hi).2 (hV (hSelV hs))
      have hCost : packWeight w D≤packWeight w Base+t*m := by
        unfold packWeight D
        rw [Finset.sum_union hDis]
        change packWeight w Base+packWeight w (selectedCheap C)≤packWeight w Base+t*m
        have hLC : (L:ℝ)*B=t*m := by rw [mul_comm,hBL]
        linarith
      have hP : D.image (digitAlphabet N)⊆P := by
        intro p hp
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
        exact (mem_digitLocations N i.val.1 i.val.2).mp i.property |>.1
      have hInj (n : ℕ) (hn : n∈F) (n' : ℕ) (hn' : n'∈F)
          (he : D∩modulusSupport N n=D∩modulusSupport N n') : n=n' := by
        have hnR := (Finset.mem_filter.mp hn).1
        have hn'R := (Finset.mem_filter.mp hn').1
        apply modulusSupport_injective_divisors hN (hR n hnR).1 (hR n' hn'R).1
          (hR n hnR).2.1 (hR n' hn'R).2.1
        have oneDirection (a b : ℕ) (ha : a∈F) (hb : b∈F)
            (hE : D∩modulusSupport N a=D∩modulusSupport N b) : modulusSupport N a⊆modulusSupport N b := by
          intro i hi
          by_cases hiD : i∈D
          · exact (Finset.mem_inter.mp (hE ▸ Finset.mem_inter.mpr ⟨hiD,hi⟩)).2
          · have hiU : i∈U := by
              by_contra hn
              exact hiD (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hn⟩))
            have haR := (Finset.mem_filter.mp ha).1
            have hbR := (Finset.mem_filter.mp hb).1
            have haC := (Finset.mem_filter.mp ha).2
            have hbC := (Finset.mem_filter.mp hb).2
            have hiT : i∈U∩modulusSupport N a := Finset.mem_inter.mpr ⟨hiU,hi⟩
            have hSub := (hSpec a haR).2.2.2.1
            change U∩modulusSupport N a⊆(name a).toLeft∪selectedCheap (name a) at hSub
            rw [haC] at hSub
            have hiC : i∈C.toLeft := by
              rcases Finset.mem_union.mp (hSub hiT) with h | h
              · exact h
              · exact False.elim (hiD (Finset.mem_union_right _ h))
            have hLeft := (hSpec b hbR).2.2.1
            change (name b).toLeft=(U∩modulusSupport N b)∩X at hLeft
            rw [hbC] at hLeft
            exact (Finset.mem_inter.mp (Finset.mem_inter.mp (hLeft ▸ hiC)).1).2
        exact Finset.Subset.antisymm (oneDirection n n' hn hn' he) (oneDirection n' n hn' hn he.symm)
      have hf := prefix_fiber_count N D P hP F (fun n hn=>(hR n (Finset.mem_filter.mp hn).1).1) hInj
      have hnum := hNumeric D hCost
      exact (by exact_mod_cast hf : (F.card:ℝ)≤((∏ p∈P,((digitFiber D p).card+1):ℕ):ℝ)).trans hnum
    · have he : F=∅ := Finset.not_nonempty_iff_eq_empty.mp hF
      change (F.card:ℝ)≤H
      simpa [he] using hH
  have hSum := Finset.card_eq_sum_card_fiberwise hMaps
  have hSum' : (R.card:ℝ)=∑ C∈Names,((R.filter fun n=>name n=C).card:ℝ) := by exact_mod_cast hSum
  have hNames : (Names.card:ℝ)≤(4*Real.exp 1/t)^L := named_subset_count Universe L t ht ht1 hNbound
  rw [hSum']
  calc
    _≤(Names.card:ℝ)*H := by simpa using (Finset.sum_le_sum hFiber)
    _≤_ := mul_le_mul_of_nonneg_right hNames hH

end Erdos1189

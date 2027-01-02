module
public import Erdos1189.AreaRunLogBound
public import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- All actual sets compatible with a fixed ordered partition of the
remaining digit roster. Choices are unordered subsets inside each row
class, and the eventual union is a genuine modulus set. -/
noncomputable def areaClassRoster (N L:ℕ) (U:Finset (Digit N)) (k:ℕ) :
    List (Finset (Digit N))→Finset (Finset ℕ)
  | [] => N.divisors.powersetCard k
  | V::tail =>
    let m:=twoDigitCost (digitAlphabet N) V
    ((shortModuli N U V L).powersetCard m).biUnion fun W=>
      (areaClassRoster N L (U\V) (k-m) tail).image (fun A=>W∪A)

def areaClassBound (N L:ℕ) (U:Finset (Digit N)) (k:ℕ) :
    List (Finset (Digit N))→ℕ
  | [] => N.divisors.card^k
  | V::tail =>
    let m:=twoDigitCost (digitAlphabet N) V
    (shortModuli N U V L).card^m*areaClassBound N L (U\V) (k-m) tail

theorem areaClassRoster_card_le (N L:ℕ) (U:Finset (Digit N)) (k:ℕ)
    (groups:List (Finset (Digit N))) :
    (areaClassRoster N L U k groups).card≤areaClassBound N L U k groups := by
  induction groups generalizing U k with
  | nil=>
    rw [areaClassRoster,areaClassBound,card_powersetCard]
    exact Nat.choose_le_pow _ _
  | cons V tail ih=>
    rw [areaClassRoster,areaClassBound]
    let m:=twoDigitCost (digitAlphabet N) V
    let P:=(shortModuli N U V L).powersetCard m
    let Q:=areaClassRoster N L (U\V) (k-m) tail
    calc
      _ ≤ ∑ W∈P,(Q.image (fun A=>W∪A)).card := card_biUnion_le
      _ ≤ ∑ W∈P,Q.card := sum_le_sum (fun _ _=>card_image_le)
      _ = P.card*Q.card := by simp
      _ ≤ (shortModuli N U V L).card^m*areaClassBound N L (U\V) (k-m) tail := by
        apply Nat.mul_le_mul
        · unfold P
          rw [card_powersetCard]
          exact Nat.choose_le_pow _ _
        · exact ih _ _

/-- Every true run is represented in the concrete class roster.
No ordering of the selected rows and no covering assignment enters
this encoding. -/
theorem AreaGroupRun.mem_classRoster {N L:ℕ} {U:Finset (Digit N)} {A:Finset ℕ}
    {steps:List (AreaGroupStep N)} {remaining:Finset ℕ}
    (h:AreaGroupRun N L U A steps remaining)
    (hN:N≠0) (hValid:∀ r∈A,2≤r∧r∣N) :
    A∈areaClassRoster N L U A.card (steps.map Prod.fst) := by
  induction h with
  | done A=>
    rw [List.map_nil,areaClassRoster,mem_powersetCard]
    exact ⟨fun r hr=>Nat.mem_divisors.mpr ⟨(hValid r hr).2,hN⟩,rfl⟩
  | @step U V A W tail remaining hV hSub hW hCost hTail ih=>
    have hWA:W⊆A:=hW.trans (filter_subset _ _)
    have hWC:W⊆shortModuli N U V L:=by
      intro r hr
      obtain ⟨hrA,hn,hl,hsub⟩:=mem_filter.mp (hW hr)
      have hv:=hValid r hrA
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hv.1,Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hv.2⟩,
        hv.2,hn,hl,hsub⟩
    have hNext:=ih (fun r hr=>hValid r (mem_sdiff.mp hr).1)
    have hCard:(A\W).card=A.card-twoDigitCost (digitAlphabet N) V:=by
      rw [card_sdiff_of_subset hWA,hCost]
    rw [hCard] at hNext
    rw [List.map_cons,areaClassRoster]
    apply mem_biUnion.mpr
    refine ⟨W,mem_powersetCard.mpr ⟨hWC,hCost⟩,mem_image.mpr ⟨A\W,hNext,?_⟩⟩
    exact union_sdiff_of_subset hWA

/-- A genuine run's majorizing product has exactly its previously
integrated logarithm. All factors with positive exponents are positive
because the actual selected rows exist. -/
theorem AreaGroupRun.classBound_log {N L:ℕ} {U:Finset (Digit N)} {A:Finset ℕ}
    {steps:List (AreaGroupStep N)} {remaining:Finset ℕ}
    (h:AreaGroupRun N L U A steps remaining) (hN:N≠0)
    (hValid:∀ r∈A,2≤r∧r∣N) :
    0<areaClassBound N L U A.card (steps.map Prod.fst) ∧
    Real.log (areaClassBound N L U A.card (steps.map Prod.fst):ℝ)=
      areaRunLog N L U steps remaining := by
  induction h with
  | done A=>
    rw [List.map_nil,areaClassBound,areaRunLog]
    have hpos:0<N.divisors.card:=card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hN⟩
    refine ⟨Nat.pow_pos hpos,?_⟩
    rw [Nat.cast_pow,Real.log_pow]
  | @step U V A W tail remaining hV hSub hW hCost hTail ih=>
    have hWA:W⊆A:=hW.trans (filter_subset _ _)
    have hWC:W⊆shortModuli N U V L:=by
      intro r hr
      obtain ⟨hrA,hn,hl,hsub⟩:=mem_filter.mp (hW hr)
      have hv:=hValid r hrA
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hv.1,Nat.le_of_dvd (Nat.pos_of_ne_zero hN) hv.2⟩,
        hv.2,hn,hl,hsub⟩
    have hCard:(A\W).card=A.card-twoDigitCost (digitAlphabet N) V:=by
      rw [card_sdiff_of_subset hWA,hCost]
    obtain ⟨hpos,hlog⟩:=ih (fun r hr=>hValid r (mem_sdiff.mp hr).1)
    rw [hCard] at hpos hlog
    rw [List.map_cons,areaClassBound,areaRunLog]
    have hpow:0<(shortModuli N U V L).card^twoDigitCost (digitAlphabet N) V:=by
      by_cases hz:W.card=0
      · rw [←hCost,hz,pow_zero]
        decide
      · exact Nat.pow_pos (card_pos.mpr ((card_pos.mp (Nat.pos_of_ne_zero hz)).mono hWC))
    refine ⟨Nat.mul_pos hpow hpos,?_⟩
    rw [Nat.cast_mul,Real.log_mul (by exact_mod_cast hpow.ne') (by exact_mod_cast hpos.ne'),
      Nat.cast_pow,Real.log_pow,hlog,hCost]

end Erdos1189

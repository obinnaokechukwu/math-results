module

public import DoubleCritical.CoverageActualConditioning
public import DoubleCritical.SampleAvoidanceBridge
public import DoubleCritical.FiniteSmallSets
public import DoubleCritical.AppendixAConstants
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Exact final union bound (12) in the original sample space.
A permitted list has at most 10p names and the source's phase-wise bound.
Count lists by insertion-or-skip; sum fixed-list bad events; invoke the
explicit Appendix A estimate at d=96. All hypotheses identify the actual
finite sizes; none is an assumed probability estimate. -/

@[expose] public section
namespace DoubleCritical.SpecialForms
open IncidencePlane FiniteExposure ExplicitConstants
open scoped BigOperators
universe u
variable {E : Type u} [Field E] [Fintype E] [DecidableEq E]
variable {m d q half h : ℕ}
variable (hc : Fintype.card E=2*half) (hroom : (6*d+3)*3*q≤half)
variable {b₀ : Block E m} {M : Finset (TernaryWord d)}
variable {C : Finset (Finset (TernaryWord d))}
variable (A : SpecialSetCertificate b₀ M C h) (hd : 1≤d)
variable (G : SimpleGraph (TernaryWord d))
variable (hclique : ∀ S∈C,∀ x∈S,∀ y∈S,x≠y → G.Adj x y)
local notation "P" => Phases (Block E m) d
local notation "B" => BinName (3^(d-1))
local notation "Ω" => PhaseSamples A

noncomputable def coverageLists : Finset (Finset (P×B)) := by
  classical
  exact (smallSets (10*3^(d-1))).filter (fun I=>∀ π : P,
    4*(I.filter (fun i=>i.1=π)).card+3^(d-1)≤4*(9*3^(d-1)))

omit [Field E] in
theorem coverage_lists_card :
    (coverageLists (E:=E) (m:=m) (d:=d)).card≤
      (1+Fintype.card P*Fintype.card B)^(10*3^(d-1)) := by
  classical
  exact (Finset.card_filter_le _ _).trans (by
    rw [←Fintype.card_prod]
    exact smallSets_card_le (10*3^(d-1)))

open scoped Classical in
theorem actual_coverage_subset_lists :
    badSets hc hroom A hd G hclique 3⊆
      (coverageLists (E:=E) (m:=m) (d:=d)).biUnion
        (fixedCoverageBad hc hroom A hd G hclique) := by
  classical
  intro ω hω
  have he : badEvent hc hroom A hd G hclique (3 : Fin 5) ω := by
    simpa only [badSets,Finset.mem_filter,Finset.mem_univ,true_and] using hω
  change badCoverage hc hroom A hd G hclique ω at he
  obtain ⟨I,hI,hu,hphase⟩:=he
  have hlist : I∈coverageLists (E:=E) (m:=m) (d:=d) := by
    simp only [coverageLists,Finset.mem_filter]
    exact ⟨(mem_smallSets _ _).mpr hI,hphase⟩
  have hfixed : ω∈fixedCoverageBad hc hroom A hd G hclique I := by
    simpa only [fixedCoverageBad,Finset.mem_filter,Finset.mem_univ,true_and] using hu
  exact Finset.mem_biUnion.mpr ⟨I,hlist,hfixed⟩

theorem actual_bad_coverage_bound :
    ((badSets hc hroom A hd G hclique 3).card:ℝ) ≤
      (Fintype.card Ω:ℝ)*(((1+Fintype.card P*Fintype.card B:ℕ):ℝ)^(10*3^(d-1)))*
        listCoverageFactor (E:=E) (m:=m) (d:=d) := by
  classical
  let K := coverageLists (E:=E) (m:=m) (d:=d)
  let f := listCoverageFactor (E:=E) (m:=m) (d:=d)
  have hf : 0≤f := by unfold f listCoverageFactor; positivity
  have hcard := (Finset.card_le_card (actual_coverage_subset_lists hc hroom A hd G hclique)).trans Finset.card_biUnion_le
  calc
    _ ≤ ∑ I∈K,((fixedCoverageBad hc hroom A hd G hclique I).card:ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ _I∈K,(Fintype.card Ω:ℝ)*f := by
      apply Finset.sum_le_sum
      intro I hI
      have hI' : I∈smallSets (10*3^(d-1)) ∧ ∀ π : P,
          4*(I.filter (fun i=>i.1=π)).card+3^(d-1)≤4*(9*3^(d-1)) := by
        simpa only [K,coverageLists,Finset.mem_filter] using hI
      exact fixed_coverage_bound hc hroom A hd G hclique I
        ((mem_smallSets _ _).mp hI'.1) hI'.2
    _ = (K.card:ℝ)*((Fintype.card Ω:ℝ)*f) := by simp
    _ ≤ ((1+Fintype.card P*Fintype.card B:ℕ):ℝ)^(10*3^(d-1))*((Fintype.card Ω:ℝ)*f) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (coverage_lists_card (E:=E) (m:=m) (d:=d)))
        (mul_nonneg (Nat.cast_nonneg _) hf)
    _ = _ := by unfold f; ring

/-- Exact unmarked Appendix A estimate: the five-event selection theorem
can consume this bound for bad event 3. The equality for m identifies
the actual number of incidence copies, not the number of blocks. -/
theorem actual_bad_coverage_small96 (hP : Fintype.card P=P96) (hB : Fintype.card B=s96)
    (hm : m=M96) (hd96 : d=96) :
    16*(badSets hc hroom A hd G hclique 3).card≤Fintype.card Ω := by
  have h := actual_bad_coverage_bound hc hroom A hd G hclique
  have hp : 3^(d-1)=p96 := by rw [hd96]; rfl
  have hJ : Fintype.card (P×Fin m)=M96*P96 := by
    rw [Fintype.card_prod,Fintype.card_fin,hP,hm,Nat.mul_comm]
  have hf : listCoverageFactor (E:=E) (m:=m) (d:=d)=
      ((s96+1:ℕ):ℝ)^(M96*P96)*Real.exp (2000*(p96:ℝ)-3*(p96:ℝ)*(M96:ℝ)/200) := by
    rw [listCoverageFactor,hB,hJ,hp,hm]
    push_cast
    rfl
  rw [hP,hB,hp,hf,Nat.mul_comm P96 s96,mul_assoc] at h
  have hn : 0≤(Fintype.card Ω:ℝ) := Nat.cast_nonneg _
  have hb := mul_le_mul_of_nonneg_left appendixA_bound12_real.le hn
  have he : ((badSets hc hroom A hd G hclique 3).card:ℝ)≤(Fintype.card Ω:ℝ)/16 := by
    exact h.trans (by simpa only [mul_assoc,div_eq_mul_inv,mul_one,one_mul] using hb)
  have he' : (16:ℝ)*((badSets hc hroom A hd G hclique 3).card:ℝ)≤Fintype.card Ω := by linarith
  exact_mod_cast he'

end DoubleCritical.SpecialForms

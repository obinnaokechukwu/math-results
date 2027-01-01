module

public import DoubleCriticalV2.Probability.RootCoverageGeometry
public import DoubleCriticalV2.Probability.HypergeomCoverageTail
public import DoubleCritical.FiniteSmallSets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Actual revised event (11) bound on RootPhaseSamples. No random type
factor, unrestricted-draw replacement, or binomial conditioning. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane FiniteExposure DoubleCritical.V2Coverage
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
local notation "p" => (3^(d-1):ℕ)
local notation "B" => BinName p
local notation "r" => Fintype.card P
local notation "Ω" => RootPhaseSamples A
local notation "Ξ" => Fin m→PhaseHistory B r

noncomputable section
local instance rootCoverageBoundPropDecidable (prop : Prop) : Decidable prop := Classical.propDecidable prop
attribute [local instance] rootGroupSamplesFintype rootLocalSamplesFintype

/- Exactly the allowed selected-bin sets in the complement of the
coverage property in §5.1. Multiplying by four avoids fractional Nat
arithmetic in the phase-wise cap. -/
omit [Field E] in
noncomputable def rootCoverageLists : Finset (Finset (P×B)) := by
  classical
  exact (smallSets (10*p)).filter (fun I => ∀ π : P,
    4*(I.filter (fun i => i.1=π)).card+p≤4*(9*p))

omit [Field E] in
theorem root_coverage_lists_card :
    (rootCoverageLists (E:=E) (m:=m) (d:=d)).card≤(1+Fintype.card B*r)^(10*p) := by
  classical
  exact (Finset.card_filter_le _ _).trans (by
    rw [Nat.mul_comm (Fintype.card B) r,←Fintype.card_prod]
    exact smallSets_card_le (10*p))

/-- Exact size identity used in (10)/(11). -/
theorem coverage_name_card (d : ℕ) : Fintype.card (BinName (3^(d-1)))=9*3^(d-1) := by
  simp [BinName,Fintype.card_prod]

omit [Field E] in
theorem phaseMask_card_sum (I : Finset (P×B)) :
    (∑ j ∈ Finset.range r,(phaseMask I j).card)=I.card := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [phaseMask_fin]
  exact (Equiv.sum_comp (Fintype.equivFin P).symm (fun π => (selectedNames I π).card)).trans
    (selected_name_sum I)

omit [Field E] in
theorem root_coverage_list_cap (I : Finset (P×B))
    (hI : I∈rootCoverageLists (E:=E) (m:=m) (d:=d)) (j : ℕ) (hj : j<r) :
    fraction (phaseMask I j)≤35/36 := by
  classical
  have hc := (Finset.mem_filter.mp hI).2 ((Fintype.equivFin P).symm ⟨j,hj⟩)
  have he : phaseMask I j = selectedNames I ((Fintype.equivFin P).symm ⟨j,hj⟩) := by
    exact phaseMask_fin I ⟨j,hj⟩
  unfold fraction
  rw [he,selected_names_card,coverage_name_card]
  apply (div_le_iff₀ (by positivity)).mpr
  have hh : 4*((I.filter (fun i => i.1=(Fintype.equivFin P).symm ⟨j,hj⟩)).card:ℝ)+
      (p:ℝ) ≤ 4*(9*(p:ℝ)) := by exact_mod_cast hc
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hh]

omit [Field E] in
theorem root_coverage_list_total (I : Finset (P×B))
    (hI : I∈rootCoverageLists (E:=E) (m:=m) (d:=d)) :
    (∑ j ∈ Finset.range r,fraction (phaseMask I j))≤10/9 := by
  classical
  have hc := (mem_smallSets _ _).mp (Finset.mem_filter.mp hI).1
  have he : (∑ j ∈ Finset.range r,fraction (phaseMask I j)) =
      (I.card:ℝ)/(Fintype.card B:ℝ) := by
    simp only [fraction,div_eq_mul_inv]
    rw [←Finset.sum_mul,←Nat.cast_sum,phaseMask_card_sum]
  rw [he,coverage_name_card]
  apply (div_le_iff₀ (by positivity)).mpr
  have hh : (I.card:ℝ)≤10*(p:ℝ) := by exact_mod_cast hc
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hh]

/-- This is the third revised bad event: actual failure of the
coverage concentration statement, in the two-factor sample space. -/
def rootBadCoverage (ω : Ω) : Prop :=
  ∃ I : Finset (P×B), I.card≤10*p ∧
    (Finset.univ \ (sampleGraph A hc hroom hd G hclique (rootPhaseLift A ω)).unionBins I).card≤2000*p ∧
    ∀ π : P,4*(I.filter (fun i => i.1=π)).card+p≤4*(9*p)

noncomputable def rootBadCoverageSet : Finset Ω := by
  classical
  exact Finset.univ.filter (rootBadCoverage hc hroom A hd G hclique)

noncomputable def rootHistoryBad (I : Finset (P×B)) : Finset Ξ :=
  coverageEvent (n:=r) (M:=m) (phaseMask I) (representativePositions d hd) (2000*p)

private theorem root_coverage_event_mem_of_le {X : Type*} [Fintype X]
    {n M : ℕ} (U : ℕ→Finset X) (S : Finset X) (t : ℕ)
    (ω : Fin M→PhaseHistory X n) (h : totalUncovered U S ω ≤ t) :
    ω ∈ coverageEvent (n:=n) (M:=M) U S t := by
  classical
  unfold coverageEvent
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩

/- Image of the actual bad event is contained in the Cartesian product of
all local histories with the union of the true independent permutation
coverage events. This includes root enlargement and lifts the actual
sample only once, inserting the deterministic type field for graph API. -/
set_option maxHeartbeats 350000 in
open scoped Classical in
theorem root_bad_coverage_image_subset :
    (rootBadCoverageSet hc hroom A hd G hclique).map
      (rootCoverageSampleEquiv hc hroom A hd).toEmbedding ⊆
    (Finset.univ : Finset (LocalSamples A)) ×ˢ
      (rootCoverageLists (E:=E) (m:=m) (d:=d)).biUnion (rootHistoryBad (E:=E) (m:=m) hd) := by
  classical
  intro z hz
  obtain ⟨ω,hω,rfl⟩ := Finset.mem_map.mp hz
  have hb := (Finset.mem_filter.mp hω).2
  obtain ⟨I,hsize,hcover,hphase⟩ := hb
  have hlist : I∈rootCoverageLists (E:=E) (m:=m) (d:=d) := by
    exact Finset.mem_filter.mpr ⟨(mem_smallSets _ _).mpr hsize,hphase⟩
  have hu := (root_representative_uncovered_le hc hroom A hd G hclique I ω).trans hcover
  have hbad : ((rootCoverageSampleEquiv hc hroom A hd ω).2) ∈
      rootHistoryBad (E:=E) (m:=m) hd I := by
    exact root_coverage_event_mem_of_le (phaseMask I) (representativePositions d hd)
      (2000*p) ((rootCoverageSampleEquiv hc hroom A hd ω).2) hu
  exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_biUnion.mpr ⟨I,hlist,hbad⟩⟩

private theorem root_coverage_union_count {J Ω0 : Type*} [DecidableEq Ω0]
    (L : Finset J) (Y : J→Finset Ω0) (C0 D0 : ℝ)
    (hC : 0≤C0) (hD : (L.card:ℝ)≤D0)
    (hf : ∀ i∈L, (Y i).card ≤ C0) :
    ((L.biUnion Y).card:ℝ) ≤ D0*C0 := by
  classical
  calc
    _ ≤ ∑ i∈L,((Y i).card:ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s:=L) (t:=Y))
    _ ≤ ∑ i∈L,C0 := Finset.sum_le_sum hf
    _ = (L.card:ℝ)*C0 := by simp
    _ ≤ D0*C0 := mul_le_mul_of_nonneg_right hD hC

@[instance_reducible] private noncomputable def rootCoverageTailFintype (X0 : Type*) [f : Fintype X0] (n : ℕ) :
    Fintype (PhaseHistory X0 n) :=
  @FiniteExposure.historyFintype (fun _ => Equiv.Perm X0)
    (fun _ => @Equiv.instFintype X0 X0
      (fun a b => hypergeomCoverageTailPropDecidable (a=b))
      (fun a b => hypergeomCoverageTailPropDecidable (a=b)) f f) n

private theorem root_coverage_point_subset {X0 : Type*} [Fintype X0] [Nonempty X0]
    (U : ℕ→Finset X0) (S : Finset X0) (n M0 p0 D0 : ℕ)
    (hD : @Fintype.card _ (rootCoverageTailFintype X0 n)=D0)
    (Y : Finset (Fin M0→PhaseHistory X0 n))
    (hY : Y ⊆ coverageEvent (n:=n) (M:=M0) U S (2000*p0))
    (hS : S.card=3*p0)
    (hcap : ∀ j<n, fraction (U j) ≤ 35/36)
    (htotal : (∑ j∈Finset.range n, fraction (U j)) ≤ 10/9) :
    (Y.card:ℝ) ≤ (D0:ℝ)^M0 *
      (2:ℝ)^(2000*p0)*Real.exp (-(3*(p0:ℝ))*M0/200) := by
  have hθ := coverage_theta_bound U n hcap htotal
  have hb := fixed_coverage_exponential U S n M0 (2000*p0) hθ
  change ((coverageEvent (n:=n) (M:=M0) U S (2000*p0)).card:ℝ) ≤
    ((@Fintype.card _ (rootCoverageTailFintype X0 n)):ℝ)^M0 *
      (2:ℝ)^(2000*p0)*Real.exp (-(S.card:ℝ)*M0/200) at hb
  rw [hD,hS,Nat.cast_mul] at hb
  exact le_trans (by exact_mod_cast Finset.card_le_card hY) hb

attribute [local irreducible] DoubleCritical.FiniteExposure.History
attribute [local irreducible] phaseMask representativePositions Fintype.card Fintype.equivFin
set_option maxHeartbeats 350000 in
omit [Field E] in
private theorem root_history_bad_point_bound (I : Finset (P×B))
    (hI : I∈rootCoverageLists (E:=E) (m:=m) (d:=d)) :
    ((rootHistoryBad (E:=E) (m:=m) hd I).card:ℝ) ≤
      (Fintype.card (PhaseHistory B r):ℝ)^m *
        (2:ℝ)^(2000*p)*Real.exp (-(3*(p:ℝ))*m/200) := by
  classical
  let fB : Fintype B := inferInstance
  have hB : Nonempty B := ⟨(0,⟨0,Nat.pow_pos (by decide)⟩)⟩
  have hcap : ∀ j<r, fraction (phaseMask I j) ≤ 35/36 := root_coverage_list_cap I hI
  have htotal : (∑ j∈Finset.range r, fraction (phaseMask I j)) ≤ 10/9 :=
    root_coverage_list_total I hI
  let fH : Fintype (PhaseHistory B r) := inferInstance
  let D0 := @Fintype.card _ fH
  have hD : @Fintype.card _ (@rootCoverageTailFintype B fB r)=D0 :=
    @Fintype.card_congr (PhaseHistory B r) (PhaseHistory B r)
      (@rootCoverageTailFintype B fB r) fH (Equiv.refl _)
  have hY : rootHistoryBad (E:=E) (m:=m) hd I ⊆
      @coverageEvent B fB r m (phaseMask I) (representativePositions d hd) (2000*p) := by
    intro ω hω
    unfold rootHistoryBad at hω
    exact hω
  have hb := @root_coverage_point_subset B fB hB
    (phaseMask I) (representativePositions d hd) r m p D0 hD
    (rootHistoryBad (E:=E) (m:=m) hd I) hY (representative_positions_card d hd) hcap htotal
  exact hb

private theorem root_coverage_scalar_join (a b c o D M : ℕ) (R T Q : ℝ)
    (hsub : a ≤ b*c) (hb : (c:ℝ) ≤ (D:ℝ)^M*R*T*Q)
    (hcard : o=b*D^M) : (a:ℝ) ≤ (o:ℝ)*R*T*Q := by
  have hc : (a:ℝ) ≤ (b:ℝ)*(c:ℝ) := by exact_mod_cast hsub
  calc
    _ ≤ (b:ℝ)*(c:ℝ) := hc
    _ ≤ (b:ℝ)*((D:ℝ)^M*R*T*Q) :=
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ = _ := by rw [hcard,Nat.cast_mul,Nat.cast_pow]; ring

/- Equation (11), on the literal complete V2 sample. Divide by positive
sample cardinal if a normalized probability is wanted. -/
set_option maxHeartbeats 450000 in
theorem root_bad_coverage_bound :
    ((rootBadCoverageSet hc hroom A hd G hclique).card:ℝ) ≤
      (Fintype.card Ω:ℝ) *
      (1+(Fintype.card B:ℝ)*r)^(10*p) *
      (2:ℝ)^(2000*p)*Real.exp (-(3*(p:ℝ))*m/200) := by
  classical
  let L := rootCoverageLists (E:=E) (m:=m) (d:=d)
  let X : Finset (P×B)→Finset Ξ := rootHistoryBad (E:=E) (m:=m) hd
  let c := (L.biUnion X).card
  have hsub : (rootBadCoverageSet hc hroom A hd G hclique).card ≤
      Fintype.card (LocalSamples A)*c := by
    have hs := Finset.card_le_card (root_bad_coverage_image_subset hc hroom A hd G hclique)
    rw [Finset.card_map,Finset.card_product,Finset.card_univ] at hs
    exact hs
  have hb : (c:ℝ) ≤
      (Fintype.card (PhaseHistory B r):ℝ)^m *
      (1+(Fintype.card B:ℝ)*r)^(10*p) *
      (2:ℝ)^(2000*p)*Real.exp (-(3*(p:ℝ))*m/200) := by
    let C0 : ℝ := (Fintype.card (PhaseHistory B r):ℝ)^m *
      (2:ℝ)^(2000*p)*Real.exp (-(3*(p:ℝ))*m/200)
    let D0 : ℝ := (1+(Fintype.card B:ℝ)*r)^(10*p)
    have hC : 0≤C0 := by
      exact mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
        (pow_nonneg (by norm_num) _)) (Real.exp_pos _).le
    have hD : (L.card:ℝ)≤D0 := by
      dsimp only [L,D0]
      exact_mod_cast (root_coverage_lists_card (E:=E) (m:=m) (d:=d))
    have hf : ∀ i∈L, ((X i).card:ℝ)≤C0 := by
      intro i hi
      exact root_history_bad_point_bound hd i hi
    have hb0 : (c:ℝ)≤D0*C0 := by
      change ((L.biUnion X).card:ℝ)≤D0*C0
      exact @root_coverage_union_count (Finset (P×B)) Ξ
        (inferInstance : DecidableEq Ξ) L X C0 D0 hC hD hf
    calc
      _ ≤ D0*C0 := hb0
      _ = _ := by dsimp only [D0,C0]; ring
  exact root_coverage_scalar_join
    (rootBadCoverageSet hc hroom A hd G hclique).card
    (Fintype.card (LocalSamples A)) c (Fintype.card Ω)
    (Fintype.card (PhaseHistory B r)) m _ _ _ hsub hb
    (rootCoverage_card hc hroom A hd)

end

end DoubleCritical.SpecialForms

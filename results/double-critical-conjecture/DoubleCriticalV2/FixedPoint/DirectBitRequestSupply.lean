module

public import DoubleCritical.FixedPointLowerLocalSupply
public import DoubleCriticalV2.Realization.Lemma41RootFullRealization
public import DoubleCriticalV2.Realization.DirectRootContext

/-! Revised Theorem 8.1: obtain the fixed auxiliary bit graph and its
edge-request families directly from revised Lemmas 4.1 and 4.2.
This is a source candidate, not a kernel-verified module. -/

@[expose] public section
namespace DoubleCritical.FixedPointRequests

open IncidencePlane DoubleCritical.ExplicitGrowth DoubleCritical.ExplicitConstants
open DoubleCritical.SpecialForms DoubleCritical.ProductIsolation

theorem direct96_bit_request_supply :
    ∃ (W : Type) (_ : Fintype W) (P : SimpleGraph W) (β : W→Bool),
      BitProperty P β ∧ EdgeRequestSupply P := by
  classical
  let fieldF : Fintype (Lemma51Field 96) := lemma51FieldFintype 96
  let fieldDec : DecidableEq (Lemma51Field 96) := Classical.decEq _
  obtain ⟨b₀,A,hc,hroom,hd,hclique,ω,H,T,S,_,_,_,_,_,_,_,_⟩ :=
    lemma41_unmarked_realization96
  let D := sampleGraph A hc hroom hd (⊥ : SimpleGraph (TernaryWord 96))
    hclique (rootPhaseLift A ω)
  let H96 : D.Conditions (3^(96-1)) (9*3^(96-1)) (qGeneral 96) 3 := H
  let T96 : D.RootTypes H96 := T
  let S96 : D.Separators H96 := S
  let phaseNonempty : Nonempty (Phases (Block (Lemma51Field 96) (MGeneral 96)) 96) := by
    obtain ⟨π,_⟩ := T96.eachVertexSpecial (b₀,fun _=>0)
    exact ⟨π⟩
  refine ⟨Vertices (Block (Lemma51Field 96) (MGeneral 96)) 96,
    inferInstance,D.graph,D.rootVertexType H96 T96,
    D.bitProperty_of_root_conditions H96 T96 S96 rfl,?_⟩
  intro x y ha hl
  let Y : Finset _ := {x,y}
  have hy : (Y : Set _)={x,y} := by ext v; simp [Y]
  have hcard : Y.card≤3 := by simp [Y,D.graph.ne_of_adj ha]
  have hdef : chi (D.graph.induce (Y : Set _)) > loss D.graph (Y : Set _) := by
    rw [hy,hl,D.chi_induced_edge x y ha]
    decide
  obtain ⟨_,_,ρ,hReq,_,_⟩ := D.lemma42_root_contextual H96 T96 S96 rfl Y hcard hdef
  rw [←hy]
  exact ⟨D.ObstructionIndices ρ Y,D.Labels ρ Y,inferInstance,inferInstance,
    D.indexedObstruction ρ Y,D.allowedSet ρ Y,hReq⟩

end DoubleCritical.FixedPointRequests

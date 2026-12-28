module

public import DoubleCritical.Lemma51MarkedUniformOuterInputs
public import DoubleCritical.CommonInnerJoinMargins
public import DoubleCritical.MarkedBaseConsecutiveUniversality
public import DoubleCritical.PhaseOriginalMarkIndex
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Theorem 1.2 with the original nonempty finite graph and hereditary
clique family. All choices come from the same actual phase sample, then
one inner join and two consecutive outer dimensions. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth DoubleCritical.ProductIsolation

universe u

theorem double_critical_universality
    {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
    (K : Finset (Finset α)) (G₀ : SimpleGraph α)
    (hsingle : ∀ x : α, ({x} : Finset α)∈K)
    (hhered : ∀ X∈K,∀ Y,Y⊆X → Y∈K)
    (hKclique : ∀ X∈K,∀ x∈X,∀ y∈X,x≠y → G₀.Adj x y) :
    ∃ k₀ : ℕ,∀ k : ℕ,k₀≤k →
      MarkedCounterexampleAt G₀
        (fun X : Set α => min (faceLoss K X.toFinite.toFinset+1) (chi (G₀.induce X))) k := by
  obtain ⟨x⟩ := ‹Nonempty α›
  have hempty : ∅∈K := hhered {x} (hsingle x) ∅ (Finset.empty_subset _)
  obtain ⟨d,_,_,_,hdata⟩ :=
    lemma51_marked_uniform_outer_inputs K G₀ hempty hsingle hhered hKclique
  let fieldF : Fintype (Lemma51Field d) := lemma51FieldFintype d
  let fieldDec : DecidableEq (Lemma51Field d) := Classical.decEq _
  obtain ⟨i,b₀,A,hc,hroom,hd,hclique,ω,H,T,_,i₀,Aline,enum,NX,
    _,_,_,hmarks,hAdj,hrec,_,_,_,_,hV,_,hnV,_,hno,hbit,hNX,hcost,_,hcover,hmarked,hprofile⟩ := hdata
  let D := sampleGraph A hc hroom hd (G₀.map i) hclique ω
  let V := Vertices (Block (Lemma51Field d) (MGeneral d)) d
  let P := Phases (Block (Lemma51Field d) (MGeneral d)) d
  let R := uniformCopyCount (Fintype.card V) (Fintype.card P) (max 3 (Fintype.card α))
  let J := copyJoin (I:=Fin R) D.graph
  let Q := OuterTargets J D.prescribedMarkedGraph D.markedRecognition
  let Xq : Q→Set (Fin R×V) := outerTargetSet (D.phaseOuterMark i₀)
  let H' : D.Conditions (3^(d-1)) (9*3^(d-1)) (qGeneral d) (max 3 (Fintype.card α)) := H
  let T' : D.Types H' := T
  let Nbit := commonBitNeighborhood D.graph i₀ (D.vertexType H' T')
  let enumQ : DecidableEq Q := Classical.decEq _
  let enumLine : ∀ t : Q,Fintype (Aline t) := enum
  let phaseNonempty : Nonempty P := by
    obtain ⟨π,_⟩ := T'.eachVertexSpecial (b₀,fun _=>0)
    exact ⟨π⟩
  have hp : 1≤pGeneral d := by
    unfold pGeneral
    have hpos : 0<(3:ℕ)^(d-1) := Nat.pow_pos (by decide)
    omega
  have hR : 2≤R := by unfold R uniformCopyCount; omega
  have hFchi : chi D.graph=10*pGeneral d := by
    rw [D.chi_exact H' rfl]
    unfold pGeneral
    ring
  have hVmin : 40*pGeneral d≤Fintype.card V := by
    rw [hV]
    exact hnV
  obtain ⟨hpR,hJ,hJsize,hnb⟩ :=
    common_inner_join_margins D.graph (D.vertexType H' T') i₀ hp hR hFchi hVmin
  have hOldProfile : MarkedProfile D.prescribedMarkedGraph J (D.phaseOuterMark i₀) D.markedRecognition :=
    copyJoin_marked_profile D.prescribedMarkedGraph D.graph i₀
      (⟨Subtype.val,Subtype.val_injective⟩ : D.marks↪V) D.markedRecognition hprofile
  obtain ⟨w,_,hall⟩ := marked_universality_from_outer_inputs
    D.prescribedMarkedGraph D.markedRecognition J (D.phaseOuterMark i₀) Xq Nbit NX
    (R*pGeneral d) hpR hJ hJsize hnb hno hOldProfile hmarked hcover hbit hNX hcost
  obtain ⟨e,he,hr⟩ := D.phase_original_mark_index K G₀ (i.trans (tag b₀)) hmarks hAdj hrec
  refine ⟨(w*chi J+1-1)*((w+1)*chi J+1),?_⟩
  intro k hk
  obtain ⟨n,F,m,hDC,hn,hχ,hno',hdegree,hminor,hp'⟩ := hall k hk
  have hfinal := marked_min_profile_pullback G₀ D.prescribedMarkedGraph F e he m
    D.markedRecognition (fun X : Set α => faceLoss K X.toFinite.toFinset) hr hp'
  exact ⟨n,F,e.trans m,hDC,hn,hχ,hno',hdegree,hminor,hfinal⟩

end DoubleCritical.SpecialForms

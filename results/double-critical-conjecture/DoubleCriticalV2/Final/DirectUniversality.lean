module

public import DoubleCriticalV2.Final.DirectPhaseAssembly
public import DoubleCriticalV2.Final.DirectOriginalMarked
public import DoubleCriticalV2.Realization.Lemma41RootFullRealization
public import DoubleCritical.Lemma51MarkedUniformOuterInputs
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! The revised Theorem 1.2. The sole root realization is fixed first.
One direct layout is constructed at each of two consecutive dimensions
using the same local request bounds, and their actual marked profiles
give the unchanged coprime threshold. The prior V1 uniform-input
module is imported only for its scalar general_phase_size_margin. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane ExplicitGrowth ProductIsolation V2

universe u

theorem direct_double_critical_universality
    {α : Type u} [Fintype α] [DecidableEq α] [Nonempty α]
    (K : Finset (Finset α)) (G₀ : SimpleGraph α)
    (hsingle : ∀ x : α, ({x} : Finset α)∈K)
    (hhered : ∀ X∈K,∀ Y,Y⊆X → Y∈K)
    (hKclique : ∀ X∈K,∀ x∈X,∀ y∈X,x≠y → G₀.Adj x y) :
    ∃ k₀ : ℕ,∀ k : ℕ,k₀≤k →
      MarkedCounterexampleAt G₀
        (fun X : Set α => min (faceLoss K X.toFinite.toFinset+1) (chi (G₀.induce X))) k := by
  classical
  obtain ⟨x⟩ := ‹Nonempty α›
  have hempty : ∅∈K := hhered {x} (hsingle x) ∅ (Finset.empty_subset _)
  obtain ⟨d,_,_,_,hdata⟩ :=
    lemma41_marked_realization K G₀ hempty hsingle hhered hKclique
  let fieldF : Fintype (Lemma51Field d) := lemma51FieldFintype d
  let fieldDec : DecidableEq (Lemma51Field d) := Classical.decEq _
  obtain ⟨i,b₀,A,hc,hroom,hd,hclique,ω,H,T,S,_,_,_,hmarks,hAdj,hrec,_,_,hm,_,hV⟩ := hdata
  let D := sampleGraph A hc hroom hd (G₀.map i) hclique (rootPhaseLift A ω)
  let V := Vertices (Block (Lemma51Field d) (MGeneral d)) d
  let P := Phases (Block (Lemma51Field d) (MGeneral d)) d
  let h := max 3 (Fintype.card α)
  let H' : D.Conditions (3^(d-1)) (9*3^(d-1)) (qGeneral d) h := H
  let T' : D.RootTypes H' := T
  let S' : D.Separators H' := S
  let phaseNonempty : Nonempty P := by
    obtain ⟨π,_⟩ := T'.eachVertexSpecial (b₀,fun _=>0)
    exact ⟨π⟩
  obtain ⟨hmlo,hnV⟩ := general_phase_size_margin hd
  let blockNontrivial : Nontrivial (Block (Lemma51Field d) (MGeneral d)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [hm]; omega)
  have hroot : Function.Surjective D.root := by
    intro b
    obtain ⟨π,hπ⟩ := T'.eachVertexSpecial (b,fun _=>0)
    exact ⟨π,(D.specialRoot π _ hπ).symm⟩
  have hq : 2≤qGeneral d := by unfold qGeneral; omega
  have hno := D.phase_no_universal H' hroot hq
  have hp : 1≤pGeneral d := by
    unfold pGeneral
    have hpos : 0<(3:ℕ)^(d-1) := Nat.pow_pos (by decide)
    omega
  have ht : chi D.graph=10*pGeneral d := by
    rw [D.chi_exact H' rfl]
    unfold pGeneral
    ring
  have hVmin : 40*pGeneral d≤Fintype.card V := by rw [hV]; exact hnV
  have hh : 2≤h := by unfold h; omega
  change D.marks=(Finset.univ : Finset α).map (i.trans (tag b₀)) at hmarks
  have hMark : Fintype.card D.marks≤h := by
    rw [Fintype.card_coe,hmarks,Finset.card_map,Finset.card_univ]
    exact le_max_right _ _
  let s0 := Fintype.card V+h
  let b := Fintype.card P+h*(Fintype.card P+h+1)
  let j := Nat.clog 2 (s0*(b+4))
  let R := directFreeWidth b j
  have hcap : s0*(b+4)≤2^j := selector_capacity_clog s0 b
  obtain ⟨N,hN,hRN,hcount,hcount'⟩ :=
    exists_direct_consecutive_dimensions R (Fintype.card V) h
  have base (n : ℕ) (hn : 3≤n) (hRn : 2*R≤n)
      (hRoom : directTargetBound n (Fintype.card V) h<2^(n-2*R)) :
      MarkedCounterexampleAt D.prescribedMarkedGraph
        (fun X => min (D.markedRecognition X+1) (chi (D.prescribedMarkedGraph.induce X)))
        (n*chi D.graph+1) := by
    let i₀ : Fin n := ⟨0,by omega⟩
    have hL : Fintype.card
        (DirectTargets D.graph D.prescribedMarkedGraph D.markedRecognition n)<
          2^(n-2*R) :=
      (direct_target_card (N:=n) D.graph D.prescribedMarkedGraph D.markedRecognition h hMark).trans_lt hRoom
    obtain ⟨A',enum,Nb,hE,hDC,hA,hstrict,hslice⟩ :=
      D.phase_direct_extension H' T' S' rfl hh (N:=n) (b:=b) (s0:=s0) (j:=j)
        hRn le_rfl le_rfl hcap hL i₀
    let _ : Fintype A' := enum
    exact direct_marked_base D.graph Nb D.prescribedMarkedGraph
      (⟨Subtype.val,Subtype.val_injective⟩ : D.marks↪V) D.markedRecognition
      i₀ hn hp ht hVmin hno hA (D.phase_marked_profile H' rfl) hE hDC hstrict hslice
  have ha := base N hN hRN hcount
  have hb := base (N+1) (by omega) (by omega) hcount'
  have hpositive : 0<chi D.graph := by omega
  refine ⟨(N*chi D.graph+1-1)*((N+1)*chi D.graph+1),?_⟩
  exact direct_marked_original_threshold D K G₀ (i.trans (tag b₀))
    hmarks hAdj hrec (chi D.graph) N hpositive (by omega) ha hb

end DoubleCritical.SpecialForms

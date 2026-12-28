module

public import DoubleCritical.PhaseTriangleDeficiency
public import DoubleCritical.ConstructedSplitIntervalCore
public import DoubleCritical.PhaseFixed96OuterInputs
public import DoubleCritical.ExplicitBaseHeadline
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

/-! The actual Appendix A unmarked construction and all iterated cones, Corollary 8.2. -/
@[expose] public section
namespace DoubleCritical

open ProductIsolation

namespace SpecialForms

open IncidencePlane ExplicitConstants ExplicitGrowth

/-- The explicit d=96 unmarked construction, with its actual selected
phase graph, old joined factors, and stable cube extension, has exactly
the claimed split interval in every iterated cone. -/
theorem explicit96_constructed_split_interval :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsDoubleCritical G ∧ G≠⊤ ∧ chi G=kStar ∧
      (∀ x : V,¬G.IsUniversal x) ∧ Split82Certificate G ∧
      ∀ j a b : ℕ,2≤a→2≤b→a+b=kStar+j+1 →
        ((∃ X : Set (Split82ConeType V j),
          a≤chi ((split82ConeGraph G j).induce X) ∧
          b≤chi ((split82ConeGraph G j).induce Xᶜ)) ↔ 3≤a ∧ 3≤b) := by
  classical
  let fieldF : Fintype (Lemma51Field 96) := lemma51FieldFintype 96
  let fieldDec : DecidableEq (Lemma51Field 96) := Classical.decEq _
  obtain ⟨b₀,A,hc,hroom,hd,hclique,ω,H,T,S,_,_,_,_,_,hm,hP,hV⟩ :=
    lemma51_unmarked_realization96
  let D := sampleGraph A hc hroom hd (⊥ : SimpleGraph (TernaryWord 96)) hclique ω
  let H96 : D.Conditions p96 s96 q96 3 := H
  let T96 : D.Types H96 := T
  let S96 : D.Separators H96 := S
  let phaseNonempty : Nonempty (Phases (Block (Lemma51Field 96) (MGeneral 96)) 96) := by
    obtain ⟨π,_⟩ := T96.eachVertexSpecial (b₀,fun _=>0)
    exact ⟨π⟩
  let blockNontrivial : Nontrivial (Block (Lemma51Field 96) (MGeneral 96)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [hm]; decide)
  have hroot : Function.Surjective D.root := by
    intro b
    obtain ⟨π,hπ⟩ := T96.eachVertexSpecial (b,fun _=>0)
    exact ⟨π,(D.specialRoot π _ hπ).symm⟩
  obtain ⟨ι⟩ : Nonempty (Fin 3 ↪ Block (Lemma51Field 96) (MGeneral 96)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,hm]; decide)
  have hspace : 2*Fintype.card (Phases (Block (Lemma51Field 96) (MGeneral 96)) 96) <
      Fintype.card (TernaryWord 96) := by
    rw [hP,ternary_word_card hd]
    decide
  obtain ⟨C,hC,hLC⟩ := D.split82_phase_triangle H96 T96
    (show s96=9*p96 from rfl) (show D.block=Prod.fst from rfl) ι (fun _=>0) hspace
  obtain ⟨X,Nbit,Aline,enum,NX,hJ,hno,hbit,hNX,hcost,hbound,hlist⟩ :=
    D.phase_fixed96_edge_inputs H96 T96 S96 hV hP hroot
  let J := copyJoin (I:=Fin R96) D.graph
  let _ : ∀ t,Fintype (Aline t) := enum
  let i : Fin R96 := ⟨0,by decide⟩
  let Cj : Set (Fin R96×Vertices (Block (Lemma51Field 96) (MGeneral 96)) 96) :=
    copyVertexMark i '' C
  have hCj : chi (J.induce Cj)=3 := (split82_copy_chi D.graph i C).trans hC
  have hLCj : loss J Cj=1 := (copyJoin_loss_set D.graph i C).trans hLC
  have hw : 2≤w96 := by decide
  have hb : 2*w96*Fintype.card (LossOneEdges J)<2^(w96-1) :=
    appendixA_line_budget _ hbound
  obtain ⟨Sched,_,hχ,_,hDC⟩ :=
    Cube.simultaneous_extension_theorem J X Nbit NX w96 hbit hNX hcost hw hb
  let E := Sched.builtData J Nbit NX hNX
  have hbase : chi E.simultaneousGraph=kStar := by
    change chi E.simultaneousGraph=w96*chi J+1 at hχ
    rw [hχ,hJ,←Nat.mul_assoc]
    exact exact_k_star.1
  have hnoNew : ∀ a : Σ c,Sched.scheduledAdded Aline c,∃ b : Σ c,Sched.scheduledAdded Aline c,a≠b :=
    Sched.scheduled_added_has_other hw J Nbit NX hNX
  have hnoAll : ∀ v,¬E.simultaneousGraph.IsUniversal v :=
    stable_extension_no_universal (copyJoin J) E.simultaneousNeighborhood
      (copyJoin_no_universal J hno) hnoNew
  have hFinalDC := hDC hlist
  have hnotop : E.simultaneousGraph≠⊤ := by
    intro he
    obtain ⟨v⟩ := hFinalDC.1.nonempty
    exact hnoAll v (SimpleGraph.eq_top_iff_forall_isUniversal.mp he v)
  have hseed : Split82Certificate E.simultaneousGraph :=
    split82_simultaneous_seed J w96 E.simultaneousNeighborhood hw Cj hCj hLCj hFinalDC hχ
  let V' : Type := (Fin w96×(Fin R96×Vertices (Block (Lemma51Field 96) (MGeneral 96)) 96)) ⊕
    (Σ c,Sched.scheduledAdded Aline c)
  let enumFinal : Fintype V' := inferInstance
  refine ⟨V',enumFinal,E.simultaneousGraph,hFinalDC,hnotop,hbase,hnoAll,hseed,?_⟩
  intro j a b ha hb hab
  have hh := split82_iterated_cone E.simultaneousGraph hseed j
  let _ : Finite (Split82ConeType V' j) := split82_cone_finite j
  apply split82_certificate_iff _ hh.1 a b ha hb
  rw [hh.2,hbase]
  exact hab

end SpecialForms
end DoubleCritical

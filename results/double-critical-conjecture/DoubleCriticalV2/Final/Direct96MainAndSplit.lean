module

public import DoubleCriticalV2.Final.DirectPhaseAssembly
public import DoubleCriticalV2.Realization.Lemma41RootFullRealization
import Lean.Elab.Tactic.Omega

/-! The revised Appendix A graph: the actual d=96 root realization
and its one direct N=2^100 extension. Both headline and split
certificate concern this same constructed graph. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane ExplicitConstants ExplicitGrowth ProductIsolation V2

/-- The numerical room is established while the dimension is still
symbolic. In particular, the astronomically large cube cardinality
is never computed by specializing a kernel reduction of Nat.pow. -/
private theorem direct_assembled_headline
    {V P B K : Type} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
    [Fintype B] [DecidableEq B] [Nonempty P]
    (D : PhaseData V P B K) {p s q h : ℕ}
    (H : D.Conditions p s q h) (T : D.RootTypes H) (S : D.Separators H)
    (hs : s=9*p) (hh : 2≤h)
    (N b s0 j budget exponent : ℕ) (hn : 2≤N)
    (hwidth : 2*directFreeWidth b j≤N)
    (hb : Fintype.card P+h*(Fintype.card P+h+1)≤b)
    (hL : Fintype.card V+h≤s0) (hcap : s0*(b+4)≤2^j)
    (hcard : Fintype.card
      (DirectTargets D.graph D.prescribedMarkedGraph D.markedRecognition N)≤budget)
    (hbudget : budget<2^exponent)
    (hexp : exponent≤N-2*directFreeWidth b j)
    (hk : N*chi D.graph+1=kStar)
    (hno : ∀ x : V,¬D.graph.IsUniversal x)
    (C : Set V) (hC : chi (D.graph.induce C)=3) (hLC : loss D.graph C=1) :
    MainCounterexampleClaim ∧
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsDoubleCritical G ∧ G≠⊤ ∧ chi G=kStar ∧
      (∀ x : V,¬G.IsUniversal x) ∧ Split82Certificate G ∧
      ∀ j a b : ℕ,2≤a→2≤b→a+b=kStar+j+1 →
        ((∃ X : Set (Split82ConeType V j),
          a≤chi ((split82ConeGraph G j).induce X) ∧
          b≤chi ((split82ConeGraph G j).induce Xᶜ)) ↔ 3≤a ∧ 3≤b) := by
  classical
  have hcount : Fintype.card
      (DirectTargets D.graph D.prescribedMarkedGraph D.markedRecognition N)<
        2^(N-2*directFreeWidth b j) :=
    (hcard.trans_lt hbudget).trans_le
      (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hexp)
  let i₀ : Fin N := ⟨0,by omega⟩
  obtain ⟨A,enum,Nb,hE,hDC,hA,_,_⟩ :=
    D.phase_direct_extension H T S hs hh (N:=N) (b:=b) (s0:=s0) (j:=j)
      hwidth hb hL hcap hcount i₀
  let _ : Fintype A := enum
  let G := extensionGraph (copyJoin (I:=Fin N) D.graph) Nb
  have hχ : chi G=N*chi D.graph+1 := by
    have he := hE.2.2.2.1
    rw [chi_copyJoin,Fintype.card_fin] at he
    exact he
  have hK : chi G=kStar := hχ.trans hk
  have hno' := direct_no_universal D.graph Nb hno hA
  have hntop : G≠⊤ := by
    intro he
    obtain ⟨x⟩ := hDC.1.nonempty
    exact hno' x (SimpleGraph.eq_top_iff_forall_isUniversal.mp he x)
  have hseed := split82_simultaneous_seed D.graph N Nb hn C hC hLC hDC hχ
  refine ⟨headline_of_explicit_base G hDC hK hno',_,inferInstance,G,hDC,hntop,hK,hno',hseed,?_⟩
  intro j a b ha hb hab
  have hcone := split82_iterated_cone G hseed j
  let _ : Finite (Split82ConeType ((Fin N×V)⊕A) j) := split82_cone_finite j
  apply split82_certificate_iff _ hcone.1 a b ha hb
  rw [hcone.2,hK]
  exact hab

theorem direct96_main_and_split :
    MainCounterexampleClaim ∧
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
  obtain ⟨b₀,A,hc,hroom,hd,hclique,ω,H,T,S,_,_,_,hmarks,_,hm,hP,hV⟩ :=
    lemma41_unmarked_realization96
  let D := sampleGraph A hc hroom hd (⊥ : SimpleGraph (TernaryWord 96))
    hclique (rootPhaseLift A ω)
  let H96 : D.Conditions p96 s96 q96 3 := H
  let T96 : D.RootTypes H96 := T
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
  have hno := D.phase_no_universal H96 hroot (by decide : 2≤q96)
  have hχ : chi D.graph=t96 := by
    rw [D.chi_exact H96 (show s96=9*p96 from rfl)]
    unfold s96 t96
    omega
  obtain ⟨ι⟩ : Nonempty (Fin 3 ↪ Block (Lemma51Field 96) (MGeneral 96)) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin,hm]; decide)
  have hspace : 2*Fintype.card (Phases (Block (Lemma51Field 96) (MGeneral 96)) 96) <
      Fintype.card (TernaryWord 96) := by
    rw [hP,ternary_word_card hd]
    decide
  obtain ⟨C,hC,hLC⟩ := D.split72_root_phase_triangle H96 T96
    (show s96=9*p96 from rfl) (show D.block=Prod.fst from rfl) ι (fun _=>0) hspace
  change D.marks=∅ at hmarks
  let _ : IsEmpty D.marks := ⟨fun x => by
    let v : Vertices (Block (Lemma51Field 96) (MGeneral 96)) 96 := x.val
    have hx : v∈D.marks := x.property
    have hfalse : v∈(∅ : Finset _) :=
      Eq.mp (congrArg (fun S : Finset _ => v∈S) hmarks) hx
    exact Finset.notMem_empty v hfalse⟩
  have hcard : Fintype.card
      (DirectTargets D.graph D.prescribedMarkedGraph D.markedRecognition directN96)≤
        directN96*n96^2 := by
    have hh := direct_unmarked_target_card
      (N:=directN96) D.graph D.prescribedMarkedGraph D.markedRecognition
    rw [hV] at hh
    exact hh
  obtain ⟨hcap,_,hn,hwidth,hbudget,_,hexp⟩ := direct96_numeric_budget
  unfold directR96 at hwidth hexp
  have hb : Fintype.card (Phases (Block (Lemma51Field 96) (MGeneral 96)) 96)+
      3*(Fintype.card (Phases (Block (Lemma51Field 96) (MGeneral 96)) 96)+3+1)≤directB96 := by
    rw [hP]
    unfold directB96
    omega
  have hL : Fintype.card (Vertices (Block (Lemma51Field 96) (MGeneral 96)) 96)+3≤n96+3 := by
    rw [hV]
  have hK : directN96*chi D.graph+1=kStar := by
    rw [hχ]
    exact direct96_chromatic_constants.1
  exact direct_assembled_headline D H96 T96 S96 (show s96=9*p96 from rfl) (by decide : 2≤3)
    directN96 directB96 (n96+3) 300 (directN96*n96^2) 530 (by omega) hwidth hb hL hcap
    hcard hbudget ((by decide : 530≤531).trans hexp) hK hno C hC hLC

/-- Revised Theorem 1.1, using only the actual direct fixed96 graph. -/
theorem direct96_main_counterexample : MainCounterexampleClaim :=
  direct96_main_and_split.1

end DoubleCritical.SpecialForms

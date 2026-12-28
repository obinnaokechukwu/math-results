module

public import DoubleCritical.Lemma51FullRealization
public import DoubleCritical.PhaseUniformOuterInputs
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Choose the actual marked Lemma 5.1 realization once and use precisely
its selected phase graph, types and separators for the common old join.
The outer target list includes every strict marked subset as well as
all old loss-one edges. -/

@[expose] public section
namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ExplicitGrowth DoubleCritical.ProductIsolation
open scoped BigOperators

universe u

theorem general_phase_size_margin {d : ℕ} (hd : 1≤d) :
    14≤mGeneral d ∧ 40*pGeneral d≤nGeneral d := by
  have hD : 0<DGeneral d := by
    unfold DGeneral leastPower
    exact Nat.pow_pos (by decide)
  have hDsq : 1≤(DGeneral d)^2 := by
    have hp : 0<(DGeneral d)^2 := Nat.pow_pos hD
    omega
  have hM : 4096≤4096*d := by omega
  have hprod := Nat.mul_le_mul hDsq hM
  have hm : 14≤mGeneral d := by
    unfold mGeneral MGeneral
    rw [Nat.mul_assoc]
    exact (show 14≤2*(1*4096) from by decide).trans (Nat.mul_le_mul_left 2 hprod)
  refine ⟨hm,?_⟩
  unfold nGeneral
  calc
    40*pGeneral d ≤ (3*14)*pGeneral d := Nat.mul_le_mul_right _ (by decide)
    _ = (3*pGeneral d)*14 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hm

theorem lemma51_marked_uniform_outer_inputs
    {α : Type u} [Fintype α] [DecidableEq α]
    (K : Finset (Finset α)) (G₀ : SimpleGraph α)
    (hempty : ∅∈K) (hsingle : ∀ x : α, ({x} : Finset α)∈K)
    (hhered : ∀ X∈K,∀ Y,Y⊆X → Y∈K)
    (hKclique : ∀ X∈K,∀ x∈X,∀ y∈X,x≠y → G₀.Adj x y) :
    ∃ d : ℕ,
      10*max 3 (Fintype.card α)+K.card+10≤d ∧
      GeneralNumericCertificate d (max 3 (Fintype.card α)) ∧
      (∀ e : ℕ,10*max 3 (Fintype.card α)+K.card+10≤e →
        GeneralNumericCertificate e (max 3 (Fintype.card α)) → d≤e) ∧
      let _fieldF : Fintype (Lemma51Field d) := lemma51FieldFintype d
      let _fieldDec : DecidableEq (Lemma51Field d) := Classical.decEq _
      ∃ i : α ↪ TernaryWord d,
      ∃ b₀ : Block (Lemma51Field d) (MGeneral d),
      ∃ A : SpecialSetCertificate b₀ ((Finset.univ : Finset α).map i)
        (K.map (markFaceEmbedding i)) (max 3 (Fintype.card α)),
      ∃ hc : Fintype.card (Lemma51Field d)=2*lemma51Half d,
      ∃ hroom : (6*d+3)*3*qGeneral d≤lemma51Half d,
      ∃ hd : 1≤d,
      ∃ hclique : ∀ X∈K.map (markFaceEmbedding i),∀ x∈X,∀ y∈X,x≠y → (G₀.map i).Adj x y,
      ∃ ω : PhaseSamples A,
      let D := sampleGraph A hc hroom hd (G₀.map i) hclique ω
      let V := Vertices (Block (Lemma51Field d) (MGeneral d)) d
      let P := Phases (Block (Lemma51Field d) (MGeneral d)) d
      let h := max 3 (Fintype.card α)
      ∃ H : D.Conditions (3^(d-1)) (9*3^(d-1)) (qGeneral d) h,
      ∃ T : D.Types H,
      ∃ _S : D.Separators H,
      let R := uniformCopyCount (Fintype.card V) (Fintype.card P) h
      let J := copyJoin (I:=Fin R) D.graph
      let Q := OuterTargets J D.prescribedMarkedGraph D.markedRecognition
      ∃ i₀ : Fin R,
      let Xq : Q→Set (Fin R×V) := outerTargetSet (D.phaseOuterMark i₀)
      ∃ (Aline : Q→Type) (_ : ∀ t,Fintype (Aline t)) (NX : ∀ t,Aline t→Set (Fin R×V)),
        H.witness=sampleWitnesses A hc hroom hd ω ∧ T.blockType=ω.2.2 ∧
        Lemma51SampleFacts hc hroom A hd (G₀.map i) hclique ω H T ∧
        D.marks=(Finset.univ : Finset α).map (i.trans (tag b₀)) ∧
        (∀ x y : α,D.graph.Adj ((i.trans (tag b₀)) x) ((i.trans (tag b₀)) y) ↔ G₀.Adj x y) ∧
        (∀ X : Finset α,D.recognitionCount (X.map (i.trans (tag b₀)))=faceLoss K X) ∧
        (∀ X : Finset α,loss D.graph ((X.map (i.trans (tag b₀))) : Set V)=faceLoss K X) ∧
        Fintype.card (Lemma51Field d)=DGeneral d ∧
        Fintype.card (Block (Lemma51Field d) (MGeneral d))=mGeneral d ∧
        Fintype.card P=PGeneral d ∧ Fintype.card V=nGeneral d ∧
        14≤mGeneral d ∧ 40*pGeneral d≤nGeneral d ∧
        chi J=R*(3^(d-1)+9*3^(d-1)) ∧ (∀ x,¬J.IsUniversal x) ∧
        IsExtension J (commonBitNeighborhood D.graph i₀ (D.vertexType H T)) ∧
        (∀ t,IsExtension J (NX t)) ∧
        (∀ t,chi (deleteVertices (extensionGraph J (NX t))
          (joinVertexSet (Xq t) (∅ : Set (Aline t)))) = chi (deleteVertices J (Xq t))) ∧
        Fintype.card Q ≤ (R*Fintype.card V)^2+2^h ∧
        (∀ x y,J.Adj x y → loss J {x,y}=1 → ∃ t,Xq t={x,y}) ∧
        (∀ Y : Set D.marks,D.markedRecognition Y<chi (D.prescribedMarkedGraph.induce Y) →
          ∃ t,Xq t=D.phaseOuterMark i₀ '' Y) ∧
        MarkedProfile D.prescribedMarkedGraph D.graph
          (⟨Subtype.val,Subtype.val_injective⟩ : D.marks↪V) D.markedRecognition := by
  obtain ⟨d,hdmin,cert,hleast,hdata⟩ :=
    lemma51_marked_realization K G₀ hempty hsingle hhered hKclique
  refine ⟨d,hdmin,cert,hleast,?_⟩
  let fieldF : Fintype (Lemma51Field d) := lemma51FieldFintype d
  let fieldDec : DecidableEq (Lemma51Field d) := Classical.decEq _
  obtain ⟨i,b₀,A,hc,hroom,hd,hclique,ω,H,T,S,hW,hT,hfacts,hmarks,hAdj,hrec,hloss,hD,hm,hP,hV⟩ :=
    hdata
  let D := sampleGraph A hc hroom hd (G₀.map i) hclique ω
  let H' : D.Conditions (3^(d-1)) (9*3^(d-1)) (qGeneral d) (max 3 (Fintype.card α)) := H
  let T' : D.Types H' := T
  let S' : D.Separators H' := S
  obtain ⟨hmlo,hnV⟩ := general_phase_size_margin hd
  let phaseNonempty : Nonempty (Phases (Block (Lemma51Field d) (MGeneral d)) d) := by
    obtain ⟨π,_⟩ := T'.eachVertexSpecial (b₀,fun _=>0)
    exact ⟨π⟩
  let blockNontrivial : Nontrivial (Block (Lemma51Field d) (MGeneral d)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [hm]; omega)
  have hroot : Function.Surjective D.root := by
    intro b
    obtain ⟨π,hπ⟩ := T'.eachVertexSpecial (b,fun _=>0)
    exact ⟨π,(D.specialRoot π _ hπ).symm⟩
  have hh : 2≤max 3 (Fintype.card α) := by omega
  have hq : 2≤qGeneral d := by unfold qGeneral; omega
  obtain ⟨i₀,Aline,enum,NX,hchi,hno,hbit,hNX,hcost,hbound,hcover,hmarked,hprofile⟩ :=
    D.phase_uniform_outer_inputs H' T' S' rfl hh hq hroot
  exact ⟨i,b₀,A,hc,hroom,hd,hclique,ω,H',T',S',i₀,Aline,enum,NX,
    hW,hT,hfacts,hmarks,hAdj,hrec,hloss,hD,hm,hP,hV,hmlo,hnV,
    hchi,hno,hbit,hNX,hcost,hbound,hcover,hmarked,hprofile⟩

end DoubleCritical.SpecialForms

module

public import DoubleCritical.Lemma52Contextual
public import DoubleCritical.PhaseOuterGeometry
public import DoubleCritical.ConstructedLocalExtension
public import DoubleCritical.CommonBitExtension
public import DoubleCritical.NoUniversalExtension
public import DoubleCritical.Lemma51FullRealization
import Lean.Elab.Tactic.Omega

/-! Appendix A, edge-only old-join inputs. The marked universality branch
uses its full separate target list; for the explicit unmarked headline
all loss-one edges alone suffice for Lemma 2.2. -/
@[expose] public section

namespace DoubleCritical.PhaseData

open DoubleCritical.ProductIsolation DoubleCritical.ExplicitConstants

universe u v w z
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq P]
variable [Fintype B] [DecidableEq B] [Nonempty P] [Nontrivial K]

theorem phase_fixed96_edge_inputs
    (D : PhaseData V P B K) (H : D.Conditions p96 s96 q96 3)
    (T : D.Types H) (S : D.Separators H)
    (hV : Fintype.card V=n96) (hP : Fintype.card P=P96)
    (hroot : Function.Surjective D.root) :
    let J := copyJoin (I:=Fin R96) D.graph
    let Q := LossOneEdges J
    ∃ (X : Q→Set (Fin R96×V)) (Nbit : Bool→Set (Fin R96×V))
      (Aline : Q→Type) (_ : ∀ t,Fintype (Aline t))
      (NX : ∀ t,Aline t→Set (Fin R96×V)),
      chi J=R96*t96 ∧ (∀ x,¬J.IsUniversal x) ∧
      IsExtension J Nbit ∧ (∀ t,IsExtension J (NX t)) ∧
      (∀ t,chi (deleteVertices (extensionGraph J (NX t))
        (joinVertexSet (X t) (∅ : Set (Aline t))))=chi (deleteVertices J (X t))) ∧
      Fintype.card Q≤(R96*n96)^2+8 ∧
      (∀ x y,J.Adj x y → loss J {x,y}=1 → ∃ t,X t={x,y}) := by
  classical
  dsimp only
  let J := copyJoin (I:=Fin R96) D.graph
  let Q := LossOneEdges J
  let X : Q→Set (Fin R96×V) := fun t => {t.val.1,t.val.2}
  let β := D.vertexType H T
  have hbit := D.bitProperty_of_phase_conditions H T S (show s96=9*p96 from rfl)
  let i₀ : Fin R96 := ⟨0,by decide⟩
  let j₀ : Fin R96 := ⟨1,by decide⟩
  have hij : j₀≠i₀ := by
    intro he
    have hn : (1:ℕ)=0 := congrArg Fin.val he
    omega
  have each (e : Q) :
      ∃ (A : Type) (_ : Fintype A) (N : A→Set (Fin R96×V)),
        IsExtension J N ∧
        chi (deleteVertices (extensionGraph J N)
          (joinVertexSet (X e) (∅ : Set A)))=chi (deleteVertices J (X e)) := by
    obtain ⟨i,x,y,hx,hy,ha,hl⟩ := outer_loss_one_edge_same_factor hbit.1 e
    let Y : Finset V := {x,y}
    have hYset : (Y : Set V)={x,y} := by
      ext v
      simp [Y]
    have hYcard : Y.card≤3 := by
      simp [Y,D.graph.ne_of_adj ha]
    have hdef : loss D.graph (Y : Set V) < chi (D.graph.induce (Y : Set V)) := by
      rw [hYset,hl,D.chi_induced_edge x y ha]
      decide
    obtain ⟨_,_,ρ,hReq,hL,hO⟩ := D.lemma52_contextual H T S
      (show s96=9*p96 from rfl) Y hYcard hdef
    have hL' : Fintype.card (D.Labels ρ Y)≤n96+3 := by
      simpa only [hV] using hL
    have hO' : Fintype.card (D.ObstructionIndices ρ Y)≤4*P96+12 := by
      rw [hP] at hO
      omega
    obtain ⟨A,enum,N,hN,hcost⟩ := appendixA_constructed_local_extension D.graph β hbit i
      (Y : Set V) (D.indexedObstruction ρ Y) (D.allowedSet ρ Y)
      hReq hL' hO' (by simp)
    have ht : X e=(fun v : V => (i,v)) '' (Y : Set V) := by
      change {e.val.1,e.val.2} = _
      rw [hx,hy,hYset]
      ext v
      simp
    rw [ht]
    exact ⟨A,enum,N,hN,hcost⟩
  choose Aline enum NX hNX hcost using each
  have hJ : chi J=R96*t96 := by
    change chi (copyJoin (I:=Fin R96) D.graph)=R96*t96
    have ht : p96+s96=t96 := by
      unfold s96 t96
      omega
    rw [chi_copyJoin,Fintype.card_fin,D.chi_exact H (show s96=9*p96 from rfl),ht]
  have hb : Fintype.card Q≤(R96*n96)^2 := by
    calc
      Fintype.card Q ≤ Fintype.card ((Fin R96×V)×(Fin R96×V)) :=
        Fintype.card_le_of_injective Subtype.val Subtype.val_injective
      _ = (R96*n96)^2 := by simp only [Fintype.card_prod,Fintype.card_fin,hV,pow_two]
  refine ⟨X,commonBitNeighborhood D.graph i₀ β,Aline,enum,NX,hJ,
    copyJoin_no_universal D.graph (D.phase_no_universal H hroot (by decide)),
    commonBitExtension D.graph β hbit i₀ j₀ hij,hNX,hcost,?_,?_⟩
  · change Fintype.card Q≤(R96*n96)^2+8
    exact hb.trans (Nat.le_add_right _ _)
  · intro x y ha hl
    exact ⟨⟨(x,y),ha,hl⟩,rfl⟩

end DoubleCritical.PhaseData

namespace DoubleCritical.SpecialForms

open IncidencePlane DoubleCritical.ProductIsolation DoubleCritical.ExplicitConstants
open DoubleCritical.ExplicitGrowth

/-- Construct the complete finite old-join and all its local target
extensions from the actual unmarked d=96 realization, without a marked
target or any assumed new graph. The simultaneous cube theorem is the
remaining independent construction. -/
theorem explicit96_edge_outer_inputs :
    ∃ (V : Type) (_ : Fintype V) (J : SimpleGraph V)
      (Q : Type) (enumQ : Fintype Q) (X : Q→Set V) (Nbit : Bool→Set V)
      (Aline : Q→Type) (_ : ∀ t,Fintype (Aline t)) (NX : ∀ t,Aline t→Set V),
      chi J=R96*t96 ∧ (∀ x,¬J.IsUniversal x) ∧
      IsExtension J Nbit ∧ (∀ t,IsExtension J (NX t)) ∧
      (∀ t,chi (deleteVertices (extensionGraph J (NX t))
        (joinVertexSet (X t) (∅ : Set (Aline t))))=chi (deleteVertices J (X t))) ∧
      @Fintype.card Q enumQ≤(R96*n96)^2+8 ∧
      (∀ x y,J.Adj x y → loss J {x,y}=1 → ∃ t,X t={x,y}) := by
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
    Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [hm]
      decide)
  have hroot : Function.Surjective D.root := by
    intro b
    obtain ⟨π,hπ⟩ := T96.eachVertexSpecial (b,fun _=>0)
    exact ⟨π,(D.specialRoot π _ hπ).symm⟩
  obtain ⟨X,Nbit,Aline,enum,NX,hJ,hno,hbit,hNX,hcost,hbound,hlist⟩ :=
    D.phase_fixed96_edge_inputs H96 T96 S96 hV hP hroot
  exact ⟨Fin R96 × Vertices (Block (Lemma51Field 96) (MGeneral 96)) 96,
    inferInstance,copyJoin (I:=Fin R96) D.graph,
    LossOneEdges (copyJoin (I:=Fin R96) D.graph),inferInstance,
    X,Nbit,Aline,enum,NX,hJ,hno,hbit,hNX,hcost,hbound,hlist⟩

end DoubleCritical.SpecialForms

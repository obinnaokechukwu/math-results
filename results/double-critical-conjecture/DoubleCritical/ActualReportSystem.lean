module

public import DoubleCritical.ProductEndpoint
public import DoubleCritical.PrivateCover.NarrowLemma31
import Lean.Elab.Tactic.Omega

/-! Proposition 4.1's actual reporting system, made by the manuscript's
padding, least odd power, finite alphabet bound, and Lemma 3.1. The
report, private point, and box cover are constructed by that lemma,
not assumed as arbitrary ReportSystem inputs. Obstruction occurrences
are reindexed without dropping duplicates. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

open DoubleCritical.PrivateCover

theorem reindex_requestConditions {V I J L : Type*} {F : SimpleGraph V}
    {X : Set V} {B : I→Finset L} {Q : L→Set V} (e : I≃J)
    (h : RequestConditions F X B Q) :
    RequestConditions F X (fun j=>B (e.symm j)) Q := by
  have lift (D : Set L) (hD : Transversal B D) :
      Transversal (fun j=>B (e.symm j)) D := fun j => hD (e.symm j)
  refine ⟨h.proper,fun j=>h.block_nonempty (e.symm j),?_,?_,?_⟩
  · intro C
    obtain ⟨i,hi⟩ := h.obstruction C
    exact ⟨e i,by simpa using hi⟩
  · obtain ⟨C,D,hD,hserv⟩ := h.target
    exact ⟨C,D,lift D hD,hserv⟩
  · intro l z hz
    obtain ⟨D,hl,hD,C,hC⟩ := h.incidences l z hz
    exact ⟨D,hl,lift D hD,C,hC⟩

theorem actual_request_counts_positive {V I L : Type*} [Finite V] [Fintype I] [Fintype L]
    {F : SimpleGraph V} {X : Set V} {B : I→Finset L} {Q : L→Set V}
    (h : RequestConditions F X B Q) :
    0<Fintype.card I ∧ 0<Fintype.card L := by
  obtain ⟨C⟩ := colorable_chi F
  obtain ⟨i,_⟩ := h.obstruction C
  obtain ⟨l,_⟩ := h.block_nonempty i
  exact ⟨Fintype.card_pos_iff.mpr ⟨i⟩,Fintype.card_pos_iff.mpr ⟨l⟩⟩

theorem actual_report_system {V I L : Type*} [Finite V] [Fintype I] [Fintype L]
    {F : SimpleGraph V} {X : Set V} {B : I→Finset L} {Q : L→Set V}
    (hV : Nonempty V) (h : RequestConditions F X B Q) :
    ∃ (ell j : ℕ) (width : Fin (Fintype.card I)→ℕ)
      (S : ReportSystem (PaddedLabel L) (Fintype.card I) ell width),
      3≤ell ∧ 0<Fintype.card I ∧ Fintype.card I<ell ∧
      2^j<12*Fintype.card L*(Fintype.card I+3) ∧
      (∀ g,width g≤96*j) ∧
      RequestConditions F X S.blocks (padAllowed Q) := by
  classical
  obtain ⟨hb,hs⟩ := actual_request_counts_positive h
  let b := Fintype.card I
  let s := Fintype.card L
  let e : I≃Fin b := Fintype.equivFin I
  let B0 : Fin b→Finset (PaddedLabel L) := fun g=>padBlock (B (e.symm g))
  have hpadded : RequestConditions F X B0 (padAllowed Q) :=
    reindex_requestConditions e (padding_preserves_requests hV h)
  have hN : 2<3*s*(b+3) := by
    have hmul := Nat.mul_le_mul (show 3≤3*s by omega) (show 4≤b+3 by omega)
    omega
  obtain ⟨j,hj,ho,hQ,hupper,_⟩ := exists_least_odd_power (3*s*(b+3)) hN
  let ell := 2^j/(3*s)
  have hodd : Odd j := ⟨j/2,by omega⟩
  have each (g : Fin b) :
      ∃ n, 0<n ∧ n≤96*j ∧
        ∃ ρ : Word n → ({l : PaddedLabel L // l∈B0 g} × Fin ell),
          ReportingProperties ρ := by
    have hcard := padBlock_bounds (B (e.symm g))
    have ha := padded_alphabet_arithmetic s b (2^j) (B0 g).card hs hb hQ hcard
    have hlower : 2^j/2≤Fintype.card ({l : PaddedLabel L // l∈B0 g} × Fin ell) := by
      rw [Fintype.card_prod,Fintype.card_fin]
      rw [Fintype.card_coe]
      exact ha.2.1.trans ha.2.2.1
    have hhi : Fintype.card ({l : PaddedLabel L // l∈B0 g} × Fin ell)≤2^j := by
      rw [Fintype.card_prod,Fintype.card_fin]
      rw [Fintype.card_coe]
      exact ha.2.2.2.1.trans ha.2.2.2.2
    exact lemma31_narrow j hj hodd _ hlower hhi
  choose width hpos hwidth ρ hρ using each
  let g₀ : Fin b := ⟨0,hb⟩
  have hlen : b+3≤ell :=
    (padded_alphabet_arithmetic s b (2^j) (B0 g₀).card hs hb hQ
      (padBlock_bounds (B (e.symm g₀)))).1
  let S := reportSystemOfPrivateCover B0 hpos (show 3≤ell by omega) ρ hρ
  have hpow : 2^j<12*s*(b+3) := by
    have heq : 4*(3*s*(b+3))=12*s*(b+3) := by
      rw [← Nat.mul_assoc,show 4*(3*s)=12*s by
        rw [← Nat.mul_assoc]]
    rw [← heq]
    exact hupper
  refine ⟨ell,j,width,S,by omega,hb,by omega,hpow,hwidth,?_⟩
  exact hpadded


/-- Proposition 4.1 with its actual report construction and graph
realization. The added vertex set is exactly the valid product subtype.
The report system is constructed, not a premise. The conclusion is
valid for every number of surplus copies; no target-list-size
assumption is used beyond the original local request alphabets.
The optional old joined factor may be empty. -/
theorem proposition41_constructed {V W E I L : Type*}
    [Fintype V] [Fintype W] [Fintype E] [Fintype I] [Fintype L]
    (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E) (β : W→Bool)
    (hF : VertexCritical F) (hbit : BitProperty P β)
    (hH : ∀ x : E,chi (deleteVertices H {x})+1=chi H)
    (X : Set V) (B : I→Finset L) (Q : L→Set V)
    (hReq : RequestConditions F X B Q) :
    ∃ (ell j : ℕ) (width : Fin (Fintype.card I)→ℕ)
      (S : ReportSystem (PaddedLabel L) (Fintype.card I) ell width),
      3≤ell ∧ 0<Fintype.card I ∧ Fintype.card I<ell ∧
      2^j<12*Fintype.card L*(Fintype.card I+3) ∧
      (∀ g,width g≤96*j) ∧
      ∀ extra : ℕ,
        IsExtension (productBase width extra F P H)
          (productNeighbors (E:=E) S (padAllowed Q) β extra) ∧
        chi (deleteVertices (realizedGraph S (padAllowed Q) β extra F P H)
          (joinVertexSet (joinVertexSet X ∅) ∅)) =
        chi (deleteVertices (productBase width extra F P H) (joinVertexSet X ∅)) := by
  obtain ⟨ell,j,width,S,he,hb,hbl,hj,hw,hp⟩ := actual_report_system hF.1 hReq
  refine ⟨ell,j,width,S,he,hb,hbl,hj,hw,?_⟩
  intro extra
  exact realized_extension_and_target_cost S (padAllowed Q) β extra F P H
    he hb hbl hF hbit hH X hp

end DoubleCritical.ProductIsolation

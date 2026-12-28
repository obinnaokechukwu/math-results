module

public import DoubleCritical.ActualReportSystem
public import DoubleCritical.LocalToCommonExtension
import Lean.Elab.Tactic.Omega

/-! Exact statement wrapper for Proposition 4.1. Retain the original
report construction with its least odd exponent and exact alphabet
size, then reindex precisely the requested number of bit copies.
This is a source-only candidate: no C proof rerun or new assumption. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation

open DoubleCritical.PrivateCover
open scoped BigOperators

theorem actual_report_system_exact {V I L : Type*} [Finite V] [Fintype I] [Fintype L]
    {F : SimpleGraph V} {X : Set V} {B : I→Finset L} {Q : L→Set V}
    (hV : Nonempty V) (h : RequestConditions F X B Q) :
    ∃ (ell j : ℕ) (width : Fin (Fintype.card I)→ℕ)
      (S : ReportSystem (PaddedLabel L) (Fintype.card I) ell width),
      3≤ell ∧ 0<Fintype.card I ∧ Fintype.card I<ell ∧
      2^j<12*Fintype.card L*(Fintype.card I+3) ∧
      (∀ g,width g≤96*j) ∧
      3≤j ∧ j%2=1 ∧ 3*Fintype.card L*(Fintype.card I+3)≤2^j ∧
      (∀ k : ℕ,k%2=1 → 3*Fintype.card L*(Fintype.card I+3)≤2^k → j≤k) ∧
      ell=2^j/(3*Fintype.card L) ∧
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
  obtain ⟨j,hj,ho,hQ,hupper,hmin⟩ := exists_least_odd_power (3*s*(b+3)) hN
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
  refine ⟨ell,j,width,S,by omega,hb,by omega,hpow,hwidth,hj,ho,hQ,hmin,rfl,?_⟩
  exact hpadded

/-- Reindex only the bit-slot copies; the distinguished graph and the
optional additional joined factor are unchanged. -/
def productBase_reindex_slots {V W E : Type*} {b extra q : ℕ}
    {width : Fin b→ℕ} (F : SimpleGraph V) (P : SimpleGraph W)
    (H : SimpleGraph E) (e : Slots width extra ≃ Fin q) :
    productBase width extra F P H ≃g
      join F (join (copyJoin (I:=Fin q) P) H) where
  toEquiv := Equiv.sumCongr (Equiv.refl V)
    (Equiv.sumCongr (Equiv.prodCongr e (Equiv.refl W)) (Equiv.refl E))
  map_rel_iff' := by
    rintro (x|x|x) (y|y|y)
    · rfl
    · rfl
    · rfl
    · rfl
    · change (e x.1≠e y.1 ∨ P.Adj x.2 y.2) ↔
        (x.1≠y.1 ∨ P.Adj x.2 y.2)
      simp
    · rfl
    · rfl
    · rfl
    · rfl

theorem productBase_reindex_slots_target {V W E : Type*} {b extra q : ℕ}
    {width : Fin b→ℕ} (F : SimpleGraph V) (P : SimpleGraph W)
    (H : SimpleGraph E) (e : Slots width extra ≃ Fin q) (X : Set V) :
    productBase_reindex_slots F P H e '' (joinVertexSet X ∅) =
      joinVertexSet X (∅ : Set ((Fin q×W)⊕E)) := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases y with x|y
    · exact hy
    · exact False.elim hy
  · intro hz
    rcases z with x|z
    · exact ⟨Sum.inl x,hz,rfl⟩
    · exact False.elim hz

/-- Exact manuscript Proposition 4.1: for the least odd j, the
conclusion holds on every join of F and q copies of P with q at least
96*b*j, with an optional additional vertex-critical joined factor H.
The finite added vertices are the original valid product occurrences. -/
theorem proposition41_exact_slots {V W E I L : Type*}
    [Fintype V] [Fintype W] [Fintype E] [Fintype I] [Fintype L]
    (F : SimpleGraph V) (P : SimpleGraph W) (H : SimpleGraph E) (β : W→Bool)
    (hF : VertexCritical F) (hbit : BitProperty P β)
    (hH : ∀ x : E,chi (deleteVertices H {x})+1=chi H)
    (X : Set V) (B : I→Finset L) (Q : L→Set V)
    (hReq : RequestConditions F X B Q) :
    ∃ j : ℕ, 3≤j ∧ j%2=1 ∧
      3*Fintype.card L*(Fintype.card I+3)≤2^j ∧
      (∀ k : ℕ,k%2=1 → 3*Fintype.card L*(Fintype.card I+3)≤2^k → j≤k) ∧
      ∀ q : ℕ,96*Fintype.card I*j≤q →
        ∃ (A : Type) (_ : Fintype A) (N : A→Set (V⊕((Fin q×W)⊕E))),
          IsExtension (join F (join (copyJoin (I:=Fin q) P) H)) N ∧
          (∀ a : A,∀ z : E,Sum.inr (Sum.inr z) ∈ N a) ∧
          chi (deleteVertices
            (extensionGraph (join F (join (copyJoin (I:=Fin q) P) H)) N)
            (joinVertexSet (joinVertexSet X ∅) ∅)) =
          chi (deleteVertices (join F (join (copyJoin (I:=Fin q) P) H))
            (joinVertexSet X ∅)) := by
  classical
  obtain ⟨ell,j,width,S,he,hb,hbl,_,hw,hj,ho,hQ,hmin,_,hp⟩ :=
    actual_report_system_exact hF.1 hReq
  refine ⟨j,hj,ho,hQ,hmin,?_⟩
  intro q hq
  have hsum : (∑ g,width g)≤96*Fintype.card I*j := by
    calc
      _ ≤ ∑ _g : Fin (Fintype.card I),96*j := Finset.sum_le_sum (fun g _=>hw g)
      _ = _ := by simp [Nat.mul_comm,Nat.mul_left_comm]
  have hfit := hsum.trans hq
  let extra := q-(∑ g,width g)
  let e : Slots width extra ≃ Fin q :=
    Fintype.equivOfCardEq (by
      rw [slots_card,Fintype.card_fin]
      dsimp [extra]
      omega)
  let eG := productBase_reindex_slots F P H e
  let N := productNeighbors (E:=E) S (padAllowed Q) β extra
  have hProp := realized_extension_and_target_cost S (padAllowed Q) β extra F P H
    he hb hbl hF hbit hH X hp
  refine ⟨ProductVertex S,Fintype.ofFinite _,transportNeighborhood eG N,
    isExtension_transport eG N hProp.1,?_,?_⟩
  · intro a z
    exact ⟨Sum.inr (Sum.inr z),True.intro,rfl⟩
  · have hcost := target_cost_transport eG N (joinVertexSet X ∅) hProp.2
    have ht : eG '' joinVertexSet X ∅ =
        joinVertexSet X (∅ : Set ((Fin q×W)⊕E)) :=
      productBase_reindex_slots_target F P H e X
    rw [ht] at hcost
    exact hcost

end DoubleCritical.ProductIsolation

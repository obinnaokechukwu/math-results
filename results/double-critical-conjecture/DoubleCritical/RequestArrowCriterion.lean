module

public import DoubleCritical.RequestArrowObstruction
public import DoubleCritical.RequestFamilyCriterion

/-! Literal Proposition 9.2 family specialization of Lemma 9.3. -/
@[expose] public section
namespace DoubleCritical

universe u v
variable {V : Type u} {A : Type v}

theorem lemma93_request_neighborhoods (F : SimpleGraph V) [Finite V] [Finite A]
    (Q : A → Set V) (hF : VertexCritical F) (_ht : 2 ≤ chi F)
    (h : RequestFamily92 F Q) :
    (∀ a : A, ∀ z ∈ (Q a)ᶜ, RequestClassCondition F (Q a)ᶜ z) ∧
    (∀ a : A, ∀ z ∈ (Q a)ᶜ,
      chi F - 1 ≤ Nat.card {w : V // w ∈ (Q a)ᶜ ∧ F.Adj z w}) ∧
    (∀ a : A, ∀ z ∈ (Q a)ᶜ, ∀ w, RequestArrow F z w → w ∈ (Q a)ᶜ) ∧
    ¬ RequestArrowsStronglyConnected F := by
  obtain ⟨a,b,hab⟩ := h.two
  have hh := request_family_double_critical F Q hF h
  let N : A → Set V := fun a => (Q a)ᶜ
  have hext : IsExtension F N := by
    refine ⟨⟨a⟩,request_proper_neighbor Q h.proper,hF,hh.2.2,?_⟩
    intro c z hz
    exact hh.1.2 (Sum.inr c) (Sum.inl z) hz
  have hinj : Function.Injective N := by
    intro x y he
    apply h.distinct
    have hh' := congrArg (fun S : Set V => Sᶜ) he
    change ((Q x)ᶜ : Set V)ᶜ = ((Q y)ᶜ : Set V)ᶜ at hh'
    exact (compl_compl (Q x)).symm.trans (hh'.trans (compl_compl (Q y)))
  exact lemma93_extension_arrows F N hext hinj ⟨a,b,hab⟩

/-- Under strong connectivity of the arrow digraph, no request family
satisfying the exact Proposition 9.2 conditions exists on F. -/
theorem strongly_connected_arrows_exclude_requests (F : SimpleGraph V)
    [Finite V] [Finite A] (Q : A → Set V) (hF : VertexCritical F)
    (ht : 2 ≤ chi F) (hstrong : RequestArrowsStronglyConnected F) :
    ¬ RequestFamily92 F Q := by
  intro h
  exact (lemma93_request_neighborhoods F Q hF ht h).2.2.2 hstrong

end DoubleCritical

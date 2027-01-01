module

public import DoubleCriticalV2
public import DoubleCriticalV2.Published.Statements

@[expose] public section

namespace TihanyPublished
universe u
theorem direct96_main_counterexample : MainCounterexampleClaim := by
  exact DoubleCritical.SpecialForms.direct96_main_counterexample

theorem direct_kStar_lt_two_pow_254 : kStar < 2 ^ 254 := by
  exact DoubleCriticalV2.direct_kStar_lt_two_pow_254

theorem direct96_main_and_split :
    MainCounterexampleClaim ∧
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
      IsDoubleCritical G ∧ G≠⊤ ∧ chi G=kStar ∧
      (∀ x : V,¬G.IsUniversal x) ∧ Split82Certificate G ∧
      ∀ j a b : ℕ,2≤a→2≤b→a+b=kStar+j+1 →
        ((∃ X : Set (Split82ConeType V j),
          a≤chi ((split82ConeGraph G j).induce X) ∧
          b≤chi ((split82ConeGraph G j).induce Xᶜ)) ↔ 3≤a ∧ 3≤b) := by
  obtain ⟨hm, V, instV, G, hDC, hn, hK, hno, hcert, _⟩ :=
    DoubleCritical.SpecialForms.direct96_main_and_split
  let _ : Fintype V := instV
  refine ⟨hm, V, instV, G, hDC, hn, hK, hno, hcert, ?_⟩
  have hfinite (j : ℕ) : Finite (Split82ConeType V j) := by
    induction j with
    | zero => exact (inferInstance : Finite V)
    | succ j ih =>
      let _ : Finite (Split82ConeType V j) := ih
      change Finite (Split82ConeType V j ⊕ PUnit)
      infer_instance
  have hiter (j : ℕ) : Split82Certificate (split82ConeGraph G j) ∧
      chi (split82ConeGraph G j) = chi G + j := by
    induction j with
    | zero => exact ⟨hcert, (Nat.add_zero _).symm⟩
    | succ j ih =>
      let _ : Finite (Split82ConeType V j) := hfinite j
      refine ⟨DoubleCritical.split82_cone_certificate _ ih.1, ?_⟩
      change chi (cone (split82ConeGraph G j)) = chi G + (j + 1)
      calc
        chi (cone (split82ConeGraph G j)) = chi (split82ConeGraph G j) + 1 :=
          DoubleCritical.chi_cone _
        _ = chi G + (j + 1) := by rw [ih.2, Nat.add_assoc]
  intro j a b ha hb hab
  let _ : Finite (Split82ConeType V j) := hfinite j
  have he := (hiter j).2
  have hk : chi G = kStar := hK
  rw [hk] at he
  apply DoubleCritical.split82_certificate_iff _ (hiter j).1 a b ha hb
  change a+b = chi (split82ConeGraph G j)+1
  rw [he]
  exact hab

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
  obtain ⟨k₀, h⟩ := DoubleCritical.SpecialForms.direct_double_critical_universality
    K G₀ hsingle hhered hKclique
  refine ⟨k₀, fun k hk => ?_⟩
  obtain ⟨n, G, e, hDC, hnt, hchi, hno, hdeg, ⟨B⟩, hprofile⟩ := h k hk
  exact ⟨n, G, e, hDC, hnt, hchi, hno, hdeg,
    ⟨B.branch, B.connected, B.disjoint, B.between⟩, hprofile⟩

end TihanyPublished

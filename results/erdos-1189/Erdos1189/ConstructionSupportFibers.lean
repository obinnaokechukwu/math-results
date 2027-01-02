module
public import Erdos1189.ConstructionSupportKeys
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section
namespace Erdos1189

variable {I:Type*} [DecidableEq I] {Q:I→Type*}
  [∀ a,DecidableEq (Q a)] {b h:ℕ} {large:Fin b ↪ I} {u:I→ℕ} {x:ℕ}
variable (w:ConstructionType large u x→ℕ) (root:ℕ)
  (s:I→Fin h→ℕ) (t:Fin b→ℕ) (l:I→ℕ) (D:ℕ)
  (c:∀ a,Q a→Fin h→ℕ) (W:Fin b→ℕ)

/-- Exact multiplicity of each original support group. -/
def constructionKeyMultiplicity : ConstructionSupportKey Q large u x h→ℕ
  | .pattern A _=>w A
  | .root=>root-b
  | .code a v=>s a v-l a
  | .rootSwitch i=>t i-1
  | .codePrime a q v=>c a q v
  | .switchPrime i j _=>D-W j.val-(if j.val<i then 1 else 0)

/-- A genuine original row consists exactly of its support group
and the finite copy label of that group. -/
def constructionRowKeyEquiv :
    ConstructionRow w root s t l D c W ≃
      Σ K:ConstructionSupportKey Q large u x h,
        Fin (constructionKeyMultiplicity w root s t l D c W K) where
  toFun
    | .inl ⟨A,f,k⟩=>⟨.pattern A f,k⟩
    | .inr (.inl k)=>⟨.root,k⟩
    | .inr (.inr (.inl ⟨a,v,k⟩))=>⟨.code a v,k⟩
    | .inr (.inr (.inr (.inl ⟨i,k⟩)))=>⟨.rootSwitch i,k⟩
    | .inr (.inr (.inr (.inr (.inl ⟨a,q,v,k⟩))))=>⟨.codePrime a q v,k⟩
    | .inr (.inr (.inr (.inr (.inr ⟨i,j,q,k⟩))))=>⟨.switchPrime i j q,k⟩
  invFun
    | ⟨.pattern A f,k⟩=>.inl ⟨A,f,k⟩
    | ⟨.root,k⟩=>.inr (.inl k)
    | ⟨.code a v,k⟩=>.inr (.inr (.inl ⟨a,v,k⟩))
    | ⟨.rootSwitch i,k⟩=>.inr (.inr (.inr (.inl ⟨i,k⟩)))
    | ⟨.codePrime a q v,k⟩=>.inr (.inr (.inr (.inr (.inl ⟨a,q,v,k⟩))))
    | ⟨.switchPrime i j q,k⟩=>.inr (.inr (.inr (.inr (.inr ⟨i,j,q,k⟩))))
  left_inv r:=by
    rcases r with r|r
    · rcases r with ⟨A,f,k⟩
      rfl
    · rcases r with r|r
      · rfl
      · rcases r with r|r
        · rcases r with ⟨a,v,k⟩; rfl
        · rcases r with r|r
          · rcases r with ⟨i,k⟩; rfl
          · rcases r with r|r
            · rcases r with ⟨a,q,v,k⟩; rfl
            · rcases r with ⟨i,j,q,k⟩; rfl
  right_inv r:=by
    rcases r with ⟨K,k⟩
    cases K <;> rfl

theorem constructionRowKey_support (r:ConstructionRow w root s t l D c W) :
    constructionRowSupport r=
      constructionKeySupport (constructionRowKeyEquiv w root s t l D c W r).1 := by
  rcases r with r|r
  · rcases r with ⟨A,f,k⟩;rfl
  · rcases r with r|r
    · rfl
    · rcases r with r|r
      · rcases r with ⟨a,v,k⟩;rfl
      · rcases r with r|r
        · rcases r with ⟨i,k⟩;rfl
        · rcases r with r|r
          · rcases r with ⟨a,q,v,k⟩;rfl
          · rcases r with ⟨i,j,q,k⟩;rfl

/-- Literal support fibers of the original row table have exactly
the recorded multiplicities, not merely a bound. -/
noncomputable def constructionSupportFiberEquiv
    (K:ConstructionSupportKey Q large u x h) :
    {r:ConstructionRow w root s t l D c W // constructionRowSupport r=constructionKeySupport K}
      ≃ Fin (constructionKeyMultiplicity w root s t l D c W K) := by
  let E:=constructionRowKeyEquiv w root s t l D c W
  let T:Type _ := {z:(Σ K:ConstructionSupportKey Q large u x h,
      Fin (constructionKeyMultiplicity w root s t l D c W K)) // z.1=K}
  have h (r:ConstructionRow w root s t l D c W) :
      constructionRowSupport r=constructionKeySupport K ↔ (E r).1=K := by
    rw [constructionRowKey_support]
    exact constructionKeySupport_injective.eq_iff
  let F:{r:ConstructionRow w root s t l D c W // constructionRowSupport r=constructionKeySupport K}≃T :=
    E.subtypeEquiv h
  let G:T≃Fin (constructionKeyMultiplicity w root s t l D c W K) :=
    {toFun:=fun z=>Fin.cast (congrArg (constructionKeyMultiplicity w root s t l D c W) z.property) z.val.2
     invFun:=fun k=>⟨⟨K,k⟩,rfl⟩
     left_inv:=by
       rintro ⟨⟨K',k⟩,he⟩
       change K'=K at he
       subst K'
       rfl
     right_inv:=by intro k;rfl}
  exact F.trans G

theorem constructionSupportFiber_card [Fintype I] [∀ a,Fintype (Q a)]
    (K:ConstructionSupportKey Q large u x h) :
    Fintype.card {r:ConstructionRow w root s t l D c W //
      constructionRowSupport r=constructionKeySupport K} =
       constructionKeyMultiplicity w root s t l D c W K := by
  rw [Fintype.card_congr (constructionSupportFiberEquiv w root s t l D c W K),Fintype.card_fin]

end Erdos1189

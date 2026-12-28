module

public import DoubleCritical.RequestFamilyExtraction
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite
import Mathlib.Logic.Equiv.Set
import Lean.Elab.Tactic.Omega

/-! Proposition 9.2, including the assertion that every counterexample
arises from a maximal stable set, with one vertex per distinct request. -/
@[expose] public section
namespace DoubleCritical

universe u
variable {U : Type u}

def RequestStableSet (G : SimpleGraph U) (S : Set U) : Prop :=
  ∀ x∈S, ∀ y∈S, ¬G.Adj x y

theorem request_maximal_stable [Finite U] (G : SimpleGraph U) (hn : G ≠ ⊤) :
    ∃ S : Set U, (∃ a b : S, a ≠ b) ∧ RequestStableSet G S ∧
      ∀ z : U, z ∉ S → ∃ a∈S, G.Adj z a := by
  classical
  have hp : ∃ x y : U, x ≠ y ∧ ¬G.Adj x y := by
    by_contra h
    apply hn
    ext x y
    change G.Adj x y ↔ x ≠ y
    constructor
    · exact G.ne_of_adj
    · intro hne
      by_contra ha
      exact h ⟨x,y,hne,ha⟩
  obtain ⟨x,y,hxy,hna⟩ := hp
  have hs : RequestStableSet G ({x,y} : Set U) := by
    intro a ha b hb hab
    have ha' : a=x ∨ a=y := by simpa using ha
    have hb' : b=x ∨ b=y := by simpa using hb
    rcases ha' with rfl|rfl
    · rcases hb' with rfl|rfl
      · exact G.irrefl hab
      · exact hna hab
    · rcases hb' with rfl|rfl
      · exact hna hab.symm
      · exact G.irrefl hab
  obtain ⟨S,hS,hmax⟩ := Finite.exists_le_maximal hs
  have hx : x∈S := hS (by simp)
  have hy : y∈S := hS (by simp)
  refine ⟨S,⟨⟨x,hx⟩,⟨y,hy⟩,fun he => hxy (congrArg Subtype.val he)⟩,hmax.1,?_⟩
  intro z hz
  by_contra hno
  have hinsert : RequestStableSet G (insert z S) := by
    intro a ha b hb hab
    rcases (Set.mem_insert_iff.mp ha) with rfl|haS
    · rcases (Set.mem_insert_iff.mp hb) with rfl|hbS
      · exact G.irrefl hab
      · exact hno ⟨b,hbS,hab⟩
    · rcases (Set.mem_insert_iff.mp hb) with rfl|hbS
      · exact hno ⟨a,haS,hab.symm⟩
      · exact hmax.1 a haS b hbS hab
  have hsub : S ⊆ insert z S := fun _ ha => Set.mem_insert_of_mem _ ha
  exact hz (hmax.2 hinsert hsub (Set.mem_insert z S))

noncomputable def stableRequestIso (G : SimpleGraph U) (S : Set U)
    (hs : RequestStableSet G S) :
    extensionGraph (deleteVertices G S)
      (fun a : S => ({z : (Sᶜ : Set U) | ¬G.Adj z.val a.val})ᶜ) ≃g G := by
  classical
  refine {
    toEquiv := (Equiv.sumComm (Sᶜ : Set U) S).trans (Equiv.Set.sumCompl S)
    map_rel_iff' := ?_ }
  intro x y
  cases x with
  | inl x =>
    cases y with
    | inl y => rfl
    | inr a =>
      change G.Adj x.val a.val ↔ ¬ ¬ G.Adj x.val a.val
      exact not_not.symm
  | inr a =>
    cases y with
    | inl y =>
      change G.Adj a.val y.val ↔ ¬ ¬G.Adj y.val a.val
      exact ⟨fun h hno => hno h.symm,fun h => (not_not.mp h).symm⟩
    | inr b =>
      change G.Adj a.val b.val ↔ False
      exact ⟨hs a.val a.property b.val b.property,False.elim⟩

theorem proposition92_every_graph [Finite U] (G : SimpleGraph U)
    (hG : IsDoubleCritical G) (hn : G ≠ ⊤) :
    ∃ S : Set U, ∃ Q : S → Set (Sᶜ : Set U),
      RequestStableSet G S ∧ (∀ z : U, z ∉ S → ∃ a∈S, G.Adj z a) ∧
      (∀ a : S, ∀ z : (Sᶜ : Set U), z ∈ Q a ↔ ¬G.Adj z.val a.val) ∧
      VertexCritical (deleteVertices G S) ∧
      chi (deleteVertices G S)+1=chi G ∧
      RequestFamily92 (deleteVertices G S) Q ∧
      Nonempty (extensionGraph (deleteVertices G S) (fun a => (Q a)ᶜ) ≃g G) := by
  classical
  obtain ⟨S,htwo,hs,hdom⟩ := request_maximal_stable G hn
  have : Finite ((Sᶜ : Set U) ⊕ S) := by
    have := Fintype.ofFinite (Sᶜ : Set U)
    have := Fintype.ofFinite (S : Set U)
    infer_instance
  let F := deleteVertices G S
  let Q : S→Set (Sᶜ : Set U) := fun a => {z | ¬G.Adj z.val a.val}
  let e := stableRequestIso G S hs
  have hdc : IsDoubleCritical (extensionGraph F (fun a=> (Q a)ᶜ)) :=
    doubleCritical_of_iso e.symm hG
  have hd (z : (Sᶜ : Set U)) : ∃ a : S, z ∉ Q a := by
    obtain ⟨a,ha,hadj⟩ := hdom z.val z.property
    exact ⟨⟨a,ha⟩,fun h => h hadj⟩
  obtain ⟨hF,hchi,hReq⟩ := request_family_of_displayed_doubleCritical F Q htwo hd hdc
  refine ⟨S,Q,hs,hdom,fun _ _ => Iff.rfl,hF,?_,hReq,⟨e⟩⟩
  exact hchi.symm.trans (chi_congr e)

theorem proposition92_request_characterization (k : ℕ) (hk : 3≤k) :
    CounterexampleAt k ↔
      ∃ (V A : Type) (_ : Finite V) (_ : Finite A),
        ∃ (F : SimpleGraph V) (Q : A→Set V),
          VertexCritical F ∧ chi F=k-1 ∧ RequestFamily92 F Q := by
  constructor
  · rintro ⟨n,G,hG,hn,hkG⟩
    obtain ⟨S,Q,_,_,_,hF,hchi,hReq,_⟩ := proposition92_every_graph G hG hn
    exact ⟨(Sᶜ : Set (Fin n)),S,inferInstance,inferInstance,deleteVertices G S,Q,
      hF,by omega,hReq⟩
  · rintro ⟨V,A,hV,hA,F,Q,hF,hchi,hReq⟩
    let _ : Finite V := hV
    let _ : Finite A := hA
    have : Finite (V ⊕ A) := by
      have := Fintype.ofFinite V
      have := Fintype.ofFinite A
      infer_instance
    obtain ⟨hG,hn,hc⟩ := request_family_double_critical F Q hF hReq
    exact counterexampleAt_of_finite _ k hG hn (by omega)

end DoubleCritical

module

public import DoubleCritical.FiniteAvoidance
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Lean.Elab.Tactic.Omega

/-! Exact finite experiment underlying the exposure estimates in §6.
A uniformly chosen bijection is represented by the full finite permutation
type. Its restriction to distinct prescribed positions is uniform over
injections, proved by transporting fibers, not assumed.
All ratios are written by cross multiplication. -/

@[expose] public section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
open Function Finset

/-- Expose one position, leaving an injection into the complement. -/
def embeddingSuccEquiv (j : ℕ) (A : Type*) :
    (Fin (j+1) ↪ A) ≃ Σ a : A, (Fin j ↪ {x : A // x ≠ a}) where
  toFun f := ⟨f 0, ⟨fun i => ⟨f i.succ, fun h => Fin.succ_ne_zero i (f.injective h)⟩,
    fun i k h => Fin.succ_injective j (f.injective (congrArg Subtype.val h))⟩⟩
  invFun x := ⟨Fin.cases x.1 (fun i => (x.2 i).val), by
    intro i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;> intro h
    · rfl
    · exact False.elim ((x.2 k).property h.symm)
    · exact False.elim ((x.2 i).property h)
    · exact congrArg Fin.succ (x.2.injective (Subtype.ext h))⟩
  left_inv f := by
    apply Function.Embedding.ext
    intro i
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl
  right_inv x := by
    rcases x with ⟨a,f⟩
    change (⟨a,_⟩ : Σ a : A, Fin j ↪ {x : A // x ≠ a}) = ⟨a,f⟩
    apply congrArg (fun q : Fin j ↪ {x : A // x ≠ a} => (⟨a,q⟩ : Σ a : A, Fin j ↪ {x : A // x ≠ a}))
    apply Function.Embedding.ext
    intro i
    apply Subtype.ext
    rfl

/-- Count injective assignments from the recurrence, without importing an
unavailable precompiled CardEmbedding module. -/
theorem card_embedding_fin (j : ℕ) (A : Type*) [Fintype A] :
    Fintype.card (Fin j ↪ A) = (Fintype.card A).descFactorial j := by
  classical
  induction j generalizing A with
  | zero =>
      rw [Nat.descFactorial_zero,Fintype.card_eq_one_iff]
      refine ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,?_⟩
      intro f
      apply Function.Embedding.ext
      intro i
      exact Fin.elim0 i
  | succ j ih =>
      rw [Fintype.card_congr (embeddingSuccEquiv j A),Fintype.card_sigma]
      simp_rw [ih,show ∀ a : A, Fintype.card {x : A // x ≠ a} = Fintype.card A-1 from
        fun a => by simpa only [Fintype.card_subtype_eq] using
          (Fintype.card_subtype_compl (fun x : A => x=a))]
      simp only [Finset.sum_const,Finset.card_univ,Nat.nsmul_eq_mul]
      cases h : Fintype.card A with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel,Nat.succ_descFactorial_succ]

def restrictPerm {A : Type*} {j : ℕ} (f : Fin j ↪ A) (σ : Equiv.Perm A) : Fin j ↪ A :=
  f.trans σ.toEmbedding

/-- Any two specified injective restrictions have equally many full
bijections completing them. The map actually postcomposes the permutation
by the permutation extending the pair of injections. -/
noncomputable def sameFiber {A : Type*} {j : ℕ} (f g h : Fin j ↪ A) :
    {σ : Equiv.Perm A // restrictPerm f σ=g} ≃
      {σ : Equiv.Perm A // restrictPerm f σ=h} := by
  classical
  let hExt := Equiv.Perm.exists_extending_pair g h g.injective h.injective
  let τ := Classical.choose hExt
  have hτ := Classical.choose_spec hExt
  let e : Equiv.Perm A ≃ Equiv.Perm A :=
    { toFun := fun σ => σ.trans τ
      invFun := fun σ => σ.trans τ.symm
      left_inv := by intro σ; ext a; simp
      right_inv := by intro σ; ext a; simp }
  apply Equiv.subtypeEquiv e
  intro σ
  constructor
  · intro hs
    apply Function.Embedding.ext
    intro i
    change τ (σ (f i))=h i
    rw [show σ (f i)=g i from congrArg (fun k : Fin j ↪ A => k i) hs]
    exact hτ i
  · intro hs
    apply Function.Embedding.ext
    intro i
    apply τ.injective
    change τ (σ (f i))=τ (g i)
    rw [hτ i]
    exact congrArg (fun k : Fin j ↪ A => k i) hs

noncomputable def countFiber {A : Type*} [Fintype A] {j : ℕ}
    (f : Fin j ↪ A) : ℕ := by
  classical
  exact Fintype.card {σ : Equiv.Perm A // restrictPerm f σ=f}

open scoped Classical in
/-- Counting the preimage of any actual finite set of injective restrictions.
This also handles the empty set of restrictions and empty selection. -/
theorem restricted_count {A : Type*} [Fintype A] {j : ℕ}
    (f : Fin j ↪ A) (T : Finset (Fin j ↪ A)) :
    ((Finset.univ : Finset (Equiv.Perm A)).filter
      (fun σ => restrictPerm f σ∈T)).card=T.card*countFiber f := by
  classical
  rw [← Finset.sum_card_fiberwise_eq_card_filter Finset.univ T (restrictPerm f)]
  apply Finset.sum_const_nat
  intro g hg
  rw [← Fintype.card_subtype (fun σ : Equiv.Perm A => restrictPerm f σ=g)]
  exact Fintype.card_congr (sameFiber f g f)

open scoped Classical in
theorem total_perm_count {A : Type*} [Fintype A] {j : ℕ}
    (f : Fin j ↪ A) :
    Fintype.card (Equiv.Perm A) =
      (Fintype.card A).descFactorial j * countFiber f := by
  classical
  simpa [card_embedding_fin] using restricted_count f (Finset.univ : Finset (Fin j ↪ A))

noncomputable def landingEmbeddings {A : Type*} [Fintype A] {j : ℕ} (U : Finset A) :
    Finset (Fin j ↪ A) := by
  classical
  exact Finset.univ.filter (fun g => ∀ i, g i∈U)

/-- The successful restrictions are literally the embeddings into U. -/
noncomputable def landingEquiv {A : Type*} {j : ℕ} (U : Finset A) :
    {g : Fin j ↪ A // ∀ i, g i∈U} ≃ (Fin j ↪ U) where
  toFun g := ⟨fun i => ⟨g.val i,g.property i⟩,
    fun i k h => g.val.injective (congrArg Subtype.val h)⟩
  invFun g := ⟨g.trans (Function.Embedding.subtype (·∈U)),fun i => (g i).property⟩
  left_inv g := by apply Subtype.ext; apply Function.Embedding.ext; intro i; rfl
  right_inv g := by apply Function.Embedding.ext; intro i; rfl

theorem landing_count {A : Type*} [Fintype A] {j : ℕ} (U : Finset A) :
    (landingEmbeddings (j:=j) U).card=U.card.descFactorial j := by
  classical
  unfold landingEmbeddings
  rw [← Fintype.card_subtype (fun g : Fin j ↪ A => ∀ i, g i∈U),
      Fintype.card_congr (landingEquiv U),card_embedding_fin]
  simp

noncomputable def permLanding {A : Type*} [Fintype A] {j : ℕ}
    (f : Fin j ↪ A) (U : Finset A) : Finset (Equiv.Perm A) := by
  classical
  exact Finset.univ.filter (fun σ => ∀ i, σ (f i)∈U)

/-- Exact finite numerator for sampling without replacement. -/
theorem perm_landing_count {A : Type*} [Fintype A] {j : ℕ}
    (f : Fin j ↪ A) (U : Finset A) :
    (permLanding f U).card=U.card.descFactorial j * countFiber f := by
  classical
  have e : permLanding f U = (Finset.univ : Finset (Equiv.Perm A)).filter
      (fun σ => restrictPerm f σ∈landingEmbeddings U) := by
    ext σ
    simp [permLanding,landingEmbeddings,restrictPerm]
  rw [e,restricted_count,landing_count]

open scoped Classical in
/-- The without-replacement step in (13), and the one-position exposure
bound used in (10)/(11), now for an actual uniform bijection sample. -/
theorem perm_landing_ratio {A : Type*} [Fintype A] {j : ℕ}
    (f : Fin j ↪ A) (U : Finset A) :
    (permLanding f U).card*(Fintype.card A)^j ≤
      Fintype.card (Equiv.Perm A)*U.card^j := by
  rw [perm_landing_count,total_perm_count f]
  have h := DoubleCritical.FiniteAvoidance.descending_ratio U.card (Fintype.card A) j
    (Finset.card_le_univ U)
  calc
    _ = (U.card.descFactorial j*(Fintype.card A)^j)*countFiber f := by ac_rfl
    _ ≤ ((Fintype.card A).descFactorial j * U.card^j)*countFiber f :=
      Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

end DoubleCritical.FiniteExposure

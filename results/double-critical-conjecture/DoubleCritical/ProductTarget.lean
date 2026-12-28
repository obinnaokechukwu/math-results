module

public import DoubleCritical.PrivateProduct

/-! §4, target and incidence word choices, still purely combinatorial.
Every inactive product has a fixed disagreed bit and hence the bit-copy
coloring can serve its vertex; the later graph realization proves that
claim about colors using Definition 2.3. -/
@[expose] public section
namespace DoubleCritical.ProductIsolation
open DoubleCritical.PrivateCover

theorem inactive_disagreement {b : ℕ} {width : Fin b → ℕ}
    (p : Product b width) (w : ∀ g, Word (width g)) (h : ¬ Active p w) :
    ∃ (g : Fin b) (k : Fin (width g)) (v : Bool),
      p.factors g k=some v ∧ w g k≠v := by
  classical
  by_contra hn
  apply h
  intro g k v hv
  by_contra hne
  exact hn ⟨g,k,v,hv,hne⟩

/-- Every desired transversal can be selected by choosing independently
one valid label in each report alphabet. Every valid active product
then has a label in the desired transversal. -/
theorem target_word {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (he : 0<ell) (D : Set L)
    (hD : ∀ g, ∃ l∈S.blocks g, l∈D) :
    ∃ w : (g : Fin b) → Word (width g),
      (∀ g, (S.report g (w g)).1∈D) ∧
      ∀ p : Product b width, Valid S p → Active p w → label S p∈D := by
  classical
  have each : ∀ g, ∃ w, (S.report g w).1∈D := by
    intro g
    obtain ⟨l,hl,hd⟩ := hD g
    let i : Fin ell := ⟨0,he⟩
    let k : Fin (width g) := ⟨0,S.positive g⟩
    obtain ⟨w,hw,_⟩ := S.fixedBit g l hl i k false
    exact ⟨w,by simpa [hw] using hd⟩
  let w : (g : Fin b) → Word (width g) := fun g => Classical.choose (each g)
  have hgood : ∀ g, (S.report g (w g)).1∈D := fun g => Classical.choose_spec (each g)
  refine ⟨w,hgood,?_⟩
  intro p hv ha
  have hpoint := active_point hv ha
  simpa [label,hpoint] using hgood p.group

/-- Incidence form: after deleting a specified product, all surviving
active products have a different label in the chosen transversal;
the prescribed bit can still be imposed as required for its neighbor. -/
theorem incidence_word {L : Type*} {b ell : ℕ} {width : Fin b → ℕ}
    (S : ReportSystem L b ell width) (he : 3≤ell)
    (p : Product b width) (hv : Valid S p) (D : Set L)
    (hD : ∀ h, ∃ l∈S.blocks h, l∈D) (hl : label S p∈D)
    (g₀ : Fin b) (k₀ : Fin (width g₀)) (v₀ : Bool)
    (allowed : Permits (p.factors g₀) k₀ v₀) :
    ∃ w : (g : Fin b) → Word (width g),
      Active p w ∧ w g₀ k₀=v₀ ∧
      ∀ q : Product b width, Valid S q → Active q w → q≠p →
        label S q∈D ∧ label S q≠label S p := by
  obtain ⟨w,hp,hDword,hunique,hbit⟩ :=
    isolate_product S he p hv D hD hl g₀ k₀ v₀ allowed
  refine ⟨w,hp,hbit,?_⟩
  intro q hq ha hn
  have hpoint := active_point hq ha
  exact ⟨by simpa [label,hpoint] using hDword q.group,
    fun e => hn (hunique q hq ha e)⟩

end DoubleCritical.ProductIsolation

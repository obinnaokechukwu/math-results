module
public import SharpSparseBases.WitnessAxisPattern

/-! # Literal finite matching enumeration -/
@[expose] public section
namespace SharpSparseBases
open WeightedMarked
universe u v
variable {U : Type u} {V : Type v} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

noncomputable def matchingFamily : Finset (Finset (U×V)) :=
  by classical exact Finset.univ.filter isMatching

omit [DecidableEq U] [DecidableEq V] in
theorem matchingFamily_mem (M : Finset (U×V)) :
    M∈matchingFamily ↔ isMatching M := by classical simp [matchingFamily]

omit [Fintype U] [Fintype V] in
theorem matchingEdges_surj (M : Finset (U×V)) (hM : isMatching M) :
    ∃ D : Finset V,∃ m : {v // v∈D} ↪ U, matchingEdges D m=M := by
  classical
  let D := M.image Prod.snd
  have h (v : {v // v∈D}) : ∃ u, (u,v.val)∈M := by
    obtain ⟨p,hp,hpv⟩ := Finset.mem_image.mp v.property
    exact ⟨p.1,hpv ▸ hp⟩
  let m : {v // v∈D} ↪ U := ⟨fun v => Classical.choose (h v),by
    intro a b hab
    have ha := Classical.choose_spec (h a)
    have hb := Classical.choose_spec (h b)
    exact Subtype.ext (congrArg Prod.snd (hM.1 _ ha _ hb hab))⟩
  refine ⟨D,m,?_⟩
  ext p
  obtain ⟨u,v⟩ := p
  rw [matchingEdges_mem]
  constructor
  · rintro ⟨hv,he⟩
    have hh := Classical.choose_spec (h ⟨v,hv⟩)
    change Classical.choose (h ⟨v,hv⟩)=u at he
    exact he ▸ hh
  · intro hp
    have hv : v∈D := Finset.mem_image.mpr ⟨(u,v),hp,rfl⟩
    exact ⟨hv,congrArg Prod.fst (hM.2 _ (Classical.choose_spec (h ⟨v,hv⟩)) _ hp rfl)⟩

noncomputable def matchingEnum :
    (Σ D : Finset V, {v // v∈D} ↪ U) ≃ {M : Finset (U×V) // M∈matchingFamily} :=
  Equiv.ofBijective (fun p => ⟨matchingEdges p.1 p.2,
    (matchingFamily_mem _).mpr (matchingEdges_isMatching _ _)⟩) (by
    constructor
    · intro p q h
      exact matchingEdges_injective (congrArg Subtype.val h)
    · intro M
      obtain ⟨D,m,h⟩ := matchingEdges_surj M.val ((matchingFamily_mem _).mp M.property)
      exact ⟨⟨D,m⟩,Subtype.ext h⟩)

noncomputable def matchingPolynomial (w : U×V→ℝ) : ℝ :=
  ∑ M∈matchingFamily,∏ p∈M,w p

theorem matchingPolynomial_eq_sigma (w : U×V→ℝ) :
    matchingPolynomial w = ∑ D : Finset V, ∑ m : {v // v∈D} ↪ U,∏ v : {v // v∈D},w (m v,v.val) := by
  classical
  unfold matchingPolynomial
  rw [Finset.sum_subtype _ (fun _=>Iff.rfl)]
  rw [←Fintype.sum_equiv matchingEnum
    (fun p : Σ D : Finset V, {v // v∈D} ↪ U => ∏ e∈matchingEdges p.1 p.2,w e) _ (fun _=>rfl),
    Fintype.sum_sigma]
  simp_rw [matchingEdges_prod]

end SharpSparseBases

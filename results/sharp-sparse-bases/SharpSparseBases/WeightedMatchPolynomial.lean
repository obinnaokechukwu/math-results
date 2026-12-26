module
public import SharpSparseBases.WeightedMatchNormalize

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.WeightedMarked

/-- The concrete graph of an injective partial matching. -/
def matchingEdges {U V : Type*} [DecidableEq U] [DecidableEq V]
    (D : Finset V) (m : ↥D ↪ U) : Finset (U×V) :=
  D.attach.image fun v => (m v,v.val)

theorem matchingEdges_mem {U V : Type*} [DecidableEq U] [DecidableEq V]
    (D : Finset V) (m : ↥D ↪ U) (u:U) (v:V) :
    (u,v)∈matchingEdges D m ↔ ∃ h:v∈D,m ⟨v,h⟩=u := by
  classical
  simp only [matchingEdges,Finset.mem_image,Finset.mem_attach,true_and,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨v',h'⟩,hm,rfl⟩
    exact ⟨h',hm⟩
  · rintro ⟨h,hm⟩
    exact ⟨⟨v,h⟩,hm,rfl⟩

theorem matchingEdges_left_unique {U V : Type*} [DecidableEq U] [DecidableEq V]
    (D : Finset V) (m : ↥D ↪ U) {u:U} {v w:V}
    (hv:(u,v)∈matchingEdges D m) (hw:(u,w)∈matchingEdges D m) : v=w := by
  obtain ⟨hv',he⟩ := (matchingEdges_mem D m u v).mp hv
  obtain ⟨hw',hf⟩ := (matchingEdges_mem D m u w).mp hw
  exact congrArg Subtype.val (m.injective (he.trans hf.symm))

theorem matchingEdges_right_unique {U V : Type*} [DecidableEq U] [DecidableEq V]
    (D : Finset V) (m : ↥D ↪ U) {u w:U} {v:V}
    (hu:(u,v)∈matchingEdges D m) (hw:(w,v)∈matchingEdges D m) : u=w := by
  obtain ⟨_,he⟩ := (matchingEdges_mem D m u v).mp hu
  obtain ⟨_,hf⟩ := (matchingEdges_mem D m w v).mp hw
  exact he.symm.trans hf

theorem matchingEdges_injective {U V : Type*} [DecidableEq U] [DecidableEq V] :
    Function.Injective (fun p : Σ D : Finset V, ↥D ↪ U => matchingEdges p.1 p.2) := by
  rintro ⟨D,m⟩ ⟨D',m'⟩ h
  change matchingEdges D m = matchingEdges D' m' at h
  have he : D=D' := by
    ext v
    constructor
    · intro hv
      have hh := (matchingEdges_mem D m (m ⟨v,hv⟩) v).mpr ⟨hv,rfl⟩
      rw [h] at hh
      exact ((matchingEdges_mem D' m' _ _).mp hh).choose
    · intro hv
      have hh := (matchingEdges_mem D' m' (m' ⟨v,hv⟩) v).mpr ⟨hv,rfl⟩
      rw [←h] at hh
      exact ((matchingEdges_mem D m _ _).mp hh).choose
  subst D'
  congr 1
  ext v
  have hh := (matchingEdges_mem D m (m v) v.val).mpr ⟨v.prop,rfl⟩
  rw [h] at hh
  exact (((matchingEdges_mem D m' _ _).mp hh).choose_spec).symm

theorem matchingEdges_prod {U V : Type*} [DecidableEq U] [DecidableEq V]
    (D : Finset V) (m : ↥D ↪ U) (w : U×V→ℝ) :
    (∏ p∈matchingEdges D m,w p) = ∏ v:↥D,w (m v,v.val) := by
  classical
  unfold matchingEdges
  rw [Finset.prod_image]
  · rfl
  · intro v _ v' _ h
    exact Subtype.ext (congrArg Prod.snd h)

/-- An arbitrary edge set retaining both partial-matching constraints. -/
def isMatching {U V : Type*} (E : Finset (U×V)) : Prop :=
  (∀ p∈E,∀ q∈E,p.1=q.1 → p=q) ∧
  (∀ p∈E,∀ q∈E,p.2=q.2 → p=q)

theorem matchingEdges_isMatching {U V : Type*} [DecidableEq U] [DecidableEq V]
    (D:Finset V) (m:↥D ↪ U) : isMatching (matchingEdges D m) := by
  constructor
  · rintro ⟨u,v⟩ hp ⟨u',v'⟩ hq h
    simp only at h
    subst u'
    exact Prod.ext rfl (matchingEdges_left_unique D m hp hq)
  · rintro ⟨u,v⟩ hp ⟨u',v'⟩ hq h
    simp only at h
    subst v'
    exact Prod.ext (matchingEdges_right_unique D m hp hq) rfl


/-- Dropping all matching constraints bounds the sum by the independent edge polynomial. -/
theorem matching_sum_le_product {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (w:U×V→ℝ) (hw:∀e,0≤w e) :
    (∑ D:Finset V,∑ m:↥D ↪ U,∏ v:↥D,w (m v,v.val)) ≤ ∏ p, (1+w p) := by
  classical
  rw [←Fintype.sum_sigma (fun p : Σ D : Finset V, ↥D ↪ U => ∏ v : ↥p.1, w (p.2 v,v.val))]
  simp_rw [←matchingEdges_prod]
  rw [Finset.prod_one_add]
  apply Finset.sum_le_sum_of_injOn (fun p : Σ D : Finset V, ↥D ↪ U=>matchingEdges p.1 p.2)
  · exact matchingEdges_injective.injOn
  · intro E hE
    exact Finset.mem_powerset.mpr (Finset.subset_univ _)
  · intro p _
    exact le_refl _
  · intro E _ _
    exact Finset.prod_nonneg fun e _=>hw e


theorem atMostOne_product_sum {P:Type*} [DecidableEq P] (S:Finset P) (w:P→ℝ) :
    (∑ E∈S.powerset.filter (fun E=>E.card≤1),∏ p∈E,w p) = 1+∑ p∈S,w p := by
  classical
  have hS : S.powerset.filter (fun E=>E.card≤1) = insert ∅ (S.image fun p=>({p}:Finset P)) := by
    ext E
    simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_insert,Finset.mem_image]
    constructor
    · rintro ⟨hs,hc⟩
      by_cases h:E.card=0
      · exact Or.inl (Finset.card_eq_zero.mp h)
      · have he:E.card=1 := by omega
        obtain ⟨p,hp⟩ := Finset.card_eq_one.mp he
        exact Or.inr ⟨p,hs (by simp [hp]),hp.symm⟩
    · rintro (rfl | ⟨p,hp,rfl⟩)
      · simp
      · simp [hp]
  rw [hS,Finset.sum_insert]
  · rw [Finset.sum_image]
    · simp
    · intro p _ q _ h
      simpa using h
  · simp

/-- Retain the two distinguished matching constraints, but discard only the
ordinary-ordinary exclusivity. This is the source's two special slots estimate. -/
theorem two_distinguished_matching_bound {U V : Type*} [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V]
    (u0:U) (v0:V) (w:U×V→ℝ) (hw:∀e,0≤w e) :
    (∑ D:Finset V,∑ m:↥D ↪ U,∏ v:↥D,w (m v,v.val)) ≤
      (∏ e ∈ ((Finset.univ : Finset (U×V)).filter (fun p=>p.1≠u0 ∧ p.2≠v0)),(1+w e)) *
      (w (u0,v0)+(1+∑ e∈((Finset.univ : Finset (U×V)).filter (fun p=>p.1=u0 ∧ p.2≠v0)),w e)*
        (1+∑ e∈((Finset.univ : Finset (U×V)).filter (fun p=>p.1≠u0 ∧ p.2=v0)),w e)) := by
  classical
  let O : Finset (U×V) := Finset.univ.filter (fun p=>p.1≠u0 ∧ p.2≠v0)
  let A : Finset (U×V) := Finset.univ.filter (fun p=>p.1=u0 ∧ p.2≠v0)
  let C : Finset (U×V) := Finset.univ.filter (fun p=>p.1≠u0 ∧ p.2=v0)
  let x : U×V := (u0,v0)
  let P := Σ D : Finset V, ↥D ↪ U
  let edges (p:P) := matchingEdges p.1 p.2
  let W (E:Finset (U×V)) := ∏e∈E,w e
  have hW : ∀E,0≤W E := fun E=>Finset.prod_nonneg fun e _=>hw e
  let S : Finset P := Finset.univ.filter fun p=>x∈edges p
  let R : Finset P := Finset.univ.filter fun p=>x∉edges p
  have h1 : ∑ p∈S,W (edges p) ≤ ∑ H∈O.powerset,w x*W H := by
    have he (p:P) (hp:p∈S) : edges p = insert x (edges p ∩ O) := by
      have hx : x∈edges p := (Finset.mem_filter.mp hp).2
      have hm := matchingEdges_isMatching p.1 p.2
      ext e
      constructor
      · intro he
        by_cases heq:e=x
        · simp [heq]
        · have ha:e.1≠u0 := fun h=>heq (hm.1 e he x hx h)
          have hc:e.2≠v0 := fun h=>heq (hm.2 e he x hx h)
          simp [O,he,ha,hc]
      · intro he
        rcases Finset.mem_insert.mp he with h|h
        · simpa [h] using hx
        · exact (Finset.mem_inter.mp h).1
    apply Finset.sum_le_sum_of_injOn (fun p : P=>edges p ∩ O)
    · intro p hp q hq h
      apply matchingEdges_injective
      change edges p = edges q
      change edges p∩O=edges q∩O at h
      rw [he p hp,he q hq,h]
    · intro H hH
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hH
      exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · intro p hp
      have hnot : x∉edges p∩O := by simp [x,O]
      conv_lhs => rw [he p hp]
      unfold W
      rw [Finset.prod_insert hnot]
    · intro H _ _
      exact mul_nonneg (hw x) (hW H)
  let AS := A.powerset.filter (fun H=>H.card≤1)
  let CS := C.powerset.filter (fun H=>H.card≤1)
  have h2 : ∑ p∈R,W (edges p) ≤ ∑ z∈O.powerset ×ˢ (AS ×ˢ CS),W z.1*W z.2.1*W z.2.2 := by
    have he (p:P) (hp:p∈R) : edges p = (edges p∩O) ∪ (edges p∩A) ∪ (edges p∩C) := by
      have hx : x∉edges p := (Finset.mem_filter.mp hp).2
      ext e
      simp only [Finset.mem_union,Finset.mem_inter,O,A,C,Finset.mem_univ,Finset.mem_filter,true_and]
      by_cases h1:e.1=u0 <;> by_cases h2:e.2=v0 <;> simp [h1,h2]
      have h:e=x := Prod.ext h1 h2
      simpa [h] using hx
    have hAC (p:P) : (edges p∩A).card≤1 ∧ (edges p∩C).card≤1 := by
      have hm := matchingEdges_isMatching p.1 p.2
      constructor
      · rw [Finset.card_le_one]
        intro e he q hq
        apply hm.1 e (Finset.mem_inter.mp he).1 q (Finset.mem_inter.mp hq).1
        exact ((Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2.1).trans
          ((Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).2.1).symm
      · rw [Finset.card_le_one]
        intro e he q hq
        apply hm.2 e (Finset.mem_inter.mp he).1 q (Finset.mem_inter.mp hq).1
        exact ((Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2.2).trans
          ((Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).2.2).symm
    let phi (p:P) := (edges p∩O,edges p∩A,edges p∩C)
    apply Finset.sum_le_sum_of_injOn phi
    · intro p hp q hq h
      apply matchingEdges_injective
      change edges p=edges q
      rw [he p hp,he q hq]
      exact congrArg (fun z : Finset (U×V) × Finset (U×V) × Finset (U×V)=>z.1∪z.2.1∪z.2.2) h
    · intro z hz
      obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,
        Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,(hAC p).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right,(hAC p).2⟩⟩⟩
    · intro p hp
      have hd1 : Disjoint (edges p∩O) (edges p∩A) := by
        rw [Finset.disjoint_left]
        intro e he hq
        exact ((Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2.1) ((Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).2.1)
      have hd2 : Disjoint ((edges p∩O)∪(edges p∩A)) (edges p∩C) := by
        rw [Finset.disjoint_left]
        intro e he hq
        rcases Finset.mem_union.mp he with he|he
        · exact ((Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2.2) ((Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).2.2)
        · exact ((Finset.mem_filter.mp (Finset.mem_inter.mp he).2).2.2) ((Finset.mem_filter.mp (Finset.mem_inter.mp hq).2).2.2)
      conv_lhs => rw [he p hp]
      unfold W phi
      rw [Finset.prod_union hd2,Finset.prod_union hd1]
    · intro z _ _
      exact mul_nonneg (mul_nonneg (hW _) (hW _)) (hW _)
  rw [←Fintype.sum_sigma (fun p:P=>∏ v:↥p.1,w (p.2 v,v.val))]
  simp_rw [←matchingEdges_prod]
  change (∑ p,W (edges p))≤_
  have hsplit : (∑ p∈S,W (edges p))+(∑ p∈R,W (edges p))=∑ p,W (edges p) :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [←hsplit]
  refine (add_le_add h1 h2).trans_eq ?_
  rw [←Finset.mul_sum,Finset.sum_product]
  simp only [Finset.sum_product,←Finset.sum_mul,←Finset.mul_sum]
  -- The two restricted special sets are empty or a singleton.
  change w x*(∑ H∈O.powerset,W H) +
    ((∑ H∈O.powerset,W H)*(∑ H∈AS,W H))*(∑ H∈CS,W H) = _
  unfold W AS CS
  rw [←Finset.prod_one_add,atMostOne_product_sum,atMostOne_product_sum]
  change _ = (∏ e∈O,(1+w e))*(w x+(1+∑ e∈A,w e)*(1+∑ e∈C,w e))
  ring

end SharpSparseBases.WeightedMarked

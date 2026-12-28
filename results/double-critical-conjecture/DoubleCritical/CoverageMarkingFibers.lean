module

public import DoubleCritical.CoverageUniformMasks
public import DoubleCritical.CoverageBinomialMode
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Exact integer fibres of independent position marking.
Independent draws in the full name set mark a position iff its draw
is in the chosen subset. For a prescribed mask, the preimage is a
literal product of selected and complementary name choices. Equal
cardinalities thus imply equal multiplicities. Conditioning on the
exact counts is not an assumed distributional fact. -/

@[expose] public section
namespace DoubleCritical.FiniteExposure

open scoped BigOperators
noncomputable section
variable {B : Type*} [Fintype B] [DecidableEq B]

def drawMask (S : Finset B) (f : B→B) : Finset B :=
  Finset.univ.filter (fun x=>f x∈S)

theorem mem_drawMask (S : Finset B) (f : B→B) (x : B) :
    x∈drawMask S f ↔ f x∈S := by simp [drawMask]

noncomputable def drawFiber (S T : Finset B) : Finset (B→B) := by
  classical
  exact Finset.univ.filter (fun f=>drawMask S f=T)

theorem draw_fiber_rectangle (S T : Finset B) :
    drawFiber S T=rectangle (fun x : B =>if x∈T then S else Sᶜ) := by
  classical
  ext f
  simp only [drawFiber,Finset.mem_filter,Finset.mem_univ,true_and,rectangle,Fintype.mem_piFinset]
  constructor
  · intro he x
    have hmem := Finset.ext_iff.mp he x
    rw [mem_drawMask] at hmem
    by_cases hx:x∈T <;> simp [hx,hmem]
  · intro he
    ext x
    rw [mem_drawMask]
    specialize he x
    by_cases hx:x∈T <;> simpa [hx] using he

theorem draw_fiber_card (S T : Finset B) :
    (drawFiber S T).card=S.card^T.card*(Fintype.card B-S.card)^(Fintype.card B-T.card) := by
  rw [draw_fiber_rectangle]
  simp only [rectangle,Fintype.card_piFinset,apply_ite Finset.card,Finset.prod_ite,Finset.prod_const]
  have hT : (Finset.univ.filter (fun x : B => x ∈ T)) = T := by
    ext x; simp
  have hTc : (Finset.univ.filter (fun x : B => x ∉ T)) = Tᶜ := by
    ext x; simp
  simp only [hT,hTc,Finset.card_compl]

/-- The raw fixed-count event at one phase/copy has the exact integer
mass, for any selected name set S; its size alone determines the count. -/
noncomputable def exactDrawCount (S : Finset B) : Finset (B→B) := by
  classical
  exact Finset.univ.filter (fun f=>(drawMask S f).card=S.card)

theorem exact_draw_count_card (S : Finset B) :
    (exactDrawCount S).card=markMass (Fintype.card B) S.card S.card := by
  classical
  have he : exactDrawCount S=((Finset.univ : Finset B).powersetCard S.card).biUnion (drawFiber S) := by
    ext f
    constructor
    · intro hf
      refine Finset.mem_biUnion.mpr ⟨drawMask S f,Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _,(Finset.mem_filter.mp hf).2⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩⟩
    · intro hf
      obtain ⟨T,hT,hf⟩ := Finset.mem_biUnion.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,((Finset.mem_filter.mp hf).2 ▸
        (Finset.mem_powersetCard.mp hT).2)⟩
  rw [he,Finset.card_biUnion]
  · simp_rw [draw_fiber_card]
    have hs : ∀ T∈(Finset.univ : Finset B).powersetCard S.card,
        S.card^T.card*(Fintype.card B-S.card)^(Fintype.card B-T.card)=
          S.card^S.card*(Fintype.card B-S.card)^(Fintype.card B-S.card) := by
      intro T hT; rw [(Finset.mem_powersetCard.mp hT).2]
    rw [Finset.sum_congr rfl hs,Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Nat.nsmul_eq_mul]
    unfold markMass
    ac_rfl
  · intro T _ U _ hne
    apply Finset.disjoint_left.mpr
    intro f hf hg
    exact hne (((Finset.mem_filter.mp hf).2).symm.trans (Finset.mem_filter.mp hg).2)

theorem exact_draw_count_fraction (S : Finset B) :
    Fintype.card (B→B)≤(Fintype.card B+1)*(exactDrawCount S).card := by
  rw [Fintype.card_fun,exact_draw_count_card]
  exact mark_mode_denominator (Fintype.card B) S.card (Finset.card_le_univ S)

variable {J : Type*} [Fintype J] [DecidableEq J]

def drawMaskFamily (S : J→Finset B) (f : J→B→B) : J→Finset B :=
  fun j=>drawMask (S j) (f j)

def forgettingMasks (S : J→Finset B) : (∀ j,FixedMasks (S j)) ↪ (J→Finset B) :=
  ⟨fun t j=>(t j).val,fun _ _ h=>funext (fun j=>Subtype.ext (congrFun h j))⟩

noncomputable def drawFixedEvent (S : J→Finset B) (T : Finset (∀ j,FixedMasks (S j))) :
    Finset (J→B→B) := by
  classical
  exact Finset.univ.filter (fun f=>drawMaskFamily S f∈T.map (forgettingMasks S))

/-- Count each prescribed full mask family's draw fibre by rearranging
it as the dependent product of its one-coordinate draw fibers. -/
noncomputable def drawFamilyFiberEquiv (S : J→Finset B) (t : J→Finset B) :
    {f : J→B→B // drawMaskFamily S f=t} ≃
      ∀ j,{f : B→B // drawMask (S j) f=t j} where
  toFun f:=fun j=>⟨f.val j,congrFun f.property j⟩
  invFun g:=⟨fun j=>(g j).val,funext (fun j=>(g j).property)⟩
  left_inv f:=Subtype.ext rfl
  right_inv g:=by funext j; exact Subtype.ext rfl

noncomputable def drawWeight (S : J→Finset B) : ℕ :=
    ∏ j,(S j).card^(S j).card*(Fintype.card B-(S j).card)^(Fintype.card B-(S j).card)

theorem draw_fixed_fiber_count (S : J→Finset B) (t : ∀ j,FixedMasks (S j)) :
    Fintype.card {f : J→B→B // drawMaskFamily S f=forgettingMasks S t}=drawWeight S := by
  classical
  rw [Fintype.card_congr (drawFamilyFiberEquiv S (forgettingMasks S t)),Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.card_subtype (fun f : B→B =>drawMask (S j) f=(forgettingMasks S t) j)]
  change (drawFiber (S j) (t j).val).card=_
  rw [draw_fiber_card,(t j).property]

theorem draw_fixed_event_count (S : J→Finset B) (T : Finset (∀ j,FixedMasks (S j))) :
    (drawFixedEvent S T).card=T.card*drawWeight S := by
  classical
  rw [drawFixedEvent,←Finset.sum_card_fiberwise_eq_card_filter Finset.univ
    (T.map (forgettingMasks S)) (drawMaskFamily S),←Finset.card_map (forgettingMasks S)]
  apply Finset.sum_const_nat
  intro t ht
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ht
  rw [←Fintype.card_subtype (fun f : J→B→B =>drawMaskFamily S f=forgettingMasks S x)]
  exact draw_fixed_fiber_count S x

end
end DoubleCritical.FiniteExposure

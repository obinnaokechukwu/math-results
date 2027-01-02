module
public import Erdos1189.FiniteProductMass
public import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Ring

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

/-- Probability of an actual event of the heterogeneous finite word. -/
noncomputable def finiteEventMass {I:Type*} [Fintype I] [DecidableEq I] {A:I → Type*}
    [∀ i,Fintype (A i)] (μ:∀ i,A i → ℝ) (P:(∀ i,A i) → Prop) : ℝ :=
  ∑ w:∀ i,A i,if P w then finiteProductMass μ w else 0

theorem finiteEventMass_nonneg {I:Type*} [Fintype I] [DecidableEq I] {A:I → Type*}
    [∀ i,Fintype (A i)] (μ:∀ i,A i → ℝ) (hμ:∀ i x,0≤μ i x)
    (P:(∀ i,A i) → Prop) : 0≤finiteEventMass μ P := by
  unfold finiteEventMass
  exact Finset.sum_nonneg (fun w _=>by
    split
    · exact finiteProductMass_nonneg μ hμ w
    · exact le_rfl)

theorem finiteEventMass_mono {I:Type*} [Fintype I] [DecidableEq I] {A:I → Type*}
    [∀ i,Fintype (A i)] (μ:∀ i,A i → ℝ) (hμ:∀ i x,0≤μ i x)
    (P Q:(∀ i,A i) → Prop) (h:∀ w,P w → Q w) :
    finiteEventMass μ P≤finiteEventMass μ Q := by
  unfold finiteEventMass
  apply Finset.sum_le_sum
  intro w _
  by_cases hp:P w
  · rw [ite_eq_left hp,ite_eq_left (h w hp)]
  · rw [ite_eq_right hp]
    split
    · exact finiteProductMass_nonneg μ hμ w
    · exact le_rfl

/-- Split an actual word into its coordinates in S and outside S.
The joint mass factors into the two finite product masses. -/
theorem finite_split_mass {I:Type*} [Fintype I] [DecidableEq I] {A:I → Type*}
    [∀ i,Fintype (A i)] (μ:∀ i,A i → ℝ) (S:Finset I)
    (w:∀ i,A i) :
    finiteProductMass μ w =
      finiteProductMass (fun i:↥S=>μ i.val) (fun i=>w i.val) *
      finiteProductMass (fun i:{i:I // i∉S}=>μ i.val) (fun i=>w i.val) := by
  unfold finiteProductMass
  have hh := (Fintype.prod_subtype_mul_prod_subtype (fun i=>i∈S) (fun i=>μ i (w i))).symm
  have he : @Finset.univ (↥S) (Subtype.fintype (fun i=>i∈S)) =
      @Finset.univ (↥S) (Finset.Subtype.fintype S) := by ext i; simp
  rw [he] at hh
  exact hh

/-- A cylinder on S is independent of every event whose truth is
determined by the complementary coordinates. This uses the genuine
product law, not an assumed independence of overlapping patterns. -/
theorem finite_cylinder_independent {I:Type*} [Fintype I] [DecidableEq I]
    {A:I → Type*} [∀ i,Fintype (A i)] (μ:∀ i,A i → ℝ)
    (hμ:∀ i,∑ x:A i,μ i x=1) (S:Finset I) (v:∀ i,A i)
    (P:(∀ i,A i) → Prop)
    (hP:∀ w w', (∀ i∉S,w i=w' i) → (P w↔P w')) :
    finiteEventMass μ (fun w=>(∀ i∈S,w i=v i) ∧ P w)=
      (∏ i∈S,μ i (v i))*finiteEventMass μ P := by
  let L := ∀ i:↥S,A i.val
  let R := ∀ i:{i:I // i∉S},A i.val
  let e : (∀ i,A i) ≃ L×R := Equiv.piEquivPiSubtypeProd (fun i=>i∈S) A
  let a:L → ℝ:=finiteProductMass (fun i:↥S=>μ i.val)
  let b:R → ℝ:=finiteProductMass (fun i:{i:I // i∉S}=>μ i.val)
  let vL:L:=fun i=>v i.val
  let H:R → Prop:=fun y=>P (e.symm (vL,y))
  have heL (z:L×R) (i:↥S):(e.symm z) i.val=z.1 i := by
    exact congrFun (congrArg Prod.fst (e.apply_symm_apply z)) i
  have heR (z:L×R) (i:{i:I // i∉S}):(e.symm z) i.val=z.2 i := by
    exact congrFun (congrArg Prod.snd (e.apply_symm_apply z)) i
  have hmass (z:L×R):finiteProductMass μ (e.symm z)=a z.1*b z.2 := by
    rw [finite_split_mass μ S]
    have h1:(fun i:↥S=>(e.symm z) i.val)=z.1:=funext (heL z)
    have h2:(fun i:{i:I // i∉S}=>(e.symm z) i.val)=z.2:=funext (heR z)
    rw [h1,h2]
  have hc (z:L×R):(∀ i∈S,(e.symm z) i=v i)↔z.1=vL := by
    constructor
    · intro h
      funext i
      exact (heL z i).symm.trans (h i.val i.property)
    · intro h i hi
      exact (heL z ⟨i,hi⟩).trans (congrFun h ⟨i,hi⟩)
  have hp (z:L×R):P (e.symm z)↔H z.2 := by
    apply hP
    intro i hi
    exact (heR z ⟨i,hi⟩).trans (heR (vL,z.2) ⟨i,hi⟩).symm
  have ha:∑ z:L,a z=1:=finiteProductMass_total _ (fun i=>hμ i.val)
  have hval:a vL=∏ i∈S,μ i (v i):=by
    unfold a finiteProductMass vL
    exact Finset.prod_coe_sort S (fun i:I=>μ i (v i))
  have hsumP:finiteEventMass μ P=∑ y:R,if H y then b y else 0 := by
    unfold finiteEventMass
    calc
      _ = ∑ z:L×R,if P (e.symm z) then finiteProductMass μ (e.symm z) else 0 :=
        (e.symm.sum_comp (fun w:(∀ i,A i)=>if P w then finiteProductMass μ w else 0)).symm
      _ = ∑ x:L,∑ y:R,if P (e.symm (x,y)) then finiteProductMass μ (e.symm (x,y)) else 0 :=
        Fintype.sum_prod_type _
      _ = ∑ x:L,∑ y:R,a x*(if H y then b y else 0) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        rw [hmass]
        have h:=hp (x,y)
        by_cases hy:H y
        · rw [ite_eq_left (h.mpr hy),ite_eq_left hy]
        · rw [ite_eq_right (fun hn=>hy (h.mp hn)),ite_eq_right hy,mul_zero]
      _ = _ := by
        simp only [←Finset.mul_sum,←Finset.sum_mul,ha,one_mul]
  rw [hsumP,←hval]
  unfold finiteEventMass
  let f : (∀ i,A i) → ℝ := fun w=>
    @ite ℝ ((∀ i∈S,w i=v i) ∧ P w) (Classical.propDecidable _) (finiteProductMass μ w) 0
  change (∑ w:∀ i,A i,f w)=_
  rw [←e.symm.sum_comp f,Fintype.sum_prod_type]
  calc
    _ = ∑ x:L,∑ y:R,(if x=vL then a x else 0)*(if H y then b y else 0) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      unfold f
      rw [hmass]
      have hc' : (∀ i∈S,(e.symm (x,y)) i=v i)↔x=vL := hc (x,y)
      have hp' : P (e.symm (x,y))↔H y := hp (x,y)
      by_cases hx:x=vL
      · by_cases hy:H y
        · rw [ite_eq_left ⟨hc'.mpr hx,hp'.mpr hy⟩,ite_eq_left hx,ite_eq_left hy]
        · rw [ite_eq_right (fun h=>hy (hp'.mp h.2)),ite_eq_left hx,ite_eq_right hy,mul_zero]
      · rw [ite_eq_right (fun h=>hx (hc'.mp h.1)),ite_eq_right hx,zero_mul]
    _ = _ := by
      simp only [←Finset.mul_sum,←Finset.sum_mul]
      rw [Finset.sum_eq_single vL]
      · simp
      · intro x _ hx
        simp [hx]
      · intro hn
        exact False.elim (hn (Finset.mem_univ _))

end Erdos1189

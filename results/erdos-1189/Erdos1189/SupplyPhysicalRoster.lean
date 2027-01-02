module
public import Erdos1189.ConstructionMultiplierSets
public import Erdos1189.ConstructionMomentCounts
public import Erdos1189.PatternSupportIdentity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)]
  {b h:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}

abbrev SupplyTuple := ConstructionPatternKey (Q:=Q) (large:=large) (u:=u) (x:=x)

abbrev SupplyCell (Y H:ℕ) :=
  Σ j:SupplyTuple (Q:=Q) (large:=large) (u:=u) (x:=x),↥(actualPatternMultipliers Y H j.1)

noncomputable def supplyTupleValue (p:ConstructionCoordinate I Q h b→ℕ)
    (j:SupplyTuple (Q:=Q) (large:=large) (u:=u) (x:=x)) : ℕ :=
  ∏ i∈patternKeySupport (h:=h) j,p i

omit [Fintype I] [∀ a,Fintype (Q a)] in
theorem supplyTupleValue_eq_product (p:ConstructionCoordinate I Q h b→ℕ)
    (j:SupplyTuple (Q:=Q) (large:=large) (u:=u) (x:=x)) :
    supplyTupleValue p j=∏ a:↥j.1.val,p (.prime a.val (j.2 a)) := by
  unfold supplyTupleValue patternKeySupport
  rw [prod_image]
  · rw [univ_eq_attach j.1.val]
  · intro a _ b _ he
    have hh:a.val=b.val:=by injection he
    exact Subtype.ext hh

omit [Fintype I] [∀ a,Fintype (Q a)] in
theorem supplyTupleValue_injective (p:ConstructionCoordinate I Q h b→ℕ)
    (hp:Function.Injective p) (hPrime:∀ i,(p i).Prime) :
    Function.Injective (supplyTupleValue (large:=large) (u:=u) (x:=x) p) := by
  intro j j' he
  apply patternKeySupport_injective (h:=h)
  exact prime_support_product_injective p hPrime hp he

noncomputable def supplyFullModuli (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ) : Finset ℕ :=
  (univ:Finset (SupplyCell (large:=large) (u:=u) (x:=x) (Q:=Q) Y H)).image
    (fun z=>supplyTupleValue p z.1*z.2.val)

noncomputable def supplyMandatoryModuli (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ) : Finset ℕ :=
  ((univ:Finset (SupplyCell (large:=large) (u:=u) (x:=x) (Q:=Q) Y H)).filter
    (fun z=>z.2.val∈mandatoryPatternMultipliers Y H z.1.1)).image
    (fun z=>supplyTupleValue p z.1*z.2.val)

noncomputable def supplyTupleRoster (p:ConstructionCoordinate I Q h b→ℕ) : Finset ℕ :=
  (univ:Finset (SupplyTuple (Q:=Q) (large:=large) (u:=u) (x:=x))).image (supplyTupleValue p)

omit [Fintype I] [∀ a,Fintype (Q a)] in
theorem supplyTupleValue_upper (p:ConstructionCoordinate I Q h b→ℕ)
    (hu:∀ a q,p (.prime a q)≤u a)
    (j:SupplyTuple (Q:=Q) (large:=large) (u:=u) (x:=x)) :
    supplyTupleValue p j≤∏ a∈j.1.val,u a := by
  rw [supplyTupleValue_eq_product,←prod_attach j.1.val,←univ_eq_attach j.1.val]
  exact prod_le_prod (fun a _=>hu a.val (j.2 a))

theorem supplyFullModuli_valid (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ)
    (hPrime:∀ i,(p i).Prime) (hu:∀ a q,p (.prime a q)≤u a) :
    ∀ n∈supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p,0<n∧n≤x := by
  intro n hn
  obtain ⟨z,_,rfl⟩:=mem_image.mp hn
  have hD:=mem_filter.mp z.2.property
  have hd:0<z.2.val:=(mem_Icc.mp hD.1).1
  have hpos:0<supplyTupleValue p z.1:=prod_pos fun i _=>(hPrime i).pos
  refine ⟨Nat.mul_pos hpos hd,?_⟩
  have hU:supplyTupleValue p z.1≤∏ a∈z.1.1.val,u a:=supplyTupleValue_upper p hu z.1
  have hu0:0<∏ a∈z.1.1.val,u a:=hpos.trans_le hU
  have hcut:z.2.val≤x/(∏ a∈z.1.1.val,u a):=(mem_Icc.mp hD.1).2.trans (min_le_right _ _)
  exact (Nat.mul_le_mul_right _ hU).trans ((Nat.mul_le_mul_left _ hcut).trans (by
    rw [mul_comm]
    exact Nat.div_mul_le_self _ _))

theorem supplyMandatory_subset (Y H:ℕ) (p:ConstructionCoordinate I Q h b→ℕ) :
    supplyMandatoryModuli (large:=large) (u:=u) (x:=x) Y H p⊆supplyFullModuli (large:=large) (u:=u) (x:=x) Y H p :=
  image_subset_image (filter_subset _ _)

end Erdos1189

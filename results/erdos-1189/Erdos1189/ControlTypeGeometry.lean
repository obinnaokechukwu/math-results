module
public import Erdos1189.ControlScalarRates
public import Erdos1189.TestCandidateRoster
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open Finset

/-- Every singleton large bin and every distinct pair involving one
large bin really is a type under the original upper-endpoint cutoff. -/
theorem control_pair_types {I:Type*} [DecidableEq I] {b:ℕ} (large:Fin b↪I) (u:I→ℕ)
    (x:ℝ) (η:ℝ) (hx:1<x) (hη:0<η) (hu:∀ a,(u a:ℝ)≤x^(1/2-η)) :
    (∀ j:Fin b,∃ A:ConstructionType large u ⌊x⌋₊,A.val={large j}) ∧
    (∀ j:Fin b,∀ a:I,a≠large j→∃ A:ConstructionType large u ⌊x⌋₊,A.val={large j,a}) := by
  have hx0:0<x:=by linarith
  constructor
  · intro j
    refine ⟨⟨{large j},⟨⟨j,by simp [patternLargeBins]⟩,?_⟩⟩,rfl⟩
    rw [prod_singleton]
    have hpow : x^(1/2-η) ≤ x^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    exact Nat.le_floor ((hu _).trans (hpow.trans_eq (Real.rpow_one x)))
  · intro j a hne
    refine ⟨⟨{large j,a},⟨⟨j,by simp [patternLargeBins]⟩,?_⟩⟩,rfl⟩
    rw [prod_pair hne.symm]
    apply Nat.le_floor
    rw [Nat.cast_mul]
    calc
      _≤x^(1/2-η)*x^(1/2-η):=mul_le_mul (hu _) (hu _) (Nat.cast_nonneg _) (Real.rpow_nonneg hx0.le _)
      _=x^((1/2-η)+(1/2-η)):=(Real.rpow_add hx0 _ _).symm
      _≤x^(1:ℝ):=Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      _=x:=Real.rpow_one x

/-- The actual independent choices at one bin inject into the integers
from 1 through its endpoint. -/
theorem control_bin_card_bound {I:Type*} {Q:I→Type*} [∀ a,Fintype (Q a)] (u:I→ℕ)
    (p:∀ a,Q a→ℕ) (hinj:Function.Injective (fun q:Σ a:I,Q a=>p q.1 q.2))
    (hp:∀ a q,0<p a q ∧ p a q≤u a) : ∀ a,Fintype.card (Q a)≤u a := by
  intro a
  let f:Q a→Fin (u a):=fun q=>⟨p a q-1,by have h:=hp a q;omega⟩
  have hf:Function.Injective f:=by
    intro q r he
    have he' := congrArg Fin.val he
    change p a q-1=p a r-1 at he'
    have hq:=hp a q
    have hr:=hp a r
    have hpEq:p a q=p a r:=by omega
    have hSigma:=hinj (show (fun q:Σ a:I,Q a=>p q.1 q.2) ⟨a,q⟩=(fun q:Σ a:I,Q a=>p q.1 q.2) ⟨a,r⟩ from hpEq)
    exact eq_of_heq (Sigma.mk.inj_iff.mp hSigma).2
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf

theorem control_small_tuple_card {I:Type*} [DecidableEq I] {Q:I→Type*} [∀ a,Fintype (Q a)]
    {b:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}
    (A:ConstructionType large u x) (hu:∀ a,0<u a)
    (hCard:∀ a,Fintype.card (Q a)≤u a) :
    Fintype.card (SmallTypeTuple (Q:=Q) A)≤x := by
  rw [smallTypeTuple_card]
  calc
    _≤∏ a∈smallTypeBins A,u a:=prod_le_prod (fun a _=>hCard a)
    _≤∏ a∈A.val,u a:=prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun a _ _=>hu a)
    _≤x:=A.property.2

theorem control_all_tuple_card {I:Type*} [DecidableEq I] {Q:I→Type*} [∀ a,Fintype (Q a)]
    {b:ℕ} {large:Fin b↪I} {u:I→ℕ} {x:ℕ}
    (A:ConstructionType large u x) (hCard:∀ a,Fintype.card (Q a)≤u a) :
    Fintype.card (ConstructionTuple Q A)≤x := by
  rw [Fintype.card_pi]
  calc
    _=∏ a∈A.val,Fintype.card (Q a):=Finset.prod_coe_sort A.val (fun a:I=>Fintype.card (Q a))
    _≤∏ a∈A.val,u a:=prod_le_prod (fun a _=>hCard a)
    _≤x:=A.property.2

end Erdos1189

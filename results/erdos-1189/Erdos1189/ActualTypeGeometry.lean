module
public import Erdos1189.PatternPrimeRosters
public import Erdos1189.ActualPatternTrace
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace Erdos1189
open scoped BigOperators Classical

variable {I:Type*} [Fintype I] [DecidableEq I] {Q:I→Type*}
  [∀ a,Fintype (Q a)] [∀ a,DecidableEq (Q a)] {b x:ℕ}
  {large:Fin b↪I} {u:I→ℕ}

omit [Fintype I] [∀ a,Fintype (Q a)] in
/-- The actual large subtuple product never exceeds the original
type cutoff, because every retained prime is bounded by the
actual bin endpoint. -/
theorem actual_pattern_large_product (w:ConstructionType large u x→ℕ)
    (p:∀ a,Q a→ℕ) (hp:∀ a q,0<p a q) (hBin:∀ a q,p a q≤u a)
    (r:ConstructionPattern Q w) :
    (∏ q∈patternLargePrimeSet r,p q.1 q.2)≤x := by
  classical
  have hsubset:patternLargePrimeSet r⊆patternPrimeSet r:=Finset.filter_subset _ _
  have h1:(∏ q∈patternLargePrimeSet r,p q.1 q.2)≤
      (∏ q∈patternPrimeSet r,p q.1 q.2):=
    Finset.prod_le_prod_of_subset_of_one_le hsubset (fun q _ _=>hp q.1 q.2)
  have h2:(∏ q∈patternPrimeSet r,p q.1 q.2)≤∏ a∈r.1.val,u a:=by
    unfold patternPrimeSet
    rw [Finset.prod_image]
    · calc
        _ ≤ ∏ a∈r.1.val.attach,u a.val:=Finset.prod_le_prod (fun a _=>hBin a.val (r.2.1 a))
        _ = _ :=Finset.prod_attach r.1.val u
    · intro a _ a' _ he
      exact Subtype.ext (congrArg Sigma.fst he)
  exact h1.trans (h2.trans r.1.property.2)

omit [Fintype I] in
/-- Every actual large bin has the singleton type. -/
theorem construction_singleton_type (hu:∀ a,u a≤x) (j:Fin b) :
    ∃ A:ConstructionType large u x, A.val={large j} ∧ constructionLast A=j := by
  let A:ConstructionType large u x:=⟨{large j},⟨⟨j,by simp [patternLargeBins]⟩,by simpa using hu (large j)⟩⟩
  have he:large (constructionLast A)=large j:=Finset.mem_singleton.mp (constructionLast_mem A)
  exact ⟨A,rfl,large.injective he⟩

/-- With positive original multiplicity, the actual singleton
type guarantees a positive label count in its own switch. -/
theorem actual_Wstar_pos (w:ConstructionType large u x→ℕ)
    (hu:∀ a,u a≤x) (hw:∀ A,0<w A) (j:Fin b) :
    0<constructionWstar w j := by
  obtain ⟨A,_hA,hLast⟩:=construction_singleton_type hu j
  rw [constructionWstar_sum]
  let a:{A:ConstructionType large u x // constructionLast A=j}:=⟨A,hLast⟩
  have ha:w a.val≤∑ z:{A:ConstructionType large u x // constructionLast A=j},w z.val:=
    Finset.single_le_sum (f:=fun z:{A:ConstructionType large u x // constructionLast A=j}=>w z.val)
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ a)
  exact (hw A).trans_le ha

omit [Fintype I] in
/-- A genuine nonempty large roster and all two-bin products
below the cutoff ensure every small bin occurs in an actual type. -/
theorem construction_small_occurs (hb:0<b)
    (hPair:∀ a a',u a*u a'≤x)
    (a:I) (ha:∀ j:Fin b,large j≠a) :
    ∃ A:ConstructionType large u x,a∈A.val := by
  let j:Fin b:=⟨0,hb⟩
  let A:Finset I:={a,large j}
  have hne:a≠large j:=(ha j).symm
  have hProd:(∏ i∈A,u i)≤x:=by
    change (∏ i∈({a,large j}:Finset I),u i)≤x
    have hm:a∉({large j}:Finset I):=fun hh=>hne (Finset.mem_singleton.mp hh)
    rw [Finset.prod_insert hm,Finset.prod_singleton]
    exact hPair a (large j)
  exact ⟨⟨A,⟨⟨j,by simp [A,patternLargeBins]⟩,hProd⟩⟩,by simp [A]⟩

end Erdos1189

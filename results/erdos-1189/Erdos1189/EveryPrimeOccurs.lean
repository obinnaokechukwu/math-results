module
public import Erdos1189.PatternPrimeRosters

@[expose] public section
namespace Erdos1189
open scoped Classical

/-- Every actual prime of a bin appearing in a positive multiplicity
type occurs in a genuine pattern tuple. Other bin entries are chosen
from their actual nonempty prime rosters. -/
theorem every_prime_occurs {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (hw:∀ A,0<w A)
    (dummy:∀ a,Q a) (a:I) (q:Q a)
    (hA:∃ A:ConstructionType large u x,a∈A.val) :
    ∃ r:ConstructionPattern Q w,(⟨a,q⟩:ConstructionPrime I Q)∈patternPrimeSet r := by
  obtain ⟨A,hA⟩:=hA
  let j:↥A.val:=⟨a,hA⟩
  let base:ConstructionTuple Q A:=fun i=>dummy i.val
  let tuple:=Function.update base j q
  let r:ConstructionPattern Q w:=⟨A,tuple,⟨0,hw A⟩⟩
  refine ⟨r,Finset.mem_image.mpr ⟨j,Finset.mem_attach _ _,?_⟩⟩
  change Sigma.mk a (tuple j)=Sigma.mk a q
  rw [show tuple j=q from Function.update_self j q base]

theorem every_small_prime_occurs {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    (w:ConstructionType large u x → ℕ) (hw:∀ A,0<w A)
    (dummy:∀ a,Q a) (a:I) (q:Q a)
    (hA:∃ A:ConstructionType large u x,a∈A.val)
    (hsmall:∀ j:Fin b,large j≠a) :
    ∃ r:ConstructionPattern Q w,(⟨a,q⟩:ConstructionPrime I Q)∈patternSmallPrimeSet r := by
  obtain ⟨r,hr⟩:=every_prime_occurs w hw dummy a q hA
  exact ⟨r,Finset.mem_filter.mpr ⟨hr,fun h=>by obtain ⟨j,hj⟩:=h;exact hsmall j hj⟩⟩

end Erdos1189

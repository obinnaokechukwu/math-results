module
public import Erdos1189.TestCandidateRoster
import Mathlib.Tactic.Tauto

@[expose] public section
namespace Erdos1189
open scoped Classical

/-- Actual small prime support of a test candidate is literally its
input small tuple, with no contribution from the chosen or dummy
large coordinates. -/
theorem testCandidateRow_small_set {I:Type*} [DecidableEq I] {Q:I → Type*}
    [∀ a,DecidableEq (Q a)] {b:ℕ} {large:Fin b ↪ I} {u:I → ℕ} {x:ℕ}
    {w:ConstructionType large u x → ℕ} {i:Fin b}
    (choice:∀ a,Option (Q a)) (dummy:∀ a,Q a)
    (z:TestCandidate (Q:=Q) w i) :
    patternSmallPrimeSet (testCandidateRow choice dummy z)=
      (smallTypeBins z.1.1.val).attach.image (fun a=>(⟨a.val,z.2 a⟩:ConstructionPrime I Q)) := by
  ext q
  constructor
  · intro hq
    obtain ⟨hq,hsmall⟩:=Finset.mem_filter.mp hq
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hq
    let a':↥(smallTypeBins z.1.1.val):=⟨a.val,Finset.mem_filter.mpr
      ⟨a.property,fun j hj=>hsmall ⟨j,by rw [←congrArg Sigma.fst ha];exact hj⟩⟩⟩
    apply Finset.mem_image.mpr
    refine ⟨a',Finset.mem_attach _ _,?_⟩
    have hval:a.val∈smallTypeBins z.1.1.val:=a'.property
    change Sigma.mk a.val (if ha:a.val∈smallTypeBins z.1.1.val then z.2 ⟨a.val,ha⟩
      else (choice a.val).getD (dummy a.val))=q at ha
    rw [dite_eq_left hval] at ha
    exact ha
  · intro hq
    obtain ⟨a,_,ha⟩:=Finset.mem_image.mp hq
    let a':↥z.1.1.val.val:=⟨a.val,(Finset.mem_filter.mp a.property).1⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨a',Finset.mem_attach _ _,?_⟩,?_⟩
    · change Sigma.mk a.val (if ha:a.val∈smallTypeBins z.1.1.val then z.2 ⟨a.val,ha⟩
        else (choice a.val).getD (dummy a.val))=q
      rw [dite_eq_left a.property]
      exact ha
    · intro hj
      obtain ⟨j,hj'⟩:=hj
      exact (Finset.mem_filter.mp a.property).2 j (hj'.trans (congrArg Sigma.fst ha).symm)

end Erdos1189

module

public import DoubleCriticalV2.Extension.DirectSimultaneousExtension
public import DoubleCriticalV2.Cube.TargetLayoutWidth
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace DoubleCritical.V2

open DoubleCritical.ProductIsolation
open scoped BigOperators

/-- The same actual constructive stable extension with its exact reserved-cell
width retained. No premise or original graph conclusion is changed. -/
theorem direct_simultaneous_extension_theorem_with_width {n : ℕ}
    {I T : Type*} {V : I→Type*} {J L : T→Type*}
    [Fintype I] [∀ i,Fintype (V i)] [Fintype T] [∀ t,Fintype (J t)]
    (F : ∀ i,SimpleGraph (V i)) (slot : Fin n↪I) (β : ∀ k,V (slot k)→Bool)
    (factor : T→I) (X : ∀ t,Set (V (factor t)))
    (B : ∀ t,J t→Finset (L t)) (Q : ∀ t,L t→Set (V (factor t)))
    (b s0 j : ℕ)
    (hF : ∀ i,VertexCritical (F i))
    (hbit : ∀ k,BitProperty (F (slot k)) (β k))
    (hReq : ∀ t,RequestConditions (F (factor t)) (X t) (B t) (Q t))
    (hJ : ∀ t,Fintype.card (J t)≤b) (hsize : ∀ t g,(B t g).card≤s0)
    (hcap : s0*(b+4)≤2^j)
    (hn : 2*(1+b*(6*j+2))≤n)
    (hcount : Fintype.card T<2^(n-2*(1+b*(6*j+2)))) :
    ∃ D : TargetLayout B (targetBits slot factor),
      (∀ t,(D.directions t).card=1+b*(6*j+2)) ∧
      IsExtension (sigmaJoin F) (D.neighborhood slot factor Q β) ∧
      chi (extensionGraph (sigmaJoin F) (D.neighborhood slot factor Q β)) =
        (∑ i,chi (F i))+1 ∧
      (∀ t,
        loss (extensionGraph (sigmaJoin F) (D.neighborhood slot factor Q β))
          (joinVertexSet ((fun x : V (factor t) => (⟨factor t,x⟩ : Σ i,V i)) '' X t) ∅) =
          loss (F (factor t)) (X t)+1) ∧
      ((∀ i (x y : V i),(F i).Adj x y → loss (F i) {x,y}=1 →
        ∃ t,(fun z : V (factor t) => (⟨factor t,z⟩ : Σ k,V k)) '' X t =
          {⟨i,x⟩,⟨i,y⟩}) →
        IsDoubleCritical (extensionGraph (sigmaJoin F) (D.neighborhood slot factor Q β))) := by
  classical
  obtain ⟨D,hwidth⟩ := target_layout_exists_with_width B (targetBits slot factor) b s0 j
    hJ (fun t => (hReq t).block_nonempty) hsize hcap hn hcount
  have hp : 0<n := by omega
  have hE := D.layout_isExtension slot factor Q F X β hp hF hbit hReq
  refine ⟨D,hwidth,hE,?_,?_,D.layout_doubleCritical slot factor Q F X β hp hF hbit hReq⟩
  · rw [hE.2.2.2.1,chi_sigmaJoin]
  · intro t
    rw [D.layout_target_loss_gain slot factor Q F X β hbit hReq t,
      sigmaJoin_loss_factorImage]

end DoubleCritical.V2

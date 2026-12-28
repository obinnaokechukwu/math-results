module

public import DoubleCritical.SimultaneousSchedule

/-! # Manuscript Lemma 2.2 with exact finite target indexing.
This theorem produces the actual stable extension obtained from the
greedy line schedule. Each target in each copy has the stated exact
loss gain. The optional loss-one edge condition implies the final
graph is connected and double-critical. No added existence assumptions
remain except the manuscript's own supplied local extensions. -/

@[expose] public section

namespace DoubleCritical.Cube

open scoped BigOperators
open ProductIsolation

universe u v w
variable {Q : Type u} [Fintype Q] [DecidableEq Q]
variable {V : Type v} [Fintype V]
variable {Aline : Q→Type w} [∀ q,Fintype (Aline q)]
variable (J : SimpleGraph V) (X : Q→Set V) (Nbit : Bool→Set V)
variable (NX : ∀ q,Aline q→Set V) (n : ℕ)

theorem simultaneous_extension_theorem (hbit : IsExtension J Nbit)
    (hX : ∀ q,IsExtension J (NX q))
    (hcost : ∀ q,chi (deleteVertices (extensionGraph J (NX q)) (joinVertexSet (X q) (∅:Set (Aline q))))=
      chi (deleteVertices J (X q)))
    (hn : 2≤n) (hbound : 2*n*Fintype.card Q<2^(n-1)) :
    ∃ S : TargetSchedule Q n,
      let D := S.builtData J Nbit NX hX
      IsExtension (copyJoin (I:=Fin n) J) D.simultaneousNeighborhood ∧
      chi D.simultaneousGraph=n*chi J+1 ∧
      (∀ i q,loss D.simultaneousGraph
        (CellExtensions.removedAll (CellExtensions.targetDeletedSet i (X q)) ∅)=loss J (X q)+1) ∧
      ((∀ x y : V,J.Adj x y → loss J {x,y}=1 → ∃ q,X q={x,y}) →
        IsDoubleCritical D.simultaneousGraph) := by
  classical
  obtain ⟨S⟩ := target_schedule_exists (Q:=Q) n hbound
  let D := S.builtData J Nbit NX hX
  have he := D.simultaneous_isExtension hbit hn
  have hchi := D.simultaneous_extra_color hbit
  rw [chi_copyJoin,Fintype.card_fin] at hchi
  refine ⟨S,he,hchi,?_,?_⟩
  · intro i q
    have hc : D.cell (Sum.inl (i,q)) i=none := S.target_line_variation hX i q
    have hx : chi (deleteVertices (extensionGraph J (D.lineNeighborhood (Sum.inl (i,q))))
        (joinVertexSet (X q) (∅:Set (Aline q))))=chi (deleteVertices J (X q)) := hcost q
    have htarget := D.simultaneous_target_exact hbit (Sum.inl (i,q)) i hc (X q) hx
    have hsum := loss_add_deleted_chi D.simultaneousGraph (CellExtensions.removedAll (CellExtensions.targetDeletedSet i (X q)) ∅)
    have hlocal := loss_add_deleted_chi J (X q)
    have hnT : n*chi J=(n-1)*chi J+chi J := by
      have hn1 : (n-1)+1=n := Nat.sub_add_cancel (show 1≤n by omega)
      calc
        n*chi J = ((n-1)+1)*chi J := congrArg (fun k : ℕ => k*chi J) hn1.symm
        _ = (n-1)*chi J+chi J := by rw [Nat.add_mul,Nat.one_mul]
    change loss D.simultaneousGraph (CellExtensions.removedAll (CellExtensions.targetDeletedSet i (X q)) ∅)=loss J (X q)+1
    rw [hchi,htarget,hnT] at hsum
    omega
  · intro hlist
    apply D.simultaneous_doubleCritical hbit hn
    intro i x y ha hl
    obtain ⟨q,hq⟩ := hlist x y ha hl
    refine ⟨Sum.inl (i,q),S.target_line_variation hX i q,?_⟩
    have hx := hcost q
    rw [hq] at hx
    exact hx

end DoubleCritical.Cube

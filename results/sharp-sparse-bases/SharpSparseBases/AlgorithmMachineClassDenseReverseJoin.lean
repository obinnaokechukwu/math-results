module
public import SharpSparseBases.AlgorithmMachineDenseRankReverse
public import SharpSparseBases.AlgorithmMachineClassDenseSource
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ClassDense
open LocalDense LocalOdometer

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem source_dense_at_address_reverse {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (x:∀i,Fin (r i))
    (labels:∀i,Fin (r i)→Recount.Label R N Z) (ho:∀q,q∈blockOrder r labels)
    (p:GridCell (Fin R) (Fin N) Z)
    (hlabel:∀i y,Recount.labelHit (singleBox p) (labels i y)=decide (y=x i))
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c a,a∈incidence c↔a∈E c) (remaining:Finset (Fin C)) (target:ℕ):
    (denseTable r (Bitmap.mask remaining) (Recount.sourceRequests (blockOrder r labels) incidence) target)[address (List.ofFn r).reverse (List.ofFn fun i=>(x i).val).reverse]? =
      some (decide (p∈dyadicClass (restrictRemaining E remaining) target)) := by
  rw [←rank_address_reverse]
  exact source_dense_at_rank r hr x labels ho p hlabel E incidence hinc remaining target

end SharpSparseBases.Algorithm.Binary.ClassDense

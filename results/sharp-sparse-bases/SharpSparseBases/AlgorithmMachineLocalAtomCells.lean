module
public import SharpSparseBases.AlgorithmMachineLocalConjunction
public import SharpSparseBases.AlgorithmMachineLocalGridLookup
public import SharpSparseBases.AlgorithmGridEvaluate
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalAtomCells
open Turing
open ConditionalTM2 (Ticks)
open LocalGridMembership LocalGridLookup
universe u
variable {d n m:ℕ} {b:Fin d→ℕ} {X Y:Type u} {Z:Fin d→Type u}
  [DecidableEq (GridCell X Y Z)]

theorem encoded_cells {J:ℕ} (hJ:0<J) (flag:Bool) (rx:X≃Fin n) (rz:∀i,Z i≃Fin (b i))
    (ry:Y≃Fin m) (F:Finset (GridCell X Y Z)) (cells:Fin J→GridCell X Y Z):
    let r:=rad d n m b
    let x:=fun j=>digits rx rz ry (cells j)
    let i:Fin J:=⟨0,hJ⟩
    let hk:0<d+2:=by omega
    let data:=LocalDense.table (predicate rx rz ry F) (dims d n m b)
    Ticks (TM2.step (LocalConjunction.machine hk)) (LocalConjunction.priceFrom hk i r x)
      (LocalConjunction.cfg (some (.site i flag (.address (.run ⟨0,hk⟩ false .outer)))) none r x data [])
      (LocalConjunction.cfg none (some (flag && decide (∀j,cells j∈F))) r x data []) := by
  dsimp only
  let r:=rad d n m b
  let x:=fun j=>digits rx rz ry (cells j)
  let hk:0<d+2:=by omega
  have h (j:Fin J):LocalDense.Valid (List.ofFn r) (List.ofFn (x j)):=by
    rw [rad_list,digits_list]
    exact key_valid rx rz ry (cells j)
  have ht:=LocalConjunction.encoded_from hk ⟨0,hJ⟩ flag r x (predicate rx rz ry F) h
  dsimp only at ht
  rw [rad_list] at ht
  have hbit:LocalConjunction.andFrom ⟨0,hJ⟩ flag
      (fun j=>predicate rx rz ry F (List.ofFn (x j))) = (flag && decide (∀j,cells j∈F)):=by
    apply Bool.eq_iff_iff.mpr
    rw [LocalConjunction.andFrom_true,Bool.and_eq_true]
    simp only [zero_le,true_implies,decide_eq_true_eq]
    simp only [x,digits_list,predicate_exact,decide_eq_true_eq]
  rwa [hbit] at ht

end SharpSparseBases.Algorithm.Binary.LocalAtomCells

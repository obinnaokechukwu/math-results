module
public import SharpSparseBases.AlgorithmMachineLocalAddressLookup
public import SharpSparseBases.AlgorithmMachineLocalAddressPrice
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalGridLookup
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
open LocalGridMembership
universe u
variable {d n m:ℕ} {b:Fin d→ℕ} {X Y:Type u} {Z:Fin d→Type u}

def rad (d n m:ℕ) (b:Fin d→ℕ):Fin (d+2)→ℕ :=
  fun i=>(dims d n m b)[i.val]'(by simp [dims];omega)

def digits (rx:X≃Fin n) (rz:∀i,Z i≃Fin (b i)) (ry:Y≃Fin m)
    (c:GridCell X Y Z):Fin (d+2)→ℕ :=
  fun i=>(key rx rz ry c)[i.val]'(by simp [key];omega)

theorem rad_list (d n m:ℕ) (b:Fin d→ℕ):List.ofFn (rad d n m b)=dims d n m b:=by
  apply List.ext_getElem
  · simp [dims]
  · intro i h h'
    rw [List.getElem_ofFn]
    rfl

theorem digits_list (rx:X≃Fin n) (rz:∀i,Z i≃Fin (b i)) (ry:Y≃Fin m)
    (c:GridCell X Y Z):List.ofFn (digits rx rz ry c)=key rx rz ry c:=by
  apply List.ext_getElem
  · simp [key]
  · intro i h h'
    rw [List.getElem_ofFn]
    rfl

theorem encoded_grid [DecidableEq (GridCell X Y Z)] (rx:X≃Fin n) (rz:∀i,Z i≃Fin (b i))
    (ry:Y≃Fin m) (F:Finset (GridCell X Y Z)) (c:GridCell X Y Z):
    let r:=rad d n m b
    let x:=digits rx rz ry c
    let i:Fin (d+2):=⟨0,by omega⟩
    let ns:=dims d n m b
    let addr:=LocalDense.address ns (key rx rz ry c)
    let data:=LocalDense.table (predicate rx rz ry F) ns
    let q:=LocalAddressChain.ownerFrom i false
    Ticks (TM2.step LocalAddressLookup.machine)
      (LocalAddressChain.priceFrom i 0 r x+2*addr+11)
      (LocalAddressLookup.cfg (some (.address (.run i false .outer))) none false 0 r x data [] [])
      (LocalAddressLookup.cfg none none q 0 r x data [] [decide (c∈F)]) := by
  dsimp only
  have h:LocalDense.Valid (List.ofFn (rad d n m b)) (List.ofFn (digits rx rz ry c)):=by
    rw [rad_list,digits_list]
    exact key_valid rx rz ry c
  have ht:=LocalAddressLookup.encoded_lookup (K:=d+2) (by omega) (rad d n m b) (digits rx rz ry c)
      (predicate rx rz ry F) h
  dsimp only at ht
  rwa [rad_list,digits_list,predicate_exact] at ht

end SharpSparseBases.Algorithm.Binary.LocalGridLookup

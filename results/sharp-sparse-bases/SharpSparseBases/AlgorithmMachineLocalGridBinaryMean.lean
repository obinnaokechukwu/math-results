module
public import SharpSparseBases.AlgorithmMachineLocalCountBinary
public import SharpSparseBases.AlgorithmMachineLocalGridPlanBounds
public import SharpSparseBases.AlgorithmMachineLocalGridSourceAtoms
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridLocalPlan
open scoped BigOperators
open Turing ConditionalTM2
open LocalAtomLoop LocalGridMembership
universe u
variable {d L J n m:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  {S:GridSupports Z b} {D:Finset (GridSlot b)} {sizes:Fin d→ℕ}

theorem encoded_binary_source_mean {F:Finset (GridCell X Y Z)} [DecidableEq (GridCell X Y Z)]
    (p:Plan S D L sizes) (rx:X≃Fin n) (ry:Y≃Fin m)
    (cells:Fin J→CellIndices X Y b) (h:∀j i,(⟨i,(cells j).2.1 i⟩:GridSlot b)∈D)
    (base:SupportAssignment S) (hJ:0<J) (flag:Bool) (U w:ℕ)
    (hU:0<U) (hsize:∀i,sizes i≤U) (hn:n≤U) (hm:m≤U) (hw:U^L<2^w):
    let route':=route p cells h
    let constants:=constantRanks p rx ry cells
    let rad:=LocalGridLookup.rad d n m sizes
    let P:=predicate rx p.alphabet ry F
    let Cn:=LocalOdometer.capacity (LocalOdometer.initialState (radix p))
    let data:=LocalDense.table P (List.ofFn rad)
    ∃ count t:ℕ, t≤U^L*stepBound L J (d+2) U+2*U^L*(2*w+3)+6 ∧
      (count:ℚ)/Cn=localFiniteMean S D base (atomPredicate F cells flag) ∧ count≤Cn ∧
      Ticks (TM2.step (LocalCountBinary.machine hJ (by omega) route' flag)) t
       (LocalCountBinary.cfg (some (.atom (.atom (startAtom J (d+2))))) none
          (LocalOdometer.initialState (radix p)) constants rad data 0 0 w 0 0)
       (LocalCountBinary.cfg none none (LocalOdometer.iterate (LocalOdometer.initialState (radix p)) Cn)
          constants rad data 0 0 w count Cn) := by
  dsimp only
  let route':=route p cells h
  let constants:=constantRanks p rx ry cells
  let rad:=LocalGridLookup.rad d n m sizes
  let P:=predicate rx p.alphabet ry F
  let Cn:=LocalOdometer.capacity (LocalOdometer.initialState (radix p))
  let count:=∑ x:(∀j,Fin (radix p j)),bitNat (assignmentBit hJ route' flag x constants P)
  have hv (x:∀j,Fin (radix p j)) (j:Fin J):
      LocalDense.Valid (List.ofFn rad) (List.ofFn (LocalRoutedAtom.routed route' (Fin.addCases (fun i=>(x i).val) constants) j)):=by
    rw [LocalGridLookup.rad_list]
    change LocalDense.Valid (dims d n m sizes)
      (List.ofFn (LocalRoutedAtom.routed (route p cells h) (sourceValues p rx ry cells x) j))
    rw [routed_key p rx ry cells h x base]
    exact key_valid rx p.alphabet ry _
  have hb:=capacity_bound p base U hU hsize
  obtain ⟨t,ht,hs⟩:=LocalCountBinary.encoded_binary_count hJ (by omega) route' flag (radix p) (radix_pos p base) U w
    (radix_bound p U hU hsize) constants rad P (constantRanks_bound p rx ry cells U hn hm hsize)
    (rad_bound U hn hm hsize) (hb.trans_lt hw) hv
  refine ⟨count,t,?_,count_ratio p rx ry cells h base hJ flag,?_,hs⟩
  · have h₁:=Nat.mul_le_mul_right (stepBound L J (d+2) U) hb
    have h₂:=Nat.mul_le_mul_right (2*w+3) (Nat.mul_le_mul_left 2 hb)
    omega
  · exact LocalCountBinary.numerator_le_capacity hJ route' flag (radix p) (radix_pos p base) constants P

end SharpSparseBases.Algorithm.Binary.GridLocalPlan

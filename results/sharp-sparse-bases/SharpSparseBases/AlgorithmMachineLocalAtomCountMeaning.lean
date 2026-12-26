module
public import SharpSparseBases.AlgorithmMachineLocalAtomLoop
public import SharpSparseBases.AlgorithmMachineLocalSupportShape
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalAtomLoop
open scoped BigOperators
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open LocalOdometer (State initialState iterate capacity)

def digitAt {L:ℕ} (r:Fin L→ℕ) (hr:∀i,0<r i) (n:ℕ):∀j,Fin (r j) :=
  fun j=>⟨((iterate (initialState r) n).1 j).length,by
    have he:=LocalOdometer.iterate_radix (initialState r) n j
    rw [LocalOdometer.initial_radix r hr] at he
    unfold LocalOdometer.radix at he
    omega⟩

theorem digitAt_bijective {L:ℕ} (r:Fin L→ℕ) (hr:∀i,0<r i):
    Function.Bijective (fun n:Fin (capacity (initialState r))=>digitAt r hr n.val) := by
  constructor
  · intro n m he
    obtain ⟨k,hk,huniq⟩:=LocalOdometer.exhaustive_digits r hr (digitAt r hr n.val)
    have hn:n.val=k:=huniq n.val ⟨n.isLt,fun _=>rfl⟩
    have hm:m.val=k:=huniq m.val ⟨m.isLt,fun j=>congrArg Fin.val (congrFun he.symm j)⟩
    exact Fin.ext (hn.trans hm.symm)
  · intro x
    obtain ⟨n,hn,_⟩:=LocalOdometer.exhaustive_digits r hr x
    refine ⟨⟨n,hn.1⟩,?_⟩
    funext j
    exact Fin.ext (hn.2 j)

noncomputable def digitEquiv {L:ℕ} (r:Fin L→ℕ) (hr:∀i,0<r i):
    Fin (capacity (initialState r)) ≃ (∀j,Fin (r j)) :=
  Equiv.ofBijective _ (digitAt_bijective r hr)

theorem countN_sum (f:ℕ→Bool) (n k:ℕ):
    countN f n k=∑ j∈Finset.range k,bitNat (f (n+j)) := by
  induction k generalizing n with
  | zero=>simp [countN]
  | succ k ih=>
    rw [countN,ih,Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [Nat.add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.add_assoc,Nat.add_comm 1 j]

def assignmentBit {L C J K:ℕ} {r:Fin L→ℕ} (hj:0<J) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (x:∀j,Fin (r j)) (constants:Fin C→ℕ) (P:List ℕ→Bool):Bool :=
  LocalConjunction.andFrom ⟨0,hj⟩ flag
    (fun j=>P (List.ofFn (LocalRoutedAtom.routed route
      (Fin.addCases (fun i=>(x i).val) constants) j)))

theorem countN_assignment {L C J K:ℕ} (hj:0<J) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (r:Fin L→ℕ) (hr:∀i,0<r i) (constants:Fin C→ℕ) (P:List ℕ→Bool):
    countN (fun m=>bitAt hj route flag (iterate (initialState r) m) constants P) 0 (capacity (initialState r))=
      ∑ x : (∀j,Fin (r j)),bitNat (assignmentBit hj route flag x constants P) := by
  rw [countN_sum]
  simp only [Nat.zero_add]
  rw [←Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (digitEquiv r hr) _ _ (fun _=>rfl)

theorem encoded_local_count {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (r:Fin L→ℕ) (hr:∀i,0<r i) (U:ℕ) (hU:∀i,r i≤U)
    (constants:Fin C→ℕ) (rad:Fin K→ℕ) (P:List ℕ→Bool)
    (hC:∀i,constants i≤U) (hR:∀i,rad i≤U)
    (hvalid:∀x:(∀j,Fin (r j)),∀j,LocalDense.Valid (List.ofFn rad)
      (List.ofFn (LocalRoutedAtom.routed route (Fin.addCases (fun i=>(x i).val) constants) j))):
    let Cn:=capacity (initialState r)
    let data:=LocalDense.table P (List.ofFn rad)
    ∃ t≤Cn*stepBound L J K U+1,Ticks (TM2.step (machine hj hk route flag)) t
      (cfg (some (.atom (startAtom J K))) none (initialState r) constants rad data 0 0)
      (cfg none none (iterate (initialState r) Cn) constants rad data
        (∑ x:(∀j,Fin (r j)),bitNat (assignmentBit hj route flag x constants P)) Cn) := by
  dsimp only
  let Cn:=capacity (initialState r)
  let data:=LocalDense.table P (List.ofFn rad)
  have hpos:0<Cn:= (LocalOdometer.initial_rank r) ▸ LocalOdometer.rank_lt_capacity (initialState r)
  have hvalid' (m:ℕ) (_:m<Cn) (j:Fin J):LocalDense.Valid (List.ofFn rad)
      (List.ofFn (LocalRoutedAtom.routed route (values (iterate (initialState r) m) constants) j)):=
    hvalid (digitAt r hr m) j
  obtain ⟨t,ht,hs⟩:=encoded_until_end hj hk route flag r hr U 0 hU constants rad P 0 0 hC hR hpos hvalid'
  simp only [Nat.sub_zero,Nat.zero_add,iterate] at hs
  rw [countN_assignment hj route flag r hr constants P] at hs
  let count:=∑ x:(∀j,Fin (r j)),bitNat (assignmentBit hj route flag x constants P)
  have hh:TM2.step (machine hj hk route flag) (cfg (some .done) none (iterate (initialState r) Cn)
      constants rad data count Cn)=some (cfg none none (iterate (initialState r) Cn) constants rad data count Cn):=rfl
  exact ⟨t+1,by simpa using Nat.add_le_add_right ht 1,ticks_join hs (ticks_one hh)⟩

end SharpSparseBases.Algorithm.Binary.LocalAtomLoop

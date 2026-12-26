module
public import SharpSparseBases.AlgorithmMachineLocalAtomCountMeaning
public import SharpSparseBases.AlgorithmMachineLocalGridLookup
public import SharpSparseBases.AlgorithmGridEvaluate
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridLocalPlan
open scoped BigOperators
open Turing
open ConditionalTM2 (Ticks)
open LocalGridMembership LocalAtomLoop
universe u
variable {d L J n m:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  {S:GridSupports Z b} {D:Finset (GridSlot b)}
  {sizes:Fin d→ℕ}

structure Plan (S:GridSupports Z b) (D:Finset (GridSlot b)) (L:ℕ) (sizes:Fin d→ℕ) where
  order:Fin L ≃ ↥D
  alphabet:∀i,Z i ≃ Fin (sizes i)
  fixed:∀j:Fin L,Option (Z (order j).val.1)
  support:∀j,S (order j).val=rankSupport (alphabet (order j).val.1) (fixed j)

def radix (p:Plan S D L sizes) (i:Fin L):ℕ :=
  rankRadix (sizes (p.order i).val.1) (p.fixed i)

def rankDecoder (p:Plan S D L sizes) (x:∀j,Fin (radix p j)) (j:Fin L):
    Z (p.order j).val.1 := rankValue (p.alphabet (p.order j).val.1) (p.fixed j) (x j)

theorem rankDecoder_mem (p:Plan S D L sizes) (x:∀j,Fin (radix p j)) (j:Fin L):
    rankDecoder p x j∈S (p.order j).val := by
  rw [p.support j]
  exact rankValue_mem _ _ _

noncomputable def rankEquiv (p:Plan S D L sizes):
    (∀j,Fin (radix p j)) ≃ LocalAssignment S D := by
  let e : (∀j,Fin (radix p j)) ≃ (∀j:Fin L,{a//a∈S (p.order j).val}) :=
    Equiv.piCongrRight fun j=>(rankSupportEquiv (p.alphabet (p.order j).val.1) (p.fixed j)).trans
      (Equiv.subtypeEquivRight (fun a=>by rw [p.support j]))
  exact e.trans (Equiv.piCongrLeft (fun j:↥D=>{a//a∈S j.val}) p.order)

abbrev CellIndices (X Y:Type u) (b:Fin d→ℕ):=X×GridIndex b×Y

abbrev constCount (L J:ℕ):ℕ:=L+J*2

def constantRanks (p:Plan S D L sizes) (rx:X≃Fin n) (ry:Y≃Fin m) (cells:Fin J→CellIndices X Y b):
    Fin (constCount L J)→ℕ :=
  Fin.addCases
    (fun j=>match p.fixed j with | none=>0 | some a=>(p.alphabet (p.order j).val.1 a).val)
    (fun l=>let q:=finProdFinEquiv.symm l
            if q.2.val=0 then (rx (cells q.1).1).val else (ry (cells q.1).2.2).val)

def slotSource (p:Plan S D L sizes) (J:ℕ) (s:↥D):Fin (L+constCount L J) :=
  let j:=p.order.symm s
  if (p.fixed j).isSome then Fin.natAdd L (Fin.castAdd (J*2) j) else Fin.castAdd (constCount L J) j

def rowSource (L J:ℕ) (j:Fin J):Fin (L+constCount L J):=
  Fin.natAdd L (Fin.natAdd L (finProdFinEquiv (j,(0:Fin 2))))

def lastSource (L J:ℕ) (j:Fin J):Fin (L+constCount L J):=
  Fin.natAdd L (Fin.natAdd L (finProdFinEquiv (j,(1:Fin 2))))

def refs (p:Plan S D L sizes) (cells:Fin J→CellIndices X Y b)
    (h:∀j i,(⟨i,(cells j).2.1 i⟩:GridSlot b)∈D) (j:Fin J):List (Fin (L+constCount L J)) :=
  rowSource L J j :: (List.ofFn (fun i=>slotSource p J ⟨⟨i,(cells j).2.1 i⟩,h j i⟩) ++ [lastSource L J j])

theorem refs_length (p:Plan S D L sizes) (cells:Fin J→CellIndices X Y b)
    (h:∀j i,(⟨i,(cells j).2.1 i⟩:GridSlot b)∈D) (j:Fin J):
    (refs p cells h j).length=d+2 := by simp [refs]

def route (p:Plan S D L sizes) (cells:Fin J→CellIndices X Y b)
    (h:∀j i,(⟨i,(cells j).2.1 i⟩:GridSlot b)∈D):
    Fin (J*(d+2))→Fin (L+constCount L J) :=
  fun k=>let q:Fin J×Fin (d+2):=finProdFinEquiv.symm k
  (refs p cells h q.1)[q.2.val]'(by rw [refs_length];exact q.2.isLt)

def sourceValues (p:Plan S D L sizes) (rx:X≃Fin n) (ry:Y≃Fin m) (cells:Fin J→CellIndices X Y b)
    (x:∀j,Fin (radix p j)):Fin (L+constCount L J)→ℕ :=
  Fin.addCases (fun j=>(x j).val) (constantRanks p rx ry cells)

theorem rowSource_value (p:Plan S D L sizes) (rx:X≃Fin n) (ry:Y≃Fin m)
    (cells:Fin J→CellIndices X Y b) (x:∀j,Fin (radix p j)) (j:Fin J):
    sourceValues p rx ry cells x (rowSource L J j)=(rx (cells j).1).val := by
  unfold sourceValues rowSource
  rw [Fin.addCases_right]
  unfold constantRanks
  rw [Fin.addCases_right]
  simp

theorem lastSource_value (p:Plan S D L sizes) (rx:X≃Fin n) (ry:Y≃Fin m)
    (cells:Fin J→CellIndices X Y b) (x:∀j,Fin (radix p j)) (j:Fin J):
    sourceValues p rx ry cells x (lastSource L J j)=(ry (cells j).2.2).val := by
  unfold sourceValues lastSource
  rw [Fin.addCases_right]
  unfold constantRanks
  rw [Fin.addCases_right]
  simp

theorem rankValue_flat {A:Type u} {k:ℕ} (e:A≃Fin k) (fixed:Option A)
    (x:Fin (rankRadix k fixed)):(e (rankValue e fixed x)).val=(fixed.map (fun a=>(e a).val)).getD x.val := by
  cases fixed <;> simp [rankValue]

theorem slotSource_value (p:Plan S D L sizes) (rx:X≃Fin n) (ry:Y≃Fin m)
    (cells:Fin J→CellIndices X Y b) (x:∀j,Fin (radix p j)) (j:Fin L):
    sourceValues p rx ry cells x (slotSource p J (p.order j))=
      (p.alphabet (p.order j).val.1 (rankDecoder p x j)).val := by
  have hv:=rankValue_flat (p.alphabet (p.order j).val.1) (p.fixed j) (x j)
  change (p.alphabet (p.order j).val.1 (rankDecoder p x j)).val=_ at hv
  rw [hv]
  unfold slotSource
  dsimp only
  rw [p.order.symm_apply_apply]
  have hcases:p.fixed j=none ∨ ∃a,p.fixed j=some a:=by
    cases p.fixed j <;> simp
  rcases hcases with hf | ⟨a,hf⟩ <;>
    simp only [hf,Option.isSome_none,Option.isSome_some,Bool.false_eq_true,ite_false,ite_true,Option.map_none,Option.map_some,Option.getD_none,Option.getD_some]
  · unfold sourceValues;rw [Fin.addCases_left]
  · unfold sourceValues;rw [Fin.addCases_right];unfold constantRanks;rw [Fin.addCases_left,hf]

theorem routed_refs (p:Plan S D L sizes) (cells:Fin J→CellIndices X Y b)
    (h:∀j i,(⟨i,(cells j).2.1 i⟩:GridSlot b)∈D) (src:Fin (L+constCount L J)→ℕ) (j:Fin J):
    List.ofFn (LocalRoutedAtom.routed (route p cells h) src j)= (refs p cells h j).map src := by
  apply List.ext_getElem
  · simp [refs_length]
  · intro i hi hi'
    rw [List.getElem_ofFn,List.getElem_map]
    simp [LocalRoutedAtom.routed,route]

theorem rankEquiv_value (p:Plan S D L sizes) (x:∀j,Fin (radix p j)) (j:Fin L):
    ((rankEquiv p x) (p.order j)).val=rankDecoder p x j := by
  unfold rankEquiv
  rw [Equiv.trans_apply,Equiv.piCongrLeft_apply_apply]
  rfl

noncomputable def localCells (p:Plan S D L sizes) (base:SupportAssignment S) (x:∀j,Fin (radix p j))
    (cells:Fin J→CellIndices X Y b) (j:Fin J):GridCell X Y Z :=
  ((cells j).1,gridValue (supportGrid (localExtend S D base (rankEquiv p x))) (cells j).2.1,(cells j).2.2)

theorem slotSource_decode (p:Plan S D L sizes) (rx:X≃Fin n) (ry:Y≃Fin m)
    (cells:Fin J→CellIndices X Y b) (x:∀j,Fin (radix p j)) (base:SupportAssignment S) (s:↥D):
    sourceValues p rx ry cells x (slotSource p J s)=
      (p.alphabet s.val.1 ((localExtend S D base (rankEquiv p x)) s.val).val).val := by
  obtain ⟨j,rfl⟩:=p.order.surjective s
  rw [slotSource_value]
  simp only [localExtend,(p.order j).property,dite_eq_left]
  rw [rankEquiv_value]

theorem routed_key (p:Plan S D L sizes) (rx:X≃Fin n) (ry:Y≃Fin m)
    (cells:Fin J→CellIndices X Y b) (h:∀j i,(⟨i,(cells j).2.1 i⟩:GridSlot b)∈D)
    (x:∀j,Fin (radix p j)) (base:SupportAssignment S) (j:Fin J):
    List.ofFn (LocalRoutedAtom.routed (route p cells h) (sourceValues p rx ry cells x) j)=
      key rx p.alphabet ry (localCells p base x cells j) := by
  rw [routed_refs]
  simp only [refs,List.map_cons,List.map_append,List.map_ofFn,List.map_nil,rowSource_value,lastSource_value,key,localCells]
  congr 3
  funext i
  exact slotSource_decode p rx ry cells x base ⟨⟨i,(cells j).2.1 i⟩,h j i⟩

theorem source_bit {F:Finset (GridCell X Y Z)} [DecidableEq (GridCell X Y Z)]
    (p:Plan S D L sizes) (rx:X≃Fin n) (ry:Y≃Fin m)
    (cells:Fin J→CellIndices X Y b) (h:∀j i,(⟨i,(cells j).2.1 i⟩:GridSlot b)∈D)
    (x:∀j,Fin (radix p j)) (base:SupportAssignment S) (hJ:0<J) (flag:Bool):
    assignmentBit hJ (route p cells h) flag x (constantRanks p rx ry cells) (predicate rx p.alphabet ry F)=
      (flag && decide (∀j,localCells p base x cells j∈F)) := by
  apply Bool.eq_iff_iff.mpr
  rw [assignmentBit,LocalConjunction.andFrom_true,Bool.and_eq_true]
  simp only [zero_le,true_implies,decide_eq_true_eq]
  change (_∧∀j,predicate rx p.alphabet ry F
      (List.ofFn (LocalRoutedAtom.routed (route p cells h) (sourceValues p rx ry cells x) j))=true) ↔ _
  simp_rw [routed_key p rx ry cells h x base,predicate_exact,decide_eq_true_eq]

theorem radix_pos (p:Plan S D L sizes) (base:SupportAssignment S) (j:Fin L):0<radix p j := by
  have h:(base (p.order j).val).val∈rankSupport (p.alphabet (p.order j).val.1) (p.fixed j):=by
    rw [←p.support j]
    exact (base _).property
  have hh:=((rankSupportEquiv (p.alphabet (p.order j).val.1) (p.fixed j)).symm ⟨_,h⟩).isLt
  change 0<rankRadix (sizes (p.order j).val.1) (p.fixed j)
  omega

def atomPredicate [DecidableEq (GridCell X Y Z)] (F:Finset (GridCell X Y Z))
    (cells:Fin J→CellIndices X Y b) (flag:Bool) (g:SupportAssignment S):ℚ :=
  if flag=true ∧ ∀j,((cells j).1,gridValue (supportGrid g) (cells j).2.1,(cells j).2.2)∈F then 1 else 0

theorem count_ratio {F:Finset (GridCell X Y Z)} [DecidableEq (GridCell X Y Z)]
    (p:Plan S D L sizes) (rx:X≃Fin n) (ry:Y≃Fin m)
    (cells:Fin J→CellIndices X Y b) (h:∀j i,(⟨i,(cells j).2.1 i⟩:GridSlot b)∈D)
    (base:SupportAssignment S) (hJ:0<J) (flag:Bool):
    (↑(∑ x:(∀j,Fin (radix p j)),bitNat
      (assignmentBit hJ (route p cells h) flag x (constantRanks p rx ry cells) (predicate rx p.alphabet ry F))):ℚ) /
      LocalOdometer.capacity (LocalOdometer.initialState (radix p)) =
      localFiniteMean S D base (atomPredicate F cells flag) := by
  classical
  let R:=(∀j,Fin (radix p j))
  have hc:Fintype.card R=LocalOdometer.capacity (LocalOdometer.initialState (radix p)):=by
    have hh:=Fintype.card_congr (digitEquiv (radix p) (radix_pos p base))
    simpa [R] using hh.symm
  unfold localFiniteMean
  rw [←hc,Fintype.card_congr (rankEquiv p).symm]
  push_cast
  congr 1
  symm
  apply Fintype.sum_equiv (rankEquiv p).symm
  intro a
  rw [source_bit p rx ry cells h _ base hJ]
  simp only [bitNat,Bool.and_eq_true,decide_eq_true_eq,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,atomPredicate,localCells,Equiv.apply_symm_apply]

theorem encoded_source_mean {F:Finset (GridCell X Y Z)} [DecidableEq (GridCell X Y Z)]
    (p:Plan S D L sizes) (rx:X≃Fin n) (ry:Y≃Fin m)
    (cells:Fin J→CellIndices X Y b) (h:∀j i,(⟨i,(cells j).2.1 i⟩:GridSlot b)∈D)
    (base:SupportAssignment S) (hJ:0<J) (flag:Bool) (U:ℕ)
    (hU:∀j,radix p j≤U) (hC:∀i,constantRanks p rx ry cells i≤U)
    (hR:∀i,LocalGridLookup.rad d n m sizes i≤U):
    let route':=route p cells h
    let constants:=constantRanks p rx ry cells
    let rad:=LocalGridLookup.rad d n m sizes
    let P:=predicate rx p.alphabet ry F
    let Cn:=LocalOdometer.capacity (LocalOdometer.initialState (radix p))
    let data:=LocalDense.table P (List.ofFn rad)
    ∃ count t:ℕ, t≤Cn*stepBound L J (d+2) U+1 ∧ (count:ℚ)/Cn=localFiniteMean S D base (atomPredicate F cells flag) ∧
      Ticks (TM2.step (machine hJ (by omega) route' flag)) t
       (cfg (some (.atom (startAtom J (d+2)))) none (LocalOdometer.initialState (radix p)) constants rad data 0 0)
       (cfg none none (LocalOdometer.iterate (LocalOdometer.initialState (radix p)) Cn) constants rad data count Cn) := by
  dsimp only
  let route':=route p cells h
  let constants:=constantRanks p rx ry cells
  let rad:=LocalGridLookup.rad d n m sizes
  let P:=predicate rx p.alphabet ry F
  have hv (x:∀j,Fin (radix p j)) (j:Fin J):
      LocalDense.Valid (List.ofFn rad) (List.ofFn (LocalRoutedAtom.routed route' (Fin.addCases (fun i=>(x i).val) constants) j)):=by
    rw [LocalGridLookup.rad_list]
    change LocalDense.Valid (dims d n m sizes)
      (List.ofFn (LocalRoutedAtom.routed (route p cells h) (sourceValues p rx ry cells x) j))
    rw [routed_key p rx ry cells h x base]
    exact key_valid rx p.alphabet ry _
  obtain ⟨t,ht,hs⟩:=encoded_local_count hJ (by omega) route' flag (radix p) (radix_pos p base) U hU constants rad P hC hR hv
  refine ⟨_,t,ht,?_,hs⟩
  exact count_ratio p rx ry cells h base hJ flag

end SharpSparseBases.Algorithm.Binary.GridLocalPlan

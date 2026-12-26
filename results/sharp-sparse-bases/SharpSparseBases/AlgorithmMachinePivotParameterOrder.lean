module
public import SharpSparseBases.AlgorithmMachineLengthOdometerSource
public import SharpSparseBases.AlgorithmMachineDenseRankReverse
public import SharpSparseBases.AlgorithmMachineGridSiteSourceOrder
import Mathlib.Tactic

/-! The actual positive-unary record odometer is not merely a permutation
of source trials. Physical high-counter digits are the complement of
low-counter ranks; prepending each record therefore gives exact
ascending lexicographic source rank order, including ties. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotParameterOrder
open LocalOdometer LocalDense SharpSparseBases.Algorithm Turing ConditionalTM2
open scoped BigOperators
theorem ofFn_rev {K:ℕ} {A:Type} (f:Fin K→A):
    List.ofFn (fun j=>f j.rev)=(List.ofFn f).reverse:=by
  apply List.ext_getElem
  · simp
  · intro i h h';rw [List.getElem_ofFn,List.getElem_reverse,List.getElem_ofFn]
    congr 1
    apply Fin.ext
    simp [Fin.val_rev]
    omega
theorem address_complement {K:ℕ} (r x y:Fin K→ℕ) (h:∀i,x i+y i+1=r i):
    address (List.ofFn r) (List.ofFn x)+address (List.ofFn r) (List.ofFn y)+1=(List.ofFn r).prod:=by
  induction K with
  | zero=>simp [address]
  | succ K ih=>
    rw [List.ofFn_succ,List.ofFn_succ,List.ofFn_succ,address,address,List.prod_cons]
    have hh:=ih (fun i=>r i.succ) (fun i=>x i.succ) (fun i=>y i.succ) (fun i=>h i.succ)
    let P:=(List.ofFn fun i:Fin K=>r i.succ).prod
    have hm: (x 0+y 0+1)*P=r 0*P:=congrArg (·*P) (h 0)
    change x 0*P+address (List.ofFn fun i:Fin K=>r i.succ) (List.ofFn fun i:Fin K=>x i.succ)+
      (y 0*P+address (List.ofFn fun i:Fin K=>r i.succ) (List.ofFn fun i:Fin K=>y i.succ))+1=r 0*P
    change address (List.ofFn fun i:Fin K=>r i.succ) (List.ofFn fun i:Fin K=>x i.succ)+
      address (List.ofFn fun i:Fin K=>r i.succ) (List.ofFn fun i:Fin K=>y i.succ)+1=P at hh
    calc _=x 0*P+y 0*P+(address (List.ofFn fun i:Fin K=>r i.succ) (List.ofFn fun i:Fin K=>x i.succ)+
      address (List.ofFn fun i:Fin K=>r i.succ) (List.ofFn fun i:Fin K=>y i.succ)+1):=by ring
    _=(x 0+y 0+1)*P:=by rw [hh];ring
    _=_:=hm
def low {K:ℕ} (r:Fin K→ℕ) (j:ℕ) (i:Fin K):ℕ:=((iterate (initialState r) j).1 i).length
def high {K:ℕ} (r:Fin K→ℕ) (j:ℕ) (i:Fin K):ℕ:=((iterate (initialState r) j).2 i).length
theorem digit_sum {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (j:ℕ) (i:Fin K):
    low r j i+high r j i+1=r i:=by
  have h:=iterate_radix (initialState r) j i
  rw [initial_radix r hr] at h
  exact h
def highKey {K:ℕ} (r:Fin K→ℕ) (j:ℕ):List ℕ:=List.ofFn fun i=>high r j i.rev
def lowKey {K:ℕ} (r:Fin K→ℕ) (j:ℕ):List ℕ:=List.ofFn fun i=>low r j i.rev
theorem source_capacity {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i):
    capacity (initialState r)=(List.ofFn fun i=>r i.rev).prod:=by
  rw [CapacityUnary.capacity_product r hr,ofFn_rev,List.prod_reverse]
theorem low_address {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (j:ℕ) (hj:j<capacity (initialState r)):
    address (List.ofFn fun i=>r i.rev) (lowKey r j)=j:=by
  let x:∀i,Fin (r i):=fun i=>⟨low r j i,by have:=digit_sum r hr j i;omega⟩
  let s:=iterate (initialState r) j
  have he:s=digitState r x:=by
    apply Prod.ext
    · funext i
      exact (iterate_canonical r j i).1
    · funext i
      have h:=digit_sum r hr j i
      change s.2 i=List.replicate (r i-low r j i-1) false
      rw [(iterate_canonical r j i).2]
      congr 1
      change high r j i=_
      omega
  have h:=iterate_rank r j hj
  change rank s=j at h
  rw [he,rank_address_reverse] at h
  rw [ofFn_rev,lowKey,ofFn_rev]
  exact h
theorem high_address {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (j:ℕ) (hj:j<capacity (initialState r)):
    address (List.ofFn fun i=>r i.rev) (highKey r j)=capacity (initialState r)-1-j:=by
  have h:=address_complement (fun i=>r i.rev) (fun i=>low r j i.rev) (fun i=>high r j i.rev) (fun i=>digit_sum r hr j i.rev)
  change address (List.ofFn fun i=>r i.rev) (lowKey r j)+address (List.ofFn fun i=>r i.rev) (highKey r j)+1=_ at h
  rw [low_address r hr j hj,←source_capacity r hr] at h
  omega
theorem high_valid {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (j:ℕ):
    Valid (List.ofFn fun i=>r i.rev) (highKey r j):=by
  apply LocalGridMembership.valid_ofFn (fun i=>r i.rev) (fun i=>⟨high r j i.rev,by have:=digit_sum r hr j i.rev;omega⟩)
theorem actualKeys_exact {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i):
    (List.range (capacity (initialState r))).reverse.map (highKey r)=keys (List.ofFn fun i=>r i.rev):=by
  let C:=capacity (initialState r)
  apply List.ext_getElem
  · simp [keys_length,source_capacity r hr]
  · intro i hi hi'
    have hiC:i<C:=by simpa [C] using hi
    have hj:C-1-i<C:=by omega
    have he:=keys_at _ _ (high_valid r hr (C-1-i))
    rw [high_address r hr (C-1-i) hj] at he
    change (keys (List.ofFn fun j=>r j.rev))[C-1-(C-1-i)]?=some (highKey r (C-1-i)) at he
    rw [show C-1-(C-1-i)=i by omega,List.getElem?_eq_getElem hi'] at he
    rw [List.getElem_map,List.getElem_reverse]
    simp only [List.getElem_range,List.length_range]
    exact (Option.some.inj he).symm
def keyRecord (xs:List ℕ):List Bool:=
  true::(xs.map fun x=>FieldParse.wire (List.replicate (x+1) false)).flatten
theorem record_exact {K:ℕ} (r:Fin K→ℕ) (j:ℕ):
    LengthOdometerLoop.record (iterate (initialState r) j)=keyRecord (highKey r j):=by
  unfold LengthOdometerLoop.record keyRecord highKey
  congr 2
  rw [List.map_ofFn]
  change _=(List.ofFn fun i:Fin K=>(fun k=>FieldParse.wire (List.replicate (high r j k+1) false)) i.rev)
  rw [ofFn_rev (fun k:Fin K=>FieldParse.wire (List.replicate (high r j k+1) false))]
  apply congrArg List.reverse
  unfold LengthTupleEncode.fields
  apply congrArg List.ofFn
  funext i
  have hcanon:= (iterate_canonical r j i).2
  change FieldParse.wire (false::(iterate (initialState r) j).2 i)=FieldParse.wire (List.replicate (high r j i+1) false)
  rw [List.replicate_succ];change _=FieldParse.wire (false::List.replicate ((iterate (initialState r) j).2 i).length false);rw [←hcanon]
theorem output_exact {K:ℕ} (r:Fin K→ℕ) (j n:ℕ) (tail:List Bool):
    LengthOdometerLoop.outputFrom r j n tail=((List.range' j n).reverse.map (fun k=>keyRecord (highKey r k))).flatten++tail:=by
  induction n generalizing j tail with
  | zero=>simp [LengthOdometerLoop.outputFrom]
  | succ n ih=>
    rw [LengthOdometerLoop.outputFrom,ih,record_exact,List.range'_succ,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,
      List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
theorem encoded_lex {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U:ℕ) (hU:∀i,r i≤U):
    let C:=capacity (initialState r)
    ∃t≤C*LengthOdometerLoop.stageClock K U+1,Ticks (TM2.step LengthOdometerLoop.machine) t
      (LengthOdometerLoop.cfg (some (.emit (LengthTupleEncode.start K))) none (initialState r) [false])
      (LengthOdometerLoop.cfg none (some true) (iterate (initialState r) C)
        ((keys (List.ofFn fun i=>r i.rev)).flatMap keyRecord++[false])):=by
  intro C
  obtain ⟨t,ht,h⟩:=LengthOdometerLoop.encoded_all r hr U hU
  rw [output_exact,←List.range_eq_range'] at h
  change Ticks _ _ _ (LengthOdometerLoop.cfg none (some true) (iterate (initialState r) C)
    (((List.range C).reverse.map (fun j=>keyRecord (highKey r j))).flatten++[false])) at h
  have he:(List.range C).reverse.map (fun j=>keyRecord (highKey r j))=((List.range C).reverse.map (highKey r)).map keyRecord:=by simp [List.map_map,Function.comp_def]
  rw [he,actualKeys_exact r hr] at h
  exact ⟨t,ht,h⟩
end SharpSparseBases.Algorithm.Binary.PivotParameterOrder

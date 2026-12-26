module
public import SharpSparseBases.AlgorithmMachineWeightedFactorsClock
public import SharpSparseBases.AlgorithmMachineRecount

/-! A literal finite source incidence mask and unary-address request
stream suffice to obtain the exact membership tag stream. Constant
marker and forced-token tests are explicit requests; membership bits
are looked up by the physical Recount controller, not supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedMask
open WeightedTagSource
open SharpSparseBases.Algorithm

def row {b N : ℕ} : Kind b N→Fin 4→Finset (Fin N)
 | .hit I,_=>I
 | .pair I _ _ _ _,_=>I
 | .paired I Ic J Jc,r=>![I,Ic,J,Jc] r
def index {N : ℕ} (r : Fin 4) (c : Fin N) : ℕ :=
  ((finProdFinEquiv : Fin 4 × Fin N ≃ Fin (4*N)) (r,c)).val
def mask {b N : ℕ} (k : Kind b N) : List Bool :=
  List.ofFn fun v : Fin (4*N) =>
    let rc:=(finProdFinEquiv : Fin 4 × Fin N ≃ Fin (4*N)).symm v
    decide (rc.2∈row k rc.1)
def const (x : Bool) : Recount.Request:=if x then [[]] else []
def lookup {N : ℕ} (r : Fin 4) (c : Fin N) : Recount.Request:=[[index r c]]
theorem const_hit (s : List Bool) (x : Bool) : Recount.requestHit s (const x)=x := by cases x <;> rfl
theorem mask_length {b N : ℕ} (k : Kind b N) : (mask k).length=4*N:=by simp [mask]
theorem index_lt {b N : ℕ} (k : Kind b N) (r : Fin 4) (c : Fin N) : index r c<(mask k).length := by
  rw [mask_length];exact ((finProdFinEquiv : Fin 4 × Fin N ≃ Fin (4*N)) (r,c)).isLt
theorem lookup_hit {b N : ℕ} (k : Kind b N) (r : Fin 4) (c : Fin N) :
    Recount.requestHit (mask k) (lookup r c)=decide (c∈row k r) := by
  simp only [Recount.requestHit,Recount.cellHit,lookup,List.any_cons,List.any_nil,List.all_cons,List.all_nil,Bool.or_false,Bool.and_true]
  rw [List.getElem?_eq_getElem (index_lt k r c)]
  simp only [Option.getD_some,mask,List.getElem_ofFn]
  let e : Fin 4 × Fin N ≃ Fin (4*N):=finProdFinEquiv
  change decide ((e.symm (e (r,c))).2 ∈ row k (e.symm (e (r,c))).1) = _
  rw [Equiv.symm_apply_apply]

def tokenRequests {b N : ℕ} (k : Kind b N) (t : ColumnToken b N) : List Recount.Request:=
  match k with
  | .hit _ => [const true,const false,const false,lookup 0 t.2,const false,const false]
  | .pair _ i j a d => [const true,const false,const (decide (t.1=i∨t.1=j)),
      if t.1=i→t.2=a then (if t.1=j→t.2=d then lookup 0 t.2 else const false) else const false,
      const false,const false]
  | .paired _ _ _ _ => [const true,const true,lookup 0 t.2,lookup 1 t.2,lookup 2 t.2,lookup 3 t.2]

set_option linter.unusedSimpArgs false in
theorem token_exact {b N : ℕ} (k : Kind b N) (t : ColumnToken b N) :
    (tokenRequests k t).map (Recount.requestHit (mask k)) = WeightedFactor.tagWire (tag k t) := by
  cases k with
  | hit I=>by_cases h:t.2∈I <;> simp [tokenRequests,tag,WeightedFactor.tagWire,WeightedFactor.tagBits,const_hit,lookup_hit,row,h]
  | paired I Ic J Jc=>by_cases h₁:t.2∈I <;> by_cases h₂:t.2∈Ic <;> by_cases h₃:t.2∈J <;> by_cases h₄:t.2∈Jc <;> simp [tokenRequests,tag,WeightedFactor.tagWire,WeightedFactor.tagBits,const_hit,lookup_hit,row,h₁,h₂,h₃,h₄]
  | pair I i j a d=>
    by_cases h₁:t.1=i→t.2=a <;> by_cases h₂:t.1=j→t.2=d
    all_goals
      simp only [tokenRequests,tag,WeightedFactor.tagWire,WeightedFactor.tagBits,List.map_cons,List.map_nil,const_hit]
      first | rw [ite_eq_left h₁] | rw [ite_eq_right h₁]
      try (first | rw [ite_eq_left h₂] | rw [ite_eq_right h₂])
      by_cases hI:t.2∈I <;> simp [const_hit,lookup_hit,row,hI,show (t.2∈I ∧ (t.1=i→t.2=a) ∧ (t.1=j→t.2=d)) ↔
        (t.2∈I ∧ (t.1=i→t.2=a) ∧ (t.1=j→t.2=d)) from Iff.rfl,h₁,h₂]
    tauto

def valid (s : List Bool) (rs : List Recount.Request) : Prop :=
  ∀q∈rs,∀c∈q,∀i∈c,i<s.length
theorem valid_const (s : List Bool) (x : Bool) : valid s [const x] := by cases x <;> simp [valid,const]
theorem valid_lookup {b N : ℕ} (k : Kind b N) (r : Fin 4) (c : Fin N) :
    valid (mask k) [lookup r c] := by simp [valid,lookup,index_lt]
theorem valid_append {s : List Bool} {xs ys : List Recount.Request} :
    valid s (xs++ys) ↔ valid s xs∧valid s ys := by
  constructor
  · intro h
    exact ⟨fun q hq=>h q (List.mem_append_left _ hq),fun q hq=>h q (List.mem_append_right _ hq)⟩
  · intro h q hq
    rcases List.mem_append.mp hq with hq|hq
    · exact h.1 q hq
    · exact h.2 q hq
theorem token_valid {b N : ℕ} (k : Kind b N) (t : ColumnToken b N) :
    valid (mask k) (tokenRequests k t) := by
  cases k with
  | hit I=>simp [tokenRequests,valid,const,lookup,index_lt]
  | paired I Ic J Jc=>simp [tokenRequests,valid,const,lookup,index_lt]
  | pair I i j a d=>
    by_cases h₁:t.1=i→t.2=a <;> by_cases h₂:t.1=j→t.2=d <;>
      simp [tokenRequests,valid,const,lookup,index_lt,h₁,h₂]
def supportRequests {b N : ℕ} (k : Kind b N) (ts : List (ColumnToken b N)) : List Recount.Request:=
  ts.flatMap (tokenRequests k)++[const false]
theorem support_exact {b N : ℕ} (k : Kind b N) (ts : List (ColumnToken b N)) :
    (supportRequests k ts).map (Recount.requestHit (mask k))=WeightedFactor.supportWire (ts.map (tag k)) := by
  induction ts with
  | nil=>simp [supportRequests,WeightedFactor.supportWire,const_hit]
  | cons t ts ih=>simpa [supportRequests,WeightedFactor.supportWire,List.flatMap_cons,List.map_append,token_exact,List.append_assoc] using congrArg (WeightedFactor.tagWire (tag k t)++·) ih
theorem support_valid {b N : ℕ} (k : Kind b N) (ts : List (ColumnToken b N)) :
    valid (mask k) (supportRequests k ts) := by
  induction ts with
  | nil=>simpa [supportRequests] using valid_const (mask k) false
  | cons t ts ih=>simpa [supportRequests,List.flatMap_cons,List.append_assoc,valid_append] using And.intro (token_valid k t) ih

def factorsRequests {b N : ℕ} (k : Kind b N) (ss : List (List (ColumnToken b N))) : List Recount.Request:=
  ss.flatMap (fun ts=>const true::supportRequests k ts)++[const false]
theorem factors_exact {b N : ℕ} (k : Kind b N) (ss : List (List (ColumnToken b N))) :
    (factorsRequests k ss).map (Recount.requestHit (mask k))=WeightedFactors.wire (ss.map (List.map (tag k))) := by
  induction ss with
  | nil=>simp [factorsRequests,WeightedFactors.wire,const_hit]
  | cons ts ss ih=>
    simpa [factorsRequests,WeightedFactors.wire,WeightedFactors.supportRecord,List.flatMap_cons,List.map_append,
      const_hit,support_exact,List.append_assoc] using congrArg (WeightedFactors.supportRecord (ts.map (tag k))++·) ih
theorem factors_valid {b N : ℕ} (k : Kind b N) (ss : List (List (ColumnToken b N))) :
    valid (mask k) (factorsRequests k ss) := by
  induction ss with
  | nil=>simpa [factorsRequests] using valid_const (mask k) false
  | cons ts ss ih=>
    have h₁:=valid_const (mask k) true
    have h₂:=support_valid k ts
    have h₃:valid (mask k) (const true::supportRequests k ts):=(valid_append).mpr ⟨h₁,h₂⟩
    simpa [factorsRequests,List.flatMap_cons,List.append_assoc] using (valid_append).mpr ⟨h₃,ih⟩
  
theorem source_request_exact {b N : ℕ} (d : Descr b N) (pre : List (ColumnToken b N))
    (rest : List (List (ColumnToken b N))) :
    (factorsRequests d.kind ((pre.map fun t=>[t])++rest)).map (Recount.requestHit (mask d.kind)) =
      WeightedFactors.wire (supports d pre rest) := by
  rw [factors_exact]
  simp [supports,List.map_append,List.map_map,Function.comp_def]

end SharpSparseBases.Algorithm.Binary.WeightedMask

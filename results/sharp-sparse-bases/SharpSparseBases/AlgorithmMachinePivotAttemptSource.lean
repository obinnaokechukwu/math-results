module
public import SharpSparseBases.AlgorithmMachinePivotParameterOrder
public import SharpSparseBases.AlgorithmMachineSingletonSourceOrder
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotParameterOrder
open SharpSparseBases.Algorithm LocalOdometer LocalDense GridChosenSource Turing ConditionalTM2
open scoped BigOperators
variable {d:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ}
def attempts (R r:ℕ) (order:∀i,List (Z i)):List (ℕ×GridTuple Z×Fin R×ℕ):=
  (List.range (r+1)).flatMap fun v=>
    (enumeratePi d Z order).flatMap fun z=>
      (List.ofFn (fun p:Fin R=>p)).flatMap fun p=>
        (List.range (R-1)).map fun s=>(v,z,p,s+1)
def attemptKey {R:ℕ} (rz:∀i,Z i≃Fin (b i)) (q:ℕ×GridTuple Z×Fin R×ℕ):List ℕ:=
  q.1::(List.ofFn fun i=>(rz i (q.2.1 i)).val)++[q.2.2.1.val,q.2.2.2-1]
def logicalRad (b:Fin d→ℕ) (R r:ℕ):Fin (d+3)→ℕ:=
  Fin.cons (r+1) (Fin.snoc (Fin.snoc b R) (R-1))
def physicalRad (b:Fin d→ℕ) (R r:ℕ):Fin (d+3)→ℕ:=
  fun j=>logicalRad b R r j.rev
theorem logical_list (b:Fin d→ℕ) (R r:ℕ):
    List.ofFn (logicalRad b R r)=(r+1)::List.ofFn b++[R,R-1]:=by
  rw [logicalRad,List.ofFn_cons,ofFn_snoc,ofFn_snoc]
  simp [List.append_assoc]
theorem physical_list (b:Fin d→ℕ) (R r:ℕ):
    (List.ofFn fun j=>(physicalRad b R r) j.rev)=(r+1)::List.ofFn b++[R,R-1]:=by
  have he:(fun j=>(physicalRad b R r) j.rev)=logicalRad b R r:=by funext j; simp [physicalRad]
  rw [he,logical_list]
set_option linter.unusedSimpArgs false in
theorem attempts_keys (rz:∀i,Z i≃Fin (b i)) (R r:ℕ):
    (attempts R r (fun i=>List.ofFn (rz i).symm)).map (attemptKey rz)=
      keys (List.ofFn fun j=>(physicalRad b R r) j.rev):=by
  rw [physical_list]
  change _=keys ((r+1)::(List.ofFn b++[R,R-1]))
  rw [keys]
  unfold attempts
  rw [SingletonSourceOrder.enum_equiv rz]
  simp only [List.map_flatMap,List.map_map,List.flatMap_map,Function.comp_def]
  apply flatMap_congr
  intro v hv
  change _=(keys (List.ofFn b++[R,R-1])).map (fun x=>v::x)
  rw [keys_append,←keys_enum b,List.flatMap_map,List.map_flatMap]
  simp only [List.map_map,Function.comp_def]
  apply flatMap_congr
  intro z hz
  have he:(List.ofFn (id:Fin R→Fin R)).map Fin.val=List.range R:=by rw [List.map_ofFn];exact range_projection R
  simp only [keys,List.map_flatMap,List.map_map,Function.comp_def]
  rw [←he,List.flatMap_map]
  simp only [attemptKey,Equiv.apply_symm_apply,Nat.add_sub_cancel,List.map_flatMap,List.map_map,Function.comp_def]
  apply flatMap_congr
  intro p hp
  simp [keys,List.map_flatMap,List.map_map,List.flatMap_map,Function.comp_def]
  induction List.range (R-1) <;> simp_all
theorem attempts_length (rz:∀i,Z i≃Fin (b i)) (R r:ℕ):
    (attempts R r (fun i=>List.ofFn (rz i).symm)).length=
      (r+1)*(∏ i,b i)*R*(R-1):=by
  have h:=congrArg List.length (attempts_keys rz R r)
  simp only [List.length_map,keys_length,physical_list,List.prod_cons,List.prod_append,List.prod_nil,List.prod_ofFn] at h
  rw [h]
  ring
theorem encoded_attempts (rz:∀i,Z i≃Fin (b i)) (R r U:ℕ)
    (hr:∀i,0<physicalRad b R r i) (hU:∀i,physicalRad b R r i≤U):
    let dims:=physicalRad b R r
    let jobs:=attempts R r (fun i=>List.ofFn (rz i).symm)
    ∃t≤jobs.length*LengthOdometerLoop.stageClock (d+3) U+1,
      Ticks (TM2.step LengthOdometerLoop.machine) t
        (LengthOdometerLoop.cfg (some (.emit (LengthTupleEncode.start (d+3)))) none (initialState dims) [false])
        (LengthOdometerLoop.cfg none (some true) (iterate (initialState dims) jobs.length)
          (jobs.flatMap (fun q=>keyRecord (attemptKey rz q))++[false])):=by
  intro dims jobs
  obtain ⟨t,ht,h⟩:=encoded_lex dims hr U hU
  have he:=attempts_keys rz R r
  change jobs.map (attemptKey rz)=keys (List.ofFn fun i=>dims i.rev) at he
  have hC:capacity (initialState dims)=jobs.length:=by
    rw [source_capacity dims hr,←keys_length,←he,List.length_map]
  rw [←he,hC] at h
  rw [hC] at ht
  simpa only [List.flatMap_map,Function.comp_def] using (show ∃t≤jobs.length*LengthOdometerLoop.stageClock (d+3) U+1,Ticks _ t _ _ from ⟨t,ht,h⟩)
end SharpSparseBases.Algorithm.Binary.PivotParameterOrder

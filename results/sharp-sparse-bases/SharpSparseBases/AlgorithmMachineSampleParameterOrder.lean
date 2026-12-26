module
public import SharpSparseBases.AlgorithmMachinePivotParameterOrder
import Mathlib.Tactic
/-! Literal weighted sample outer (v,b) enumeration. The actual high
digits, after prepending each record, are ascending lexicographic; each
length is a positive field and the leading v is encoded as v+1. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleParameterOrder
open SharpSparseBases.Algorithm GridChosenSource LocalDense LocalOdometer PivotParameterOrder Turing ConditionalTM2
def jobs (d r:ℕ):List (ℕ×(Fin d→ℕ)):=
  (List.range (r+1)).flatMap fun v=>(lengthOrders d r).map fun b=>(v,b)
def key {d:ℕ} (q:ℕ×(Fin d→ℕ)):List ℕ:=q.1::List.ofFn (fun i=>q.2 i-1)
def logicalDim (d r:ℕ):Fin (d+1)→ℕ:=Fin.cons (r+1) (fun _:Fin d=>r)
def dimensions (d r:ℕ):Fin (d+1)→ℕ:=fun i=>logicalDim d r i.rev
theorem dimensions_list (d r:ℕ): (List.ofFn fun i=>(dimensions d r) i.rev)=(r+1)::List.replicate d r:=by
  have h:(fun i=>(dimensions d r) i.rev)=logicalDim d r:=by funext i;simp [dimensions]
  rw [h,logicalDim,List.ofFn_cons,List.ofFn_const]
theorem lengths_keys (d r:ℕ):(lengthOrders d r).map (fun b=>List.ofFn fun i=>b i-1)=keys (List.replicate d r):=by
  induction d with
  | zero=>simp [lengthOrders,enumeratePi,keys]
  | succ d ih=>
    rw [lengthOrders,enumeratePi,List.map_flatMap]
    simp only [List.map_map,Function.comp_def]
    rw [List.replicate_succ,keys,List.flatMap_map]
    apply flatMap_congr
    intro x hx
    have he:(fun b:Fin d→ℕ=>List.ofFn fun i=>(Fin.cons (x+1) b i)-1)=
        fun b=>x::(List.ofFn fun i=>b i-1):=by funext b;rw [List.ofFn_succ];simp
    rw [he]
    change ((lengthOrders d r).map fun b=>x::List.ofFn (fun i=>b i-1))=_
    rw [←ih,List.map_map];rfl
theorem jobs_keys (d r:ℕ):(jobs d r).map key=keys (List.ofFn fun i=>(dimensions d r) i.rev):=by
  rw [dimensions_list,keys,jobs,List.map_flatMap]
  apply flatMap_congr
  intro v hv
  rw [List.map_map,←lengths_keys,List.map_map]
  rfl
theorem jobs_length (d r:ℕ):(jobs d r).length=(r+1)*r^d:=by
  have H:=congrArg List.length (jobs_keys d r)
  simpa only [List.length_map,keys_length,dimensions_list,List.prod_cons,List.prod_replicate] using H
theorem dimensions_pos (d r:ℕ) (hr:0<r):∀i,0 < dimensions d r i:=by
  intro i
  unfold dimensions logicalDim
  generalize i.rev=j
  refine Fin.cases ?_ (fun k=>?_) j <;> simp [hr]
theorem dimensions_bound (d r:ℕ):∀i,dimensions d r i≤r+1:=by
  intro i
  unfold dimensions logicalDim
  generalize i.rev=j
  refine Fin.cases ?_ (fun k=>?_) j <;> simp
theorem dimensions_high (d r:ℕ) (i:Fin (d+1)):
    dimensions d r i-1=if i=Fin.last d then r else r-1:=by
  unfold dimensions logicalDim
  refine Fin.lastCases ?_ (fun j=>?_) i
  · simp
  · have he:j.castSucc.rev=j.rev.succ:=by apply Fin.ext;simp [Fin.val_rev];omega
    rw [he,Fin.cons_succ]
    simp [Fin.castSucc_ne_last]
theorem encoded_source (d r:ℕ) (hr:0<r):
    let rad:=dimensions d r
    let js:=jobs d r
    ∃n≤(r+1)*r^d*LengthOdometerLoop.stageClock (d+1) (r+1)+1,
      Ticks (TM2.step LengthOdometerLoop.machine) n
        (LengthOdometerLoop.cfg (some (.emit (LengthTupleEncode.start (d+1)))) none (initialState rad) [false])
        (LengthOdometerLoop.cfg none (some true) (iterate (initialState rad) js.length)
          ((js.flatMap fun q=>keyRecord (key q))++[false])):=by
  intro rad js
  obtain ⟨n,hn,hRun⟩:=encoded_lex rad (dimensions_pos d r hr) (r+1) (dimensions_bound d r)
  have hC:capacity (initialState rad)=js.length:=by
    rw [source_capacity rad (dimensions_pos d r hr),←keys_length,←jobs_keys,List.length_map]
  rw [hC,←jobs_keys] at hRun
  rw [hC,jobs_length] at hn
  exact ⟨n,hn,by simpa only [List.flatMap_map,Function.comp_def] using hRun⟩
end SharpSparseBases.Algorithm.Binary.SampleParameterOrder

module
public import SharpSparseBases.AlgorithmMachineRawHeader
public import SharpSparseBases.AlgorithmMachinePivotParameterOrder
import Mathlib.Tactic
/-! Physically parse one lexicographic pivot attempt record. All record
fields encode positive unary lengths. The level, middle and pivot
ranks each spend their compulsory leading token; the quota keeps its
full positive length and is converted one token at a time to true. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAttemptDecode
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank (k:ℕ) | header (b:RawHeader.Bank (k+1)) | quota
deriving DecidableEq,Repr,Fintype
inductive Phase (k:ℕ) | next | parse (p:RawHeader.Phase (k+1)) | rank (i:Fin k) | quota | done
deriving DecidableEq,Repr,Fintype
abbrev Alphabet {k:ℕ} (_:Bank k):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (k:ℕ):=TM2.Cfg (@Alphabet k) (Phase k) Register
abbrev Stmt (k:ℕ):=TM2.Stmt (@Alphabet k) (Phase k) Register
def phaseAt (k j:ℕ):Phase k:=if hj:j<k then .rank ⟨j,hj⟩ else .quota
def layout (k:ℕ):Layout (RawHeader.Alphabet (k+1)) (@Alphabet k):=
  ⟨⟨Bank.header,fun _ _ h=>Bank.header.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine {k:ℕ}:Phase k→Stmt k
  | .next=>.pop (.header .stream) (fun _ b=>b) (.branch (·=some true)
      (.load (fun _=>none) (.goto fun _=>.parse (RawHeader.phaseAt (k+1) 0))) (.goto fun _=>.done))
  | .parse p=>relocate (layout k) Phase.parse (fun _=>phaseAt k 0) (RawHeader.machine p)
  | .rank i=>.pop (.header (.field i.castSucc)) (fun _ _=>none) (.goto fun _=>phaseAt k (i.val+1))
  | .quota=>.pop (.header (.field (Fin.last k))) (fun _ b=>b)
    (.branch Option.isSome (.push .quota (fun _=>true) (.goto fun _=>.quota)) (.goto fun _=>.done))
  | .done=>.load (fun _=>none) .halt
def owners {k:ℕ} (wire:List Bool) (fields:Fin (k+1)→List Bool) (quota:List Bool):Bank k→List Bool
  | .header b=>RawHeader.owners wire [] [] fields b | .quota=>quota
def cfg {k:ℕ} (p:Option (Phase k)) (r:Register) (wire:List Bool) (fields:Fin (k+1)→List Bool) (quota:List Bool):Cfg k:=
  ⟨p,r,owners wire fields quota⟩
theorem stack_calls {k:ℕ} (p:Phase k):stackCalls (machine p)≤2:=by
  cases p with
  | parse p=>rw [machine,relocate_calls];exact RawHeader.stack_calls p
  | _=>simp [machine,stackCalls]
def positiveFields {k:ℕ} (x:Fin (k+1)→ℕ):Fin (k+1)→List Bool:=fun i=>List.replicate (x i+1) false
def discounted {k:ℕ} (x:Fin (k+1)→ℕ) (j:ℕ):Fin (k+1)→List Bool:=
  fun i=>List.replicate (if i.val<j then x i else x i+1) false
def finalFields {k:ℕ} (x:Fin (k+1)→ℕ):Fin (k+1)→List Bool:=
  fun i=>if i=Fin.last k then [] else List.replicate (x i) false
theorem parseRun {k:ℕ} (fields:Fin (k+1)→List Bool) (tail:List Bool):
    Ticks (TM2.step machine) (RawHeader.costFrom fields 0+2)
      (cfg (some .next) none (true::RawHeader.wireFrom fields 0++tail) (fun _=>[]) [])
      (cfg (some (phaseAt k 0)) none tail fields []):=by
  have h0:TM2.step machine (cfg (some .next) none (true::RawHeader.wireFrom fields 0++tail) (fun _=>[]) [])=
    some (cfg (some (.parse (RawHeader.phaseAt (k+1) 0))) none (RawHeader.wireFrom fields 0++tail) (fun _=>[]) []):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,RawHeader.owners]
    funext j;cases j with | header b=>cases b <;> rfl | _=>rfl
  have h:=RawHeader.encoded_header fields tail
  have hrel:Related (layout k) Phase.parse (fun _=>phaseAt k 0) (RawHeader.input fields tail)
      (cfg (some (.parse (RawHeader.phaseAt (k+1) 0))) none (RawHeader.wireFrom fields 0++tail) (fun _=>[]) []):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (layout k) Phase.parse (fun _=>phaseAt k 0) RawHeader.machine machine (fun _=>rfl) h hrel
  have he:u=owners tail fields []:=by
    funext j;cases j with
    | header b=>have H:=congrFun hp b;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | _=>exact hf _ (by intro k h;cases h)
  rw [he] at hu
  change Ticks (TM2.step machine) (RawHeader.costFrom fields 0+1) (cfg (some (.parse (RawHeader.phaseAt (k+1) 0))) none (RawHeader.wireFrom fields 0++tail) (fun _=>[]) []) (cfg (some (phaseAt k 0)) none tail fields []) at hu
  simpa [Nat.add_comm 1,Nat.add_assoc] using ticks_join (ticks_one h0) hu
theorem rankStep {k:ℕ} (x:Fin (k+1)→ℕ) (tail:List Bool) (i:Fin k):
    TM2.step machine (cfg (some (.rank i)) none tail (discounted x i.val) [])=
      some (cfg (some (phaseAt k (i.val+1))) none tail (discounted x (i.val+1)) []):=by
  have h:discounted x i.val i.castSucc=false::List.replicate (x i.castSucc) false:=by simp [discounted,List.replicate_succ]
  have he:Function.update (owners tail (discounted x i.val) []) (.header (.field i.castSucc))
      (List.replicate (x i.castSucc) false)=owners tail (discounted x (i.val+1)) []:=by
    funext j;cases j with
    | quota=>rfl
    | header b=>cases b with
      | field j=>
        by_cases hj:j=i.castSucc
        · subst j;simp [owners,RawHeader.owners,Function.update,discounted]
        · have hne:j.val≠i.val:=fun h=>hj (Fin.ext h)
          have hiff : j.val ≤ i.val ↔ j.val < i.val := by omega
          simp [owners,RawHeader.owners,Function.update,discounted,hj,hiff]
      | _=>rfl
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,RawHeader.owners,h]
  exact he
theorem discount_run {k:ℕ} (x:Fin (k+1)→ℕ) (tail:List Bool) (j:ℕ) (hj:j≤k):
    Ticks (TM2.step machine) (k-j) (cfg (some (phaseAt k j)) none tail (discounted x j) [])
      (cfg (some .quota) none tail (discounted x k) []):=by
  by_cases h:j<k
  · have h0:=ticks_one (rankStep x tail ⟨j,h⟩)
    have h1:=discount_run x tail (j+1) (by omega)
    rw [show k-j=1+(k-(j+1)) by omega]
    simpa [phaseAt,h] using ticks_join h0 h1
  · have he:j=k:=by omega
    subst j
    rw [Nat.sub_self]
    simp only [phaseAt,lt_self_iff_false,dite_false]
    exact .nil _
termination_by k-j
decreasing_by omega
theorem quota_run {k:ℕ} (x:Fin (k+1)→ℕ) (tail:List Bool) (n:ℕ) (acc:List Bool) (v:Register):
    Ticks (TM2.step machine) (n+2)
      (cfg (some .quota) v tail (Function.update (finalFields x) (Fin.last k) (List.replicate n false)) acc)
      (cfg none none tail (finalFields x) (List.replicate n true++acc)):=by
  induction n generalizing acc v with
  | zero=>
    have he:Function.update (finalFields x) (Fin.last k) []=finalFields x:=by funext j;by_cases h:j=Fin.last k <;> simp [h,finalFields]
    simp only [List.replicate_zero,List.nil_append,Nat.zero_add]
    rw [he]
    have h0:TM2.step machine (cfg (some .quota) v tail (finalFields x) acc)=some (cfg (some .done) none tail (finalFields x) acc):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,RawHeader.owners,finalFields]
    have h1:TM2.step machine (cfg (some .done) none tail (finalFields x) acc)=some (cfg none none tail (finalFields x) acc):=rfl
    simpa using ticks_join (ticks_one h0) (ticks_one h1)
  | succ n ih=>
    have h0:TM2.step machine (cfg (some .quota) v tail (Function.update (finalFields x) (Fin.last k) (List.replicate (n+1) false)) acc)=
      some (cfg (some .quota) (some false) tail (Function.update (finalFields x) (Fin.last k) (List.replicate n false)) (true::acc)):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,RawHeader.owners,List.replicate_succ]
      funext j;cases j with
      | quota=>rfl
      | header b=>cases b with
        | field j=>by_cases hj:j=Fin.last k <;> simp [hj,owners,RawHeader.owners,Function.update]
        | _=>rfl
    have h1:=ih (true::acc) (some false)
    simpa [List.replicate_succ',List.append_assoc,Nat.add_comm 1,Nat.add_assoc] using ticks_join (ticks_one h0) h1
theorem encoded_attempt {k:ℕ} (x:Fin (k+1)→ℕ) (tail:List Bool):
    let fields:=positiveFields x
    Ticks (TM2.step machine) (RawHeader.costFrom fields 0+2+k+(x (Fin.last k)+3))
      (cfg (some .next) none (PivotParameterOrder.keyRecord (List.ofFn x)++tail) (fun _=>[]) [])
      (cfg none none tail (finalFields x) (List.replicate (x (Fin.last k)+1) true)):=by
  intro fields
  have h0:=parseRun fields tail
  have hwire:PivotParameterOrder.keyRecord (List.ofFn x)++tail=true::RawHeader.wireFrom fields 0++tail:=by
    simp [PivotParameterOrder.keyRecord,RawHeader.wireFrom,RawHeader.pending,fields,positiveFields,List.map_ofFn,List.flatMap_def,Function.comp_def]
  have he:fields=discounted x 0:=by funext i;simp [fields,positiveFields,discounted]
  rw [←hwire,he] at h0
  have h1:=discount_run x tail 0 (Nat.zero_le _)
  simp only [Nat.sub_zero] at h1
  have he':discounted x k=Function.update (finalFields x) (Fin.last k) (List.replicate (x (Fin.last k)+1) false):=by
    funext i;by_cases hi:i=Fin.last k
    · subst i;simp [discounted,Function.update]
    · have hh:i.val<k:=by have:=i.isLt;have hne:i.val≠k:=fun h=>hi (Fin.ext h);omega
      simp [discounted,finalFields,Function.update,hi,hh]
  rw [he'] at h1
  have h2:=quota_run x tail (x (Fin.last k)+1) [] none
  simp only [List.append_nil] at h2
  rw [←he] at h0
  -- recover exact start/end field alias without modifying raw word
  rw [he] at h0
  simpa [←he,Nat.add_assoc] using ticks_join (ticks_join h0 h1) h2
end SharpSparseBases.Algorithm.Binary.PivotAttemptDecode

module
public import SharpSparseBases.AlgorithmMachineSampleRawParams
public import SharpSparseBases.AlgorithmMachineSampleAttemptDecode
public import SharpSparseBases.AlgorithmMachineTrialListSource
import Mathlib.Tactic
/-! Actual outer sample traversal. The original live-mask parameter
generator is linked first, then each canonical (v,b) wire record is
physically parsed. The group itself has a separate finite controller
and a literal physical readiness/output contract; no candidate records
are supplied at original entry. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleOuterLoop
open Turing StackLinker CountedStackCompiler ConditionalTM2 SharpSparseBases.Algorithm
variable {d:ℕ} {X Q:Type} [DecidableEq X]
inductive Bank (d:ℕ) (X:Type) | params (k:SampleRawParams.Bank d) | decode (k:SampleAttemptDecode.Bank d) | group (x:X)
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (d:ℕ) (X:Type) (_:Bank d X):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase (d:ℕ) (Q:Type) | params (p:SampleRawParams.Phase d) | next
 | decode (p:SampleAttemptDecode.Phase d) | group (p:Q) | done
instance :Inhabited (Phase d Q):=⟨.done⟩
abbrev Cfg (d:ℕ) (X Q:Type):=TM2.Cfg (Alphabet d X) (Phase d Q) Reg
abbrev Stmt (d:ℕ) (X Q:Type):=TM2.Stmt (Alphabet d X) (Phase d Q) Reg
abbrev Child (d:ℕ) (X Q:Type):=Q→TM2.Stmt (Alphabet d X) Q Reg
def streamKey (d:ℕ) (X:Type):Bank d X:=.decode (.header .stream)
def paramSlot:SampleRawParams.Bank d→Bank d X
 | .loop (.emit .out)=>streamKey d X | k=>.params k
def paramBack:Bank d X→SampleRawParams.Bank d
 | .decode (.header .stream)=>SampleRawParams.outKey d
 | .params k=>k | _=>.work
omit [DecidableEq X] in
theorem param_inj:Function.Injective (paramSlot (d:=d) (X:=X)):=by
 apply Function.LeftInverse.injective (g:=paramBack)
 intro k
 cases k with
 | loop k=>cases k with | odo k=>rfl | emit k=>cases k <;> rfl
 | _=>rfl
def paramLayout (d:ℕ) (X:Type):Layout (SampleRawParams.Alphabet d) (Alphabet d X):=
 ⟨⟨paramSlot,param_inj⟩,fun _=>Equiv.refl Bool⟩
def decodeLayout (d:ℕ) (X:Type):Layout (SampleAttemptDecode.Alphabet d) (Alphabet d X):=
 ⟨⟨Bank.decode,fun _ _ e=>Bank.decode.inj e⟩,fun _=>Equiv.refl Bool⟩
def idLayout (d:ℕ) (X:Type):Layout (Alphabet d X) (Alphabet d X):=
 ⟨⟨id,fun _ _ e=>e⟩,fun _=>Equiv.refl Bool⟩
def machine (child:Child d X Q) (start:Q):Phase d Q→Stmt d X Q
 | .params p=>relocate (paramLayout d X) Phase.params (fun _=>.next) (SampleRawParams.machine p)
 | .next=>.peek (streamKey d X) (fun _ b=>b) (.branch (·=some true)
    (.load (fun _=>none) (.goto fun _=>.decode .next)) (.goto fun _=>.done))
 | .decode p=>relocate (decodeLayout d X) Phase.decode (fun _=>.group start) (SampleAttemptDecode.machine p)
 | .group p=>relocate (idLayout d X) Phase.group (fun _=>.next) (child p)
 | .done=>.load (fun _=>none) .halt
def state (base:Bank d X→List Bool) (wire:List Bool) (queue:X) (out:List Bool):Bank d X→List Bool
 | .decode k=>SampleAttemptDecode.owners wire (fun _=>[]) [] k
 | .group x=>if x=queue then out else base (.group x)
 | .params k=>base (.params k)
def decoded (base:Bank d X→List Bool) (wire:List Bool) (queue:X) (out:List Bool) (v:ℕ) (b:Fin d→ℕ):Bank d X→List Bool
 | .decode k=>SampleAttemptDecode.owners wire (SampleAttemptDecode.finalFields b) (List.replicate v true) k
 | k=>state base wire queue out k
theorem decode_once (child:Child d X Q) (start:Q) (base:Bank d X→List Bool) (queue:X) (out tail:List Bool)
    (v:ℕ) (b:Fin d→ℕ) (hb:∀i,0<b i):
    Ticks (TM2.step (machine child start)) (RawHeader.costFrom (SampleAttemptDecode.fields v b) 0+v+7)
      (⟨some .next,none,state base (PivotParameterOrder.keyRecord (SampleParameterOrder.key (v,b))++tail) queue out⟩:Cfg d X Q)
      ⟨some (.group start),none,decoded base tail queue out v b⟩:=by
  let key:=PivotParameterOrder.keyRecord (SampleParameterOrder.key (v,b))
  let s:=state base (key++tail) queue out
  have h1:Ticks (TM2.step (machine child start)) 1 (⟨some .next,none,s⟩:Cfg d X Q)
      ⟨some (.decode .next),none,s⟩:=ticks_one (by rfl)
  obtain ⟨z,hZ,hZP,hZF⟩:=halt_to_next (decodeLayout d X) Phase.decode (fun _=>.group start)
    SampleAttemptDecode.machine (machine child start) (fun _=>rfl) (SampleAttemptDecode.encoded v b hb tail)
    (b:=⟨some (.decode .next),none,s⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];rfl⟩
  have hz:z=decoded base tail queue out v b:=by
    funext k
    cases k with
    | decode k=>have H:=congrFun hZP k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | _=>exact hZF _ (by intro k e;cases e)
  rw [hz] at hZ
  have H:=ticks_join h1 hZ
  convert H using 1;omega
def paramWire {d:ℕ} (jobs:List (ℕ×(Fin d→ℕ))):List Bool:=
  jobs.flatMap (fun q=>PivotParameterOrder.keyRecord (SampleParameterOrder.key q))++[false]
def loopOut {d:ℕ} (group:ℕ→(Fin d→ℕ)→List Bool→List Bool)
    (jobs:List (ℕ×(Fin d→ℕ))) (out:List Bool):List Bool:=
  jobs.foldl (fun acc q=>group q.1 q.2 acc) out
theorem encoded_jobs (child:Child d X Q) (start:Q) (base:Bank d X→List Bool) (queue:X)
    (group:ℕ→(Fin d→ℕ)→List Bool→List Bool) (jobs:List (ℕ×(Fin d→ℕ))) (out:List Bool)
    (hValid:∀q∈jobs,∀i,0<q.2 i) (Tg Td:ℕ)
    (hDec:∀q∈jobs,RawHeader.costFrom (SampleAttemptDecode.fields q.1 q.2) 0+q.1+7≤Td)
    (hGroup:∀q∈jobs,∀tail old,∃t≤Tg,Ticks (TM2.step child) t
      ⟨some start,none,decoded base tail queue old q.1 q.2⟩
      ⟨none,none,state base tail queue (group q.1 q.2 old)⟩):
    ∃t≤jobs.length*(Td+Tg)+2,Ticks (TM2.step (machine child start)) t
      (⟨some .next,none,state base (paramWire jobs) queue out⟩:Cfg d X Q)
      ⟨none,none,state base [false] queue (loopOut group jobs out)⟩:=by
  induction jobs generalizing out with
  | nil=>
    have h1:Ticks (TM2.step (machine child start)) 1
      (⟨some .next,none,state base [false] queue out⟩:Cfg d X Q)
      ⟨some .done,some false,state base [false] queue out⟩:=ticks_one rfl
    have h2:Ticks (TM2.step (machine child start)) 1
      (⟨some .done,some false,state base [false] queue out⟩:Cfg d X Q) ⟨none,none,state base [false] queue out⟩:=ticks_one rfl
    exact ⟨2,by simp,ticks_join h1 h2⟩
  | cons q jobs ih=>
    have hm:q∈q::jobs:=List.mem_cons_self
    have h1:=decode_once child start base queue out (paramWire jobs) q.1 q.2 (hValid q hm)
    obtain ⟨n,hn,hRun⟩:=hGroup q hm (paramWire jobs) out
    obtain ⟨z,hZ,hP,_⟩:=halt_to_next (idLayout d X) Phase.group (fun _=>.next)
      child (machine child start) (fun _=>rfl) hRun
      (b:=⟨some (.group start),none,decoded base (paramWire jobs) queue out q.1 q.2⟩)
      ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];rfl⟩
    have he:z=state base (paramWire jobs) queue (group q.1 q.2 out):=by
      funext k;have H:=congrFun hP k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    rw [he] at hZ
    obtain ⟨m,hm',hRest⟩:=ih (group q.1 q.2 out)
      (fun x hx=>hValid x (List.mem_cons_of_mem _ hx))
      (fun x hx=>hDec x (List.mem_cons_of_mem _ hx))
      (fun x hx=>hGroup x (List.mem_cons_of_mem _ hx))
    refine ⟨RawHeader.costFrom (SampleAttemptDecode.fields q.1 q.2) 0+q.1+7+n+m,?_,?_⟩
    · have H:=hDec q hm
      rw [List.length_cons,Nat.succ_mul]
      omega
    · simpa [paramWire,loopOut,List.flatMap_cons,List.append_assoc] using ticks_join (ticks_join h1 hZ) hRest
end SharpSparseBases.Algorithm.Binary.SampleOuterLoop

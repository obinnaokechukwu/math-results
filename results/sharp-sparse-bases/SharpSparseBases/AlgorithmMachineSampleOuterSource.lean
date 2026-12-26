module
public import SharpSparseBases.AlgorithmMachineSampleOuterStart
public import SharpSparseBases.AlgorithmMachineGridSiteClock
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleOuterLoop
open Turing StackLinker CountedStackCompiler ConditionalTM2 SharpSparseBases.Algorithm
variable {d:ℕ} {X Q:Type} [DecidableEq X]
def boxLoop {d:ℕ} (group:ℕ→(Fin d→ℕ)→List (List Bool)) (jobs:List (ℕ×(Fin d→ℕ))) (acc:List (List Bool)):List (List Bool):=
 jobs.foldl (fun acc q=>group q.1 q.2++acc) acc
theorem encoded_box_jobs (child:Child d X Q) (start:Q) (base:Bank d X→List Bool) (queue:X)
    (group:ℕ→(Fin d→ℕ)→List (List Bool)) (jobs:List (ℕ×(Fin d→ℕ))) (acc:List (List Bool))
    (hValid:∀q∈jobs,∀i,0<q.2 i)
    (Tg Td:ℕ)
    (hDec:∀q∈jobs,RawHeader.costFrom (SampleAttemptDecode.fields q.1 q.2) 0+q.1+7≤Td)
    (hGroup:∀q∈jobs,∀tail old,∃t≤Tg,Ticks (TM2.step child) t
      ⟨some start,none,decoded base tail queue (TrialList.queueWire old) q.1 q.2⟩
      ⟨none,none,state base tail queue (TrialList.queueWire (group q.1 q.2++old))⟩):
    ∃t≤jobs.length*(Td+Tg)+2,Ticks (TM2.step (machine child start)) t
      (⟨some .next,none,state base (paramWire jobs) queue (TrialList.queueWire acc)⟩:Cfg d X Q)
      ⟨none,none,state base [false] queue (TrialList.queueWire (boxLoop group jobs acc))⟩:=by
  induction jobs generalizing acc with
  | nil=>
    have h1:Ticks (TM2.step (machine child start)) 1
      (⟨some .next,none,state base [false] queue (TrialList.queueWire acc)⟩:Cfg d X Q)
      ⟨some .done,some false,state base [false] queue (TrialList.queueWire acc)⟩:=ticks_one rfl
    have h2:Ticks (TM2.step (machine child start)) 1
      (⟨some .done,some false,state base [false] queue (TrialList.queueWire acc)⟩:Cfg d X Q)
      ⟨none,none,state base [false] queue (TrialList.queueWire acc)⟩:=ticks_one rfl
    exact ⟨2,by simp,ticks_join h1 h2⟩
  | cons q jobs ih=>
    have hm:q∈q::jobs:=List.mem_cons_self
    have h1:=decode_once child start base queue (TrialList.queueWire acc) (paramWire jobs) q.1 q.2 (hValid q hm)
    obtain ⟨n,hn,hRun⟩:=hGroup q hm (paramWire jobs) acc
    obtain ⟨z,hZ,hP,_⟩:=halt_to_next (idLayout d X) Phase.group (fun _=>.next)
      child (machine child start) (fun _=>rfl) hRun
      (b:=⟨some (.group start),none,decoded base (paramWire jobs) queue (TrialList.queueWire acc) q.1 q.2⟩)
      ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];rfl⟩
    have he:z=state base (paramWire jobs) queue (TrialList.queueWire (group q.1 q.2++acc)):=by
      funext k;have H:=congrFun hP k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    rw [he] at hZ
    obtain ⟨m,hm',hRest⟩:=ih (group q.1 q.2++acc)
      (fun x hx=>hValid x (List.mem_cons_of_mem _ hx))
      (fun x hx=>hDec x (List.mem_cons_of_mem _ hx))
      (fun x hx=>hGroup x (List.mem_cons_of_mem _ hx))
    refine ⟨RawHeader.costFrom (SampleAttemptDecode.fields q.1 q.2) 0+q.1+7+n+m,?_,?_⟩
    · have H:=hDec q hm
      rw [List.length_cons,Nat.succ_mul]
      omega
    · simpa [paramWire,boxLoop,List.flatMap_cons,List.append_assoc] using ticks_join (ticks_join h1 hZ) hRest
theorem boxLoop_eq {d:ℕ} (group:ℕ→(Fin d→ℕ)→List (List Bool)) (jobs:List (ℕ×(Fin d→ℕ))) (acc:List (List Bool)):
    boxLoop group jobs acc=(jobs.reverse.flatMap (fun q=>group q.1 q.2))++acc:=by
  induction jobs generalizing acc with
  | nil=>rfl
  | cons q jobs ih=>
    change boxLoop group jobs (group q.1 q.2++acc)=_
    rw [ih,List.reverse_cons,List.flatMap_append]
    simp [List.append_assoc]
theorem jobs_valid (d r:ℕ) (q:ℕ×(Fin d→ℕ)) (h:q∈SampleParameterOrder.jobs d r):
    q.1≤r ∧ ∀i,0<q.2 i∧q.2 i≤r:=by
  unfold SampleParameterOrder.jobs at h
  obtain ⟨v,hv,hq⟩:=List.mem_flatMap.mp h
  obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hq
  have H:=List.mem_range.mp hv
  refine ⟨by omega,?_⟩
  have hh:= (enumeratePi_mem (fun _:Fin d=>(List.range r).map (·+1)) b).mp hb
  intro i
  obtain ⟨x,hx,e⟩:=List.mem_map.mp (hh i)
  have hxr:=List.mem_range.mp hx
  change x+1=b i at e
  change 0<b i ∧ b i≤r
  omega
def decodeP (d P:ℕ):ℕ:=(d+1)*(4*(P+1)+4)+P+7
theorem decode_bound (d r P:ℕ) (hr:r≤P) (q:ℕ×(Fin d→ℕ)) (h:q∈SampleParameterOrder.jobs d r):
    RawHeader.costFrom (SampleAttemptDecode.fields q.1 q.2) 0+q.1+7≤decodeP d P:=by
  obtain ⟨hv,hb⟩:=jobs_valid d r q h
  have hf:∀i,(SampleAttemptDecode.fields q.1 q.2 i).length≤P+1:=by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [SampleAttemptDecode.fields];omega
    · simp [SampleAttemptDecode.fields];have H:=(hb j).2;omega
  have H:=GridSiteClock.map_sum_bound (List.ofFn (SampleAttemptDecode.fields q.1 q.2))
    (fun x:List Bool=>4*x.length+4) (4*(P+1)+4) (by
      intro x hx;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hx;have H:=hf i;omega)
  unfold RawHeader.costFrom RawHeader.pending decodeP
  simp only [List.drop_zero] 
  rw [List.length_ofFn] at H
  omega
end SharpSparseBases.Algorithm.Binary.SampleOuterLoop

module
public import SharpSparseBases.AlgorithmMachineDirectPivotHostReady
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectPivotHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm PivotAttemptCycle
variable {R r N:ℕ}

def sourceTable (T:TwoTable R r N):List Bool:=TwoTableRead.tableWire (TwoTableRead.sourceRows T)
def sourceReq (T:TwoTable R r N):List Bool:=Recount.recountWire
 (Recount.sourceRequests (GreedyBox.canonicalOrder twoOrder) (directIncidence T))
def afterReq (T:TwoTable R r N) (w:ℕ):Store:=
 Function.update (Function.update (ready (sourceTable T) R N r w) (.request DirectTableCell.target) [])
   (raw .incidence) (sourceReq T)

set_option maxHeartbeats 3000000 in
set_option linter.unusedSimpArgs false in
theorem request_project (T:TwoTable R r N) (w:ℕ):
 ∀j,ready (sourceTable T) R N r w (requestSlot j)=(DirectRequestLoop.input (sourceTable T) R r).stk j:=by
 intro j
 cases j with
 | row j=>cases j with
   | index=>rfl
   | packet k=>cases k <;> rfl
 | lookup j=>cases j <;> rfl
 | cell j=>cases j with
   | field k=>cases k with
     | rows=>simp [ready,marked,afterWeights,afterOneRev,afterWeight,afterSeed,afterResidual,afterTarget,afterTokens,requestSlot,reverseDst,forwardDst,copySlot,count,PivotTokenFields.owners,InitialMaskField.owners,dimensions,DirectRequestLoop.input,DirectRequestLoop.cfg,DirectTableCell.owners,raw,Function.update]
     | _=>rfl
   | _=>rfl
 | _=>rfl

theorem requestRun (T:TwoTable R r N) (w:ℕ):
 ∃n≤DirectRequestLoop.clock R r N (sourceTable T).length,
 Ticks (TM2.step machine) n (cfg (some (.request .nextTarget)) none (ready (sourceTable T) R N r w))
 (cfg (some (.params (.copy (LocalRouteCopy.firstPhase 2)))) none (afterReq T w)):=by
 obtain ⟨n,hn,h⟩:=DirectRequestLoop.encoded_source T
 obtain ⟨u,hu,p,f⟩:=childRun requestLayout Phase.request (fun _=>.params (.copy (LocalRouteCopy.firstPhase 2)))
  DirectRequestLoop.machine (fun _=>rfl) h (fun _=>rfl) (request_project T w)
 have he:u=afterReq T w:=by
   refine reconcile requestLayout.slot ?_ f ?_
   · intro j
     change u (requestSlot j)=afterReq T w (requestSlot j)
     have h1:∀k:DirectTableCell.Bank,k≠DirectTableCell.target→ requestSlot k≠.request DirectTableCell.target:=fun k hk H=>hk (request_inj H)
     have h2:∀k:DirectTableCell.Bank,k≠DirectTableCell.outputKey→ requestSlot k≠raw .incidence:=fun k hk H=>hk (request_inj H)
     by_cases h:j=DirectTableCell.target
     · subst j;exact p DirectTableCell.target
     by_cases h':j=DirectTableCell.outputKey
     · subst j;exact p DirectTableCell.outputKey
     unfold afterReq
     rw [Function.update_of_ne (h2 j h'),Function.update_of_ne (h1 j h),request_project]
     have H:=p j
     cases j with
     | row k=>cases k with
       | index=>exact H
       | packet a=>cases a <;> exact H
     | lookup k=>cases k <;> first | exact H | exact False.elim (h rfl)
     | cell k=>cases k with
       | field a=>cases a <;> exact H
       | out=>exact False.elim (h' rfl)
       | saved=>exact H
     | saved=>exact H
     | reversed=>exact H
   · intro j hj
     unfold afterReq
     rw [Function.update_of_ne (show j≠raw .incidence from hj DirectTableCell.outputKey),
       Function.update_of_ne (show j≠.request DirectTableCell.target from hj DirectTableCell.target)]
 rw [he] at hu
 exact ⟨n,hn,hu⟩

def paramClock (R N P:ℕ):ℕ:=
 PivotRawParams.copyPrice (rad R N)+1+(2*0+3)+(0+2)+1+
 (directJobs R).length*LengthOdometerLoop.stageClock 3 P+2

set_option linter.unusedSimpArgs false in
theorem paramsRun (s:Store) (R N P:ℕ) (hR:0<R) (hP:R≤P)
 (ha:∀j,s (paramsSlot j)=(PivotRawParams.input (rad R N) []).stk j):
 ∃n≤paramClock R N P,∃u,
 Ticks (TM2.step machine) n (cfg (some (.params (.copy (LocalRouteCopy.firstPhase 2)))) none s)
 (cfg (some (.cycle .next)) none u) ∧
 u stream=paramWire twoEquiv (directJobs R) ∧
 (∀i:Fin 2,u (cap i.castSucc)=List.replicate (rad R N i-1) false) ∧
 (∀j,(∀k,j≠paramsSlot k)→u j=s j):=by
 have transfer (n:ℕ) (hn:n≤paramClock R N P) (v:PivotRawParams.Bank 0→List Bool)
   (h:Ticks (TM2.step PivotRawParams.machine) n (PivotRawParams.input (rad R N) []) ⟨none,none,v⟩)
   (hp:v (PivotRawParams.outKey 0)=paramWire twoEquiv (directJobs R))
   (hc:∀i:Fin 2,v (.radix i)=List.replicate (rad R N i-1) false):
   ∃n≤paramClock R N P,∃u,Ticks (TM2.step machine) n
    (cfg (some (.params (.copy (LocalRouteCopy.firstPhase 2)))) none s) (cfg (some (.cycle .next)) none u) ∧
    u stream=paramWire twoEquiv (directJobs R) ∧
    (∀i:Fin 2,u (cap i.castSucc)=List.replicate (rad R N i-1) false) ∧
    (∀j,(∀k,j≠paramsSlot k)→u j=s j):=by
   obtain ⟨u,H,p,f⟩:=childRun paramsLayout Phase.params (fun _=>.cycle .next) PivotRawParams.machine (fun _=>rfl) h (fun _=>rfl) ha
   exact ⟨n,hn,u,H,(p (PivotRawParams.outKey 0)).trans hp,fun i=>(p (.radix i)).trans (hc i),f⟩
 by_cases hr:2≤R
 · have hr' :∀i,0<PivotParameterOrder.physicalRad twoB R (ResidualUnary.ones []) i:=by
      intro i;fin_cases i
      · change 0<R-1;omega
      · exact hR
      · change 0<1;decide
   have hU:∀i,PivotParameterOrder.physicalRad twoB R (ResidualUnary.ones []) i≤P:=by
      intro i;fin_cases i
      · change R-1≤P;omega
      · exact hP
      · change 1≤P;omega
   obtain ⟨n,hn,v,h,hp,hc,_⟩:=PivotRawParams.encoded_source twoEquiv R N P [] hr hr' hU
   rw [←rad_params] at h hc hn
   change n≤paramClock R N P at hn
   exact transfer n hn v h (by exact hp) hc
 · have h:R=1:=by omega
   subst R
   obtain ⟨v,hv,hq,hc,_⟩:=PivotRawParams.encoded_empty twoB N []
   rw [←rad_params] at hv hc
   apply transfer _ _ v hv _ hc
   · unfold paramClock;omega
   · rw [directParams_empty 1 (by decide)];exact hq

end SharpSparseBases.Algorithm.Binary.DirectPivotHost

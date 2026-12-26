module
public import SharpSparseBases.AlgorithmMachineSampleOuterLoop
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleOuterLoop
open Turing StackLinker CountedStackCompiler ConditionalTM2 SharpSparseBases.Algorithm
variable {d:ℕ} {X Q:Type} [DecidableEq X]
inductive MainPhase (d:ℕ) (Q:Type) | seed | run (p:Phase d Q) | done
instance :Inhabited (MainPhase d Q):=⟨.done⟩
abbrev MainCfg (d:ℕ) (X Q:Type):=TM2.Cfg (Alphabet d X) (MainPhase d Q) Reg
def main (child:Child d X Q) (start:Q) (queue:X):MainPhase d Q→TM2.Stmt (Alphabet d X) (MainPhase d Q) Reg
 | .seed=>.push (.group queue) (fun _=>false) (.goto fun _=>.run (.params (.count (.read false))))
 | .run p=>relocate (idLayout d X) MainPhase.run (fun _=>.done) (machine child start p)
 | .done=>.halt
def initialOwners (res:List Bool) (static:X→List Bool):Bank d X→List Bool
 | .params .res=>res | .group x=>static x | _=>[]
def input (res:List Bool) (static:X→List Bool):MainCfg d X Q:=⟨some .seed,none,initialOwners res static⟩
def inputBound (d P:ℕ):ℕ:= 4*(P+1)+SampleRawParams.copyPrice d P+d+3+
    (P+1)*P^d*LengthOdometerLoop.stageClock (d+1) (P+1)+4
theorem source_params (child:Child d X Q) (start:Q) (queue:X) (res:List Bool) (static:X→List Bool)
    (hr:0<ResidualUnary.ones res) (hBlank:static queue=[]):
    let r:=ResidualUnary.ones res
    let js:=SampleParameterOrder.jobs d r
    ∃n≤(2*res.length+3)+(r+2)+SampleRawParams.copyPrice d r+d+2+
      (r+1)*r^d*LengthOdometerLoop.stageClock (d+1) (r+1)+2,∃base,
      Ticks (TM2.step (main child start queue)) n (input res static)
        ⟨some (.run .next),none,state base (paramWire js) queue [false]⟩ ∧
      base (.params .res)=res ∧ base (.params .unary)=List.replicate r false ∧
      ∀x,x≠queue→base (.group x)=static x:=by
  intro r js
  let a:Bank d X→List Bool:=Function.update (initialOwners (d:=d) res static) (.group queue) [false]
  have hSeed:Ticks (TM2.step (main child start queue)) 1 (input res static)
    ⟨some (.run (.params (.count (.read false)))),none,a⟩:=by
    apply ticks_one
    simp [main,input,initialOwners,hBlank,a,TM2.step,TM2.stepAux]
  obtain ⟨n,hn,z,hParams,hOut,hRes,hUnary⟩:=SampleRawParams.encoded_source d res hr
  obtain ⟨b,hB,hBP,hBF⟩:=halt_to_next (paramLayout d X) Phase.params (fun _=>.next)
    SampleRawParams.machine (machine child start) (fun _=>rfl) hParams
    (b:=⟨some (.params (.count (.read false))),none,a⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id]
      cases k with
      | loop k=>cases k with | odo k=>rfl | emit k=>cases k <;> rfl
      | _=>rfl⟩
  have hb:b=state b (paramWire js) queue [false]:=by
    funext k
    cases k with
    | params k=>rfl
    | group x=>
      by_cases hx:x=queue
      · subst x
        have H:=hBF (.group queue) (by intro k e;cases k with
          | loop k=>cases k with | odo k=>cases e | emit k=>cases k <;> cases e
          | _=>cases e)
        exact H.trans (by simp [a,state])
      · simp [state,hx]
    | decode k=>
      cases k with
      | header k=>cases k with
        | stream=>have H:=congrFun hBP (SampleRawParams.outKey d);change List.map id _=_ at H;rw [List.map_id,hOut] at H;exact H
        | _=>exact (hBF _ (by intro k e;cases k with
          | loop k=>cases k with | odo k=>cases e | emit k=>cases k <;> cases e
          | _=>cases e)).trans rfl
      | level=>exact (hBF _ (by intro k e;cases k with
          | loop k=>cases k with | odo k=>cases e | emit k=>cases k <;> cases e
          | _=>cases e)).trans rfl
  obtain ⟨c,hC,hCR,_⟩:=relocate_run (idLayout d X) MainPhase.run (fun _=>.done)
    (machine child start) (main child start queue) (fun _=>rfl) hB
    (b:=⟨some (.run (.params (.count (.read false)))),none,a⟩)
    ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];rfl⟩
  have hc:c=(⟨some (.run .next),none,b⟩:MainCfg d X Q):=by
    rcases c with ⟨q,v,z⟩
    obtain ⟨hq,hv,hp⟩:=hCR
    change q=some (.run .next) at hq
    change v=none at hv
    have hz:z=b:=by funext k;have H:=congrFun hp k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    subst q;subst v;subst z;rfl
  rw [hc] at hC
  refine ⟨n+1,?_,b,?_,?_,?_,?_⟩
  · change n≤(2*res.length+3)+(r+2)+SampleRawParams.copyPrice d r+d+1+(r+1)*r^d*LengthOdometerLoop.stageClock (d+1) (r+1)+2 at hn;omega
  · have H:=ticks_join hSeed hC
    rw [←hb] 
    simpa [Nat.add_comm] using H
  · have H:=congrFun hBP .res;change List.map id _=_ at H;rw [List.map_id,hRes] at H;exact H
  · have H:=congrFun hBP .unary;change List.map id _=_ at H;rw [List.map_id,hUnary] at H;exact H
  · intro x hx
    rw [hBF _ (by intro k e;cases k with
      | loop k=>cases k with | odo k=>cases e | emit k=>cases k <;> cases e
      | _=>cases e)]
    change Function.update (initialOwners res static) (.group queue) [false] (.group x)=_
    rw [Function.update_of_ne (by intro e;exact hx (Bank.group.inj e))]
    rfl
end SharpSparseBases.Algorithm.Binary.SampleOuterLoop

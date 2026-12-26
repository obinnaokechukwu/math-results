module
public import SharpSparseBases.AlgorithmMachineSampleParameterOrder
public import SharpSparseBases.AlgorithmMachineResidualUnary
public import SharpSparseBases.AlgorithmMachineUnaryFalseMove
import Mathlib.Tactic
/-! Actual weighted sample parameter stream from the live residual mask.
The count is acquired by the preserving physical popcount, converted to
false unary, copied to all high digits, then the d middle digit caps
are shortened once. The leading level cap remains r. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleRawParams
open Turing StackLinker CountedStackCompiler ConditionalTM2 LocalOdometer
variable {d:ℕ}
inductive Bank (d:ℕ) | res | count (k:MaskCount.Bank) | unary | work | loop (k:LengthOdometerLoop.Bank (d+1))
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (d:ℕ) (_:Bank d):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase (d:ℕ) | count (p:MaskCount.Phase) | conv (p:UnaryFalseMove.Phase)
 | copy (p:LocalRouteCopy.Phase (d+1)) | trim (i:Fin d) | sentinel | run (p:LengthOdometerLoop.Phase (d+1)) | done
deriving DecidableEq,Repr
instance :Inhabited (Phase d):=⟨.done⟩
abbrev Cfg (d:ℕ):=TM2.Cfg (Alphabet d) (Phase d) Reg
abbrev Stmt (d:ℕ):=TM2.Stmt (Alphabet d) (Phase d) Reg
def hi (i:Fin (d+1)):Bank d:=.loop (.odo (.hi i))
def outKey (d:ℕ):Bank d:=.loop (.emit .out)
def countSlot:MaskCount.Bank→Bank d
 | .mask=>.res | k=>.count k
def countLayout (d:ℕ):Layout MaskCount.Alphabet (Alphabet d):=
 ⟨⟨countSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def convSlot:UnaryFalseMove.Bank→Bank d
 | .source=>.count .count | .out=>.unary
def convLayout (d:ℕ):Layout UnaryFalseMove.Alphabet (Alphabet d):=
 ⟨⟨convSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def copySlot:LocalRouteCopy.Bank 1 (d+1)→Bank d
 | .source _=>.unary | .dest i=>hi i | .work=>.work
def copyLayout (d:ℕ):Layout (LocalRouteCopy.Alphabet (S:=1) (D:=d+1)) (Alphabet d):=
 ⟨⟨copySlot,by intro a b e;cases a <;> cases b <;> simp_all [copySlot,hi];exact Subsingleton.elim _ _⟩,fun _=>Equiv.refl Bool⟩
def loopLayout (d:ℕ):Layout (LengthOdometerLoop.Alphabet (K:=d+1)) (Alphabet d):=
 ⟨⟨Bank.loop,fun _ _ e=>Bank.loop.inj e⟩,fun _=>Equiv.refl Bool⟩
def trimAt (d n:ℕ):Phase d:=if h:n<d then .trim ⟨n,h⟩ else .sentinel
def machine:Phase d→Stmt d
 | .count p=>relocate (countLayout d) Phase.count (fun _=>.conv .next) (ResidualUnary.machine p)
 | .conv p=>relocate (convLayout d) Phase.conv (fun _=>.copy (LocalRouteCopy.firstPhase (d+1))) (UnaryFalseMove.machine p)
 | .copy p=>relocate (copyLayout d) Phase.copy (fun _=>trimAt d 0) (LocalRouteCopy.machine (fun _=>0) p)
 | .trim i=>.pop (hi i.castSucc) (fun _ b=>b) (.load (fun _=>none) (.goto fun _=>trimAt d (i.val+1)))
 | .sentinel=>.push (outKey d) (fun _=>false) (.goto fun _=>.run (.emit (LengthTupleEncode.start (d+1))))
 | .run p=>relocate (loopLayout d) Phase.run (fun _=>.done) (LengthOdometerLoop.machine p)
 | .done=>.load (fun _=>none) .halt
def owners (res:List Bool):Bank d→List Bool
 | .res=>res | _=>[]
def input (res:List Bool):Cfg d:=⟨some (.count (.read false)),none,owners res⟩
theorem stack_calls (q:Phase d):stackCalls (machine q)≤3:=by
 cases q with
 | count q=>rw [machine,relocate_calls];exact ResidualUnary.stack_calls q
 | conv q=>rw [machine,relocate_calls];exact (UnaryFalseMove.stack_calls q).trans (by decide)
 | copy q=>rw [machine,relocate_calls];exact LocalRouteCopy.stack_calls _ q
 | run q=>rw [machine,relocate_calls];exact LengthOdometerLoop.stack_calls q
 | _=>simp [machine,stackCalls]
def trimmed (s:Bank d→List Bool) (r n:ℕ):Bank d→List Bool
 | .loop (.odo (.hi i))=>if i.val<n then List.replicate (r-1) false else s (hi i)
 | k=>s k
theorem trim_run (s:Bank d→List Bool) (r:ℕ) (hr:0<r) (h:∀i,s (hi i)=List.replicate r false)
    (n:ℕ) (hn:n≤d):
    Ticks (TM2.step machine) (d-n) (⟨some (trimAt d n),none,trimmed s r n⟩:Cfg d)
      ⟨some .sentinel,none,trimmed s r d⟩:=by
  by_cases hlt:n<d
  · let i:Fin d:=⟨n,hlt⟩
    have hs:trimmed s r n (hi i.castSucc)=false::List.replicate (r-1) false:=by
      change (if n<n then List.replicate (r-1) false else s (hi i.castSucc))=_
      rw [ite_eq_right (Nat.lt_irrefl _),h i.castSucc,←List.replicate_succ,Nat.sub_add_cancel hr]
    have hStep:TM2.step machine (⟨some (trimAt d n),none,trimmed s r n⟩:Cfg d)=
      some ⟨some (trimAt d (n+1)),none,trimmed s r (n+1)⟩:=by
      rw [show trimAt d n=.trim i from dite_eq_left hlt]
      simp [machine,TM2.step,TM2.stepAux,i]
      funext k
      cases k with
      | loop k=>cases k with
        | odo k=>cases k with
          | hi j=>
            by_cases he:j=i.castSucc
            · subst j
              simp [trimmed,hi,i]
              change (s (hi i.castSucc)).tail=_
              rw [h i.castSucc]
              simp
            · have hev:j.val≠n:=fun e=>he (Fin.ext e)
              have HH:(j.val<n+1)=(j.val<n):=propext (by omega)
              rw [Function.update_of_ne (by intro e;apply he;exact LocalOdometer.Bank.hi.inj (LengthOdometerLoop.Bank.odo.inj (Bank.loop.inj e)))]
              simp [trimmed,hi,HH]
          | lo j=>rfl
        | emit k=>rfl
      | _=>rfl
    have H:=trim_run s r hr h (n+1) (by omega)
    convert ticks_join (ticks_one hStep) H using 1 ; omega
  · have he:n=d:=by omega
    subst n
    simpa [trimAt] using (Ticks.nil (⟨some .sentinel,none,trimmed s r d⟩:Cfg d))
termination_by d-n
decreasing_by omega
def copyPrice (d r:ℕ):ℕ:=LocalRouteCopy.priceFrom (fun _:Fin (d+1)=> (0:Fin 1)) 0 (fun _=>List.replicate r false)
theorem encoded_source (d:ℕ) (res:List Bool) (hr:0<ResidualUnary.ones res):
    let r:=ResidualUnary.ones res
    let js:=SampleParameterOrder.jobs d r
    ∃n≤(2*res.length+3)+(r+2)+copyPrice d r+d+1+
      (r+1)*r^d*LengthOdometerLoop.stageClock (d+1) (r+1)+2,∃z,
      Ticks (TM2.step machine) n (input (d:=d) res) ⟨none,none,z⟩ ∧
      z (outKey d)=((js.flatMap fun q=>PivotParameterOrder.keyRecord (SampleParameterOrder.key q))++[false]) ∧
      z .res=res ∧ z .unary=List.replicate r false:=by
  intro r js
  obtain ⟨a,hA,hAP,hAF⟩:=halt_to_next (countLayout d) Phase.count (fun _=>.conv .next)
    ResidualUnary.machine machine (fun _=>rfl) (ResidualUnary.encoded_count res) (b:=input res)
    ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl⟩
  have hRes:a .res=res:=by
    have H:=congrFun hAP .mask;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have hCount:a (.count .count)=List.replicate r true:=by
    have H:=congrFun hAP .count;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  obtain ⟨b,hB,hBP,hBF⟩:=halt_to_next (convLayout d) Phase.conv (fun _=>.copy (LocalRouteCopy.firstPhase (d+1)))
    UnaryFalseMove.machine machine (fun _=>rfl) (UnaryFalseMove.encoded (List.replicate r true) [] none)
    (b:=⟨some (.conv .next),none,a⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];cases k with
      | source=>exact hCount
      | out=>exact hAF _ (by intro k e;cases k <;> cases e)⟩
  have hb:b .unary=List.replicate r false:=by
    have H:=congrFun hBP .out;change List.map id _=_ at H;rw [List.map_id,List.length_replicate,List.append_nil] at H;exact H
  have hCopy:=LocalRouteCopy.encoded_from (fun _:Fin (d+1)=>(0:Fin 1)) 0 (fun _=>List.replicate r false) (fun _=>[]) none
  simp only [Fin.val_zero,Nat.zero_le,ite_true,List.append_nil] at hCopy
  obtain ⟨s,hS,hSP,hSF⟩:=halt_to_next (copyLayout d) Phase.copy (fun _=>trimAt d 0)
    (LocalRouteCopy.machine (fun _=>0)) machine (fun _=>rfl) hCopy
    (b:=⟨some (.copy (LocalRouteCopy.firstPhase (d+1))),none,b⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id]
      cases k with
      | source i=>exact hb
      | _=>
        exact (hBF _ (by intro k e;cases k <;> cases e)).trans
          (hAF _ (by intro k e;cases k <;> cases e))⟩
  have hHi:∀i,s (hi i)=List.replicate r false:=by
    intro i;have H:=congrFun hSP (.dest i);change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have hLo:∀i,s (.loop (.odo (.lo i)))=[]:=fun i=>
    (hSF _ (by intro k e;cases k <;> cases e)).trans
      ((hBF _ (by intro k e;cases k <;> cases e)).trans (hAF _ (by intro k e;cases k <;> cases e)))
  have hEmit:∀i,s (.loop (.emit i))=[]:=fun i=>
    (hSF _ (by intro k e;cases k <;> cases e)).trans
      ((hBF _ (by intro k e;cases k <;> cases e)).trans (hAF _ (by intro k e;cases k <;> cases e)))
  have hsRes:s .res=res:=(hSF _ (by intro k e;cases k <;> cases e)).trans
    ((hBF _ (by intro k e;cases k <;> cases e)).trans hRes)
  have hsUnary:s .unary=List.replicate r false:=by
    have H:=congrFun hSP (.source 0);change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have hEq:trimmed s r 0=s:=by
    funext k;cases k with
    | loop k=>cases k with | odo k=>cases k <;> simp [trimmed,hi] | emit k=>rfl
    | _=>rfl
  have hTrim:=trim_run s r hr hHi 0 (Nat.zero_le _)
  rw [hEq,Nat.sub_zero] at hTrim
  let v:=trimmed s r d
  let x:=Function.update v (outKey d) [false]
  have hvout:v (outKey d)=[]:=hEmit .out
  have hPush:Ticks (TM2.step machine) 1 (⟨some .sentinel,none,v⟩:Cfg d)
      ⟨some (.run (.emit (LengthTupleEncode.start (d+1)))),none,x⟩:=by
    apply ticks_one
    simp [machine,TM2.step,TM2.stepAux,x,hvout]
  have hProj:project (loopLayout d) x=(LengthOdometerLoop.cfg
    (some (.emit (LengthTupleEncode.start (d+1)))) none (initialState (SampleParameterOrder.dimensions d r)) [false]).stk:=by
    funext k;change List.map id _=_;rw [List.map_id]
    cases k with
    | odo k=>cases k with
      | lo i=>
        change Function.update v (outKey d) [false] (.loop (.odo (.lo i)))=[]
        rw [Function.update_of_ne (by intro e;cases e)]
        exact hLo i
      | hi i=>
        change Function.update v (outKey d) [false] (hi i)=List.replicate (SampleParameterOrder.dimensions d r i-1) false
        rw [Function.update_of_ne (by intro e;cases e),SampleParameterOrder.dimensions_high]
        refine Fin.lastCases ?_ (fun j=>?_) i
        · simp [v,trimmed,hi]
          exact hHi _
        · simp [v,trimmed,hi,j.isLt,Fin.castSucc_ne_last]
    | emit k=>
      by_cases hk:k=.out
      · subst k;exact Function.update_self ..
      · have he:(LengthOdometerLoop.cfg (some (.emit (LengthTupleEncode.start (d+1)))) none
            (initialState (SampleParameterOrder.dimensions d r)) [false]).stk (.emit k)=[]:=by
          cases k <;> simp_all [LengthOdometerLoop.cfg,LengthOdometerLoop.owners]
        rw [he]
        change Function.update v (outKey d) [false] (.loop (.emit k))=[]
        rw [Function.update_of_ne (by intro e;exact hk (LengthOdometerLoop.Bank.emit.inj (Bank.loop.inj e)))]
        exact hEmit k
  obtain ⟨n,hn,hLoop⟩:=SampleParameterOrder.encoded_source d r hr
  obtain ⟨z,hZ,hZP,hZF⟩:=halt_to_next (loopLayout d) Phase.run (fun _=>.done)
    LengthOdometerLoop.machine machine (fun _=>rfl) hLoop
    (b:=⟨some (.run (.emit (LengthTupleEncode.start (d+1)))),none,x⟩) ⟨rfl,rfl,hProj⟩
  have hStop:Ticks (TM2.step machine) 1 (⟨some .done,some true,z⟩:Cfg d) ⟨none,none,z⟩:=ticks_one rfl
  refine ⟨_,?_,z,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hA hB) hS) hTrim) hPush) hZ) hStop,?_,?_,?_⟩
  · simp only [List.length_replicate] at *
    unfold copyPrice
    change n≤(r+1)*r^d*LengthOdometerLoop.stageClock (d+1) (r+1)+1 at hn
    omega
  · have H:=congrFun hZP (.emit .out);change List.map id _=_ at H;rw [List.map_id] at H;exact H
  · rw [hZF _ (by intro k e;cases e)]
    change Function.update v (outKey d) [false] .res=_
    rw [Function.update_of_ne (by intro e;cases e)]
    exact hsRes
  · rw [hZF _ (by intro k e;cases e)]
    change Function.update v (outKey d) [false] .unary=_
    rw [Function.update_of_ne (by intro e;cases e)]
    exact hsUnary
end SharpSparseBases.Algorithm.Binary.SampleRawParams

module
public import SharpSparseBases.AlgorithmMachinePivotAttemptSource
public import SharpSparseBases.AlgorithmMachineResidualUnary
public import SharpSparseBases.AlgorithmMachineUnaryFalseMove
import Mathlib.Tactic
/-! Physical parameter odometer provisioning from retained raw radix tails
and the live residual mask. The two row caps are paid copies; the first
is then decremented once. The level cap is counted from the actual mask,
not supplied as a separate parameter. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRawParams
open SharpSparseBases.Algorithm Turing StackLinker CountedStackCompiler ConditionalTM2 LocalOdometer
variable {d:ℕ}
inductive Bank (d:ℕ) | radix (i:Fin (d+2)) | residual | count (k:MaskCount.Bank)
  | loop (k:LengthOdometerLoop.Bank (d+3)) | work
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (d:ℕ) (_:Bank d):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase (d:ℕ) | copy (p:LocalRouteCopy.Phase (d+2)) | trim | count (p:MaskCount.Phase)
  | convert (p:UnaryFalseMove.Phase) | sentinel | run (p:LengthOdometerLoop.Phase (d+3))
  | empty | done
deriving DecidableEq,Repr
instance : Inhabited (Phase d):=⟨.done⟩
abbrev Cfg (d:ℕ):=TM2.Cfg (Alphabet d) (Phase d) Reg
abbrev Stmt (d:ℕ):=TM2.Stmt (Alphabet d) (Phase d) Reg
def route (i:Fin (d+2)):Fin (d+2):=
  if h:i.val<2 then 0 else ⟨d+2-i.val,by omega⟩
def hi (i:Fin (d+3)):Bank d:=.loop (.odo (.hi i))
def outKey (d:ℕ):Bank d:=.loop (.emit .out)
def copySlot:LocalRouteCopy.Bank (d+2) (d+2)→Bank d
 | .source i=>.radix i | .dest i=>hi i.castSucc | .work=>.work
def copyLayout (d:ℕ):Layout (LocalRouteCopy.Alphabet (S:=d+2) (D:=d+2)) (Alphabet d):=
 ⟨⟨copySlot,by intro a b e;cases a <;> cases b <;> simp_all [copySlot,hi]⟩,fun _=>Equiv.refl Bool⟩
def countSlot:MaskCount.Bank→Bank d
 | .mask=>.residual | k=>.count k
def countLayout (d:ℕ):Layout MaskCount.Alphabet (Alphabet d):=
 ⟨⟨countSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def convertSlot:UnaryFalseMove.Bank→Bank d
 | .source=>.count .count | .out=>hi (Fin.last (d+2))
def convertLayout (d:ℕ):Layout UnaryFalseMove.Alphabet (Alphabet d):=
 ⟨⟨convertSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def loopLayout (d:ℕ):Layout (LengthOdometerLoop.Alphabet (K:=d+3)) (Alphabet d):=
 ⟨⟨Bank.loop,fun _ _ e=>Bank.loop.inj e⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase d→Stmt d
 | .copy q=>relocate (copyLayout d) Phase.copy (fun _=>.trim) (LocalRouteCopy.machine route q)
 | .trim=>.pop (hi 0) (fun _ b=>b) (.branch Option.isSome
     (.load (fun _=>none) (.goto fun _=>.count (.read false))) (.goto fun _=>.empty))
 | .count q=>relocate (countLayout d) Phase.count (fun _=>.convert .next) (ResidualUnary.machine q)
 | .convert q=>relocate (convertLayout d) Phase.convert (fun _=>.sentinel) (UnaryFalseMove.machine q)
 | .sentinel=>.push (outKey d) (fun _=>false) (.goto fun _=>.run (.emit (LengthTupleEncode.start (d+3))))
 | .run q=>relocate (loopLayout d) Phase.run (fun _=>.done) (LengthOdometerLoop.machine q)
 | .empty=>.push (outKey d) (fun _=>false) (.goto fun _=>.done)
 | .done=>.load (fun _=>none) .halt
def owners (rad:Fin (d+2)→ℕ) (res:List Bool):Bank d→List Bool
 | .radix i=>List.replicate (rad i-1) false | .residual=>res | _=>[]
def input (rad:Fin (d+2)→ℕ) (res:List Bool):Cfg d:=
 ⟨some (.copy (LocalRouteCopy.firstPhase (d+2))),none,owners rad res⟩
theorem stack_calls (q:Phase d):stackCalls (machine q)≤3:=by
 cases q with
 | copy q=>rw [machine,relocate_calls];exact LocalRouteCopy.stack_calls _ q
 | count q=>rw [machine,relocate_calls];exact ResidualUnary.stack_calls q
 | convert q=>rw [machine,relocate_calls];exact (UnaryFalseMove.stack_calls q).trans (by decide)
 | run q=>rw [machine,relocate_calls];exact LengthOdometerLoop.stack_calls q
 | _=>simp [machine,stackCalls]
def copyPrice (rad:Fin (d+2)→ℕ):ℕ:=
 LocalRouteCopy.priceFrom route 0 (fun i=>List.replicate (rad i-1) false)
theorem copy_done (rad:Fin (d+2)→ℕ) (res:List Bool):
 ∃ s,Ticks (TM2.step machine) (copyPrice rad) (input rad res) ⟨some .trim,none,s⟩ ∧
 (∀ i:Fin (d+2),s (hi i.castSucc)=List.replicate (rad (route i)-1) false) ∧
 (∀j,(∀k,j≠(copyLayout d).slot k)→s j=owners rad res j) ∧
 (∀i,s (.radix i)=List.replicate (rad i-1) false) ∧ s .work=[]:=by
 let src:=fun i:Fin (d+2)=>List.replicate (rad i-1) false
 have H:=LocalRouteCopy.encoded_from route (0:Fin (d+2)) src (fun _=>[]) none
 simp only [Fin.val_zero,Nat.zero_le,ite_true,List.append_nil] at H
 obtain ⟨s,hS,hP,hF⟩:=halt_to_next (copyLayout d) Phase.copy (fun _=>.trim)
   (LocalRouteCopy.machine route) machine (fun _=>rfl) H (b:=input rad res)
   ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl⟩
 refine ⟨s,hS,?_,hF,?_,?_⟩
 · intro i;have H:=congrFun hP (.dest i);change List.map id _=_ at H;rw [List.map_id] at H;exact H
 · intro i;have H:=congrFun hP (.source i);change List.map id _=_ at H;rw [List.map_id] at H;exact H
 · have H:=congrFun hP .work;change List.map id _=_ at H;rw [List.map_id] at H;exact H
def forwardRad (b:Fin d→ℕ) (R N:ℕ):Fin (d+2)→ℕ:=Fin.cons R (Fin.snoc b N)
theorem zero_route : route (0:Fin (d+2))=0:=by simp [route]
theorem route_positive (b:Fin d→ℕ) (R N r:ℕ) (i:Fin (d+2)) (hn:i≠0):
    forwardRad b R N (route i)=PivotParameterOrder.physicalRad b R r i.castSucc:=by
  have hp:0 < i.val:=by
    exact Nat.pos_of_ne_zero (fun h=>hn (Fin.ext (by simpa using h)))
  by_cases hi:i.val=1
  · have h1:i=(1:Fin (d+2)):=Fin.ext hi
    subst i
    have e:((1:Fin (d+2)).castSucc:Fin (d+3)).rev=(Fin.last d).castSucc.succ:=by
      apply Fin.ext;simp [Fin.val_rev]
    rw [PivotParameterOrder.physicalRad,e]
    simp [route,forwardRad,PivotParameterOrder.logicalRad]
  · let j:Fin d:=⟨d+1-i.val,by omega⟩
    have e:i.castSucc.rev=j.castSucc.castSucc.succ:=by
      apply Fin.ext;simp [j,Fin.val_rev];omega
    have hr:route i=j.castSucc.succ:=by
      apply Fin.ext
      unfold route
      rw [dite_eq_right (by omega)]
      simp [j];omega
    rw [hr]
    rw [PivotParameterOrder.physicalRad,e]
    simp [forwardRad,PivotParameterOrder.logicalRad]
theorem physical_zero (b:Fin d→ℕ) (R r:ℕ):
    PivotParameterOrder.physicalRad b R r 0=R-1:=by
  simp [PivotParameterOrder.physicalRad,PivotParameterOrder.logicalRad,Fin.rev_zero]
theorem physical_last (b:Fin d→ℕ) (R r:ℕ):
    PivotParameterOrder.physicalRad b R r (Fin.last (d+2))=r+1:=by
  simp [PivotParameterOrder.physicalRad,PivotParameterOrder.logicalRad]
theorem trim_step (s:Bank d→List Bool) (xs:List Bool) (h:s (hi 0)=false::xs):
    Ticks (TM2.step machine) 1 (⟨some .trim,none,s⟩:Cfg d)
      ⟨some (.count (.read false)),none,Function.update s (hi 0) xs⟩:=by
  apply ticks_one
  simp [machine,TM2.step,TM2.stepAux,h]
theorem trim_empty (s:Bank d→List Bool) (h:s (hi 0)=[]):
    Ticks (TM2.step machine) 1 (⟨some .trim,none,s⟩:Cfg d) ⟨some .empty,none,s⟩:=by
  apply ticks_one
  simp [machine,TM2.step,TM2.stepAux,h]
theorem copy_other (rad:Fin (d+2)→ℕ) (res:List Bool) (s:Bank d→List Bool)
    (h:∀j,(∀k,j≠(copyLayout d).slot k)→s j=owners rad res j):
    s .residual=res ∧ (∀k,s (.count k)=[]) ∧
    (∀i,s (.loop (.odo (.lo i)))=[]) ∧ s (hi (Fin.last (d+2)))=[] ∧
    (∀k,s (.loop (.emit k))=[]):=by
  refine ⟨h _ (by intro k e;cases k <;> cases e),
    fun _=>h _ (by intro k e;cases k <;> cases e),
    fun _=>h _ (by intro k e;cases k <;> cases e),?_,
    fun _=>h _ (by intro k e;cases k <;> cases e)⟩
  apply h
  intro k e
  cases k with
  | dest i=>
    have H:=LocalOdometer.Bank.hi.inj (LengthOdometerLoop.Bank.odo.inj (Bank.loop.inj e))
    exact Fin.castSucc_ne_last i H.symm
  | _=>cases e

theorem encoded_source {Z:Fin d→Type} {b:Fin d→ℕ} (rz:∀i,Z i≃Fin (b i))
    (R N U:ℕ) (res:List Bool) (hR:2≤R)
    (hr:∀i,0<PivotParameterOrder.physicalRad b R (ResidualUnary.ones res) i)
    (hU:∀i,PivotParameterOrder.physicalRad b R (ResidualUnary.ones res) i≤U):
    let rad:=forwardRad b R N
    let jobs:=PivotParameterOrder.attempts R (ResidualUnary.ones res) (fun i=>List.ofFn (rz i).symm)
    ∃t≤copyPrice rad+1+(2*res.length+3)+(ResidualUnary.ones res+2)+1+
          jobs.length*LengthOdometerLoop.stageClock (d+3) U+2,∃s,
      Ticks (TM2.step machine) t (input rad res) ⟨none,none,s⟩ ∧
      s (outKey d)=jobs.flatMap (fun q=>PivotParameterOrder.keyRecord (PivotParameterOrder.attemptKey rz q))++[false] ∧
      (∀i,s (.radix i)=List.replicate (rad i-1) false) ∧ s .residual=res:=by
  intro rad jobs
  obtain ⟨s,hCopy,hHi,hF,hRad,hWork⟩:=copy_done rad res
  obtain ⟨hRes,hCount,hLo,hLast,hEmit⟩:=copy_other rad res s hF
  have hx:s (hi 0)=false::List.replicate (R-2) false:=by
    have H:=hHi (0:Fin (d+2))
    change s (hi (0:Fin (d+3)))=_ at H
    rw [zero_route] at H
    change s (hi 0)=List.replicate (R-1) false at H
    rw [H,show R-1=R-2+1 by omega,List.replicate_succ]
  let a:=Function.update s (hi 0) (List.replicate (R-2) false)
  have hTrim:=trim_step s _ hx
  have hA (k:Bank d) (hk:k≠hi 0):a k=s k:=Function.update_of_ne hk _ _
  obtain ⟨c,hC,hCP,hCF⟩:=halt_to_next (countLayout d) Phase.count (fun _=>.convert .next)
    ResidualUnary.machine machine (fun _=>rfl) (ResidualUnary.encoded_count res)
    (b:=⟨some (.count (.read false)),none,a⟩)
    ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> first
      | exact (hA _ (by intro e;cases e)).trans hRes
      | exact (hA _ (by intro e;cases e)).trans (hCount _)⟩
  have hCr:c .residual=res:=by
    have H:=congrFun hCP .mask;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have hCc:c (.count .count)=List.replicate (ResidualUnary.ones res) true:=by
    have H:=congrFun hCP .count;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have hStatic (k:Bank d) (hk:∀j,k≠(countLayout d).slot j):c k=a k:=hCF k hk
  have hCL:c (hi (Fin.last (d+2)))=[]:=
    (hStatic _ (by intro k e;cases k <;> cases e)).trans
      ((hA _ (by intro e;have H:=LocalOdometer.Bank.hi.inj (LengthOdometerLoop.Bank.odo.inj (Bank.loop.inj e));simp at H)).trans hLast)
  obtain ⟨v,hV,hVP,hVF⟩:=halt_to_next (convertLayout d) Phase.convert (fun _=>.sentinel)
    UnaryFalseMove.machine machine (fun _=>rfl) (UnaryFalseMove.encoded (List.replicate (ResidualUnary.ones res) true) [] none)
    (b:=⟨some (.convert .next),none,c⟩)
    ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];cases k <;> first | exact hCc | exact hCL⟩
  have hVL:v (hi (Fin.last (d+2)))=List.replicate (ResidualUnary.ones res) false:=by
    have H:=congrFun hVP .out;change List.map id _=_ at H;rw [List.map_id,List.length_replicate,List.append_nil] at H;exact H
  have hVout (k:LengthTupleEncode.Bank (d+3)):v (.loop (.emit k))=[]:=
    (hVF _ (by intro j e;cases j <;> cases e)).trans
      ((hCF _ (by intro j e;cases j <;> cases e)).trans ((hA _ (by intro e;cases e)).trans (hEmit k)))
  let x:=Function.update v (outKey d) [false]
  have hPush:Ticks (TM2.step machine) 1 (⟨some .sentinel,none,v⟩:Cfg d)
    ⟨some (.run (.emit (LengthTupleEncode.start (d+3)))),none,x⟩:=by
    apply ticks_one
    simp [machine,TM2.step,TM2.stepAux,hVout,x,outKey]
  let dims:=PivotParameterOrder.physicalRad b R (ResidualUnary.ones res)
  have hLoopProj:project (loopLayout d) x=(LengthOdometerLoop.cfg
      (some (.emit (LengthTupleEncode.start (d+3)))) none (initialState dims) [false]).stk:=by
    funext k
    change List.map id _=_
    rw [List.map_id]
    cases k with
    | odo k=>
      cases k with
      | lo i=>
        change x (.loop (.odo (.lo i)))=[]
        rw [show x (.loop (.odo (.lo i)))=v (.loop (.odo (.lo i))) from Function.update_of_ne (by intro e;cases e) _ _]
        exact (hVF _ (by intro k e;cases k <;> cases e)).trans
          ((hCF _ (by intro k e;cases k <;> cases e)).trans ((hA _ (by intro e;cases e)).trans (hLo i)))
      | hi i=>
        change x (hi i)=List.replicate (dims i-1) false
        rw [show x (hi i)=v (hi i) from Function.update_of_ne (by intro e;cases e) _ _]
        refine Fin.lastCases ?_ (fun j=>?_) i
        · rw [hVL,show dims (Fin.last (d+2))=ResidualUnary.ones res+1 from physical_last b R _,Nat.add_sub_cancel]
        · have hne:hi j.castSucc≠hi (Fin.last (d+2)):=by
            intro e
            exact Fin.castSucc_ne_last j (LocalOdometer.Bank.hi.inj (LengthOdometerLoop.Bank.odo.inj (Bank.loop.inj e)))
          rw [hVF _ (by intro k e;cases k <;> first | cases e | exact hne e)]
          change c (hi j.castSucc)=_
          rw [hCF _ (by intro k e;cases k <;> cases e)]
          change a (hi j.castSucc)=_
          by_cases hj:j=0
          · subst j
            change a (hi 0)=_
            rw [show a (hi 0)=List.replicate (R-2) false from Function.update_self ..]
            change List.replicate (R-2) false=List.replicate (dims 0-1) false
            rw [show dims 0=R-1 from physical_zero b R _]
            congr 1
          · have hk:hi j.castSucc≠hi (0:Fin (d+3)):=by
              intro e;apply hj;apply Fin.ext
              have H:j.castSucc=(0:Fin (d+3)):=LocalOdometer.Bank.hi.inj (LengthOdometerLoop.Bank.odo.inj (Bank.loop.inj e))
              exact congrArg (fun k:Fin (d+3)=>k.val) H
            rw [hA _ hk,hHi j]
            change List.replicate (forwardRad b R N (route j)-1) false=List.replicate (PivotParameterOrder.physicalRad b R (ResidualUnary.ones res) j.castSucc-1) false
            rw [route_positive b R N _ j hj]
    | emit k=>
      change x (.loop (.emit k))=_
      by_cases hk:k=.out
      · subst k
        exact Function.update_self ..
      · have he:(LengthOdometerLoop.cfg
            (some (.emit (LengthTupleEncode.start (d+3)))) none (initialState dims) [false]).stk (.emit k)=[]:=by
          cases k <;> simp_all [LengthOdometerLoop.cfg,LengthOdometerLoop.owners]
        rw [he]
        change Function.update v (outKey d) [false] (.loop (.emit k))=[]
        rw [Function.update_of_ne (by intro e;exact hk (LengthOdometerLoop.Bank.emit.inj (Bank.loop.inj e)))]
        exact hVout k
  obtain ⟨n,hn,hLoop⟩:=PivotParameterOrder.encoded_attempts rz R (ResidualUnary.ones res) U hr hU
  obtain ⟨z,hZ,hZP,hZF⟩:=halt_to_next (loopLayout d) Phase.run (fun _=>.done)
    LengthOdometerLoop.machine machine (fun _=>rfl) hLoop
    (b:=⟨some (.run (.emit (LengthTupleEncode.start (d+3)))),none,x⟩) ⟨rfl,rfl,hLoopProj⟩
  have hStop:Ticks (TM2.step machine) 1 (⟨some .done,some true,z⟩:Cfg d) ⟨none,none,z⟩:=ticks_one rfl
  refine ⟨_,?_,z,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hCopy hTrim) hC) hV) hPush) hZ) hStop,?_,?_,?_⟩
  · simp only [List.length_replicate] at *
    change n≤jobs.length*LengthOdometerLoop.stageClock (d+3) U+1 at hn
    omega
  · have H:=congrFun hZP (.emit .out);change List.map id _=_ at H;rw [List.map_id] at H;exact H
  · intro i
    rw [hZF _ (by intro k e;cases e)]
    change Function.update v (outKey d) [false] (.radix i)=_
    rw [Function.update_of_ne (by intro e;cases e),hVF _ (by intro k e;cases k <;> cases e)]
    change c (.radix i)=_
    rw [hCF _ (by intro k e;cases k <;> cases e)]
    change a (.radix i)=_
    rw [hA _ (by intro e;cases e)]
    exact hRad i
  · rw [hZF _ (by intro k e;cases e)]
    change Function.update v (outKey d) [false] .residual=_
    rw [Function.update_of_ne (by intro e;cases e),hVF _ (by intro k e;cases k <;> cases e)]
    exact hCr
theorem encoded_empty (b:Fin d→ℕ) (N:ℕ) (res:List Bool):
    let rad:=forwardRad b 1 N
    ∃s,Ticks (TM2.step machine) (copyPrice rad+3) (input rad res) ⟨none,none,s⟩ ∧
      s (outKey d)=[false] ∧ (∀i,s (.radix i)=List.replicate (rad i-1) false) ∧ s .residual=res:=by
  intro rad
  obtain ⟨s,hCopy,hHi,hF,hRad,_⟩:=copy_done rad res
  obtain ⟨hRes,_,_,_,hEmit⟩:=copy_other rad res s hF
  have hx:s (hi 0)=[]:=by
    have H:=hHi (0:Fin (d+2))
    rw [zero_route] at H
    exact H
  have hTrim:=trim_empty s hx
  let a:=Function.update s (outKey d) [false]
  have hPush:Ticks (TM2.step machine) 1 (⟨some .empty,none,s⟩:Cfg d) ⟨some .done,none,a⟩:=by
    apply ticks_one
    simp [machine,TM2.step,TM2.stepAux,a,outKey,hEmit]
  have hStop:Ticks (TM2.step machine) 1 (⟨some .done,none,a⟩:Cfg d) ⟨none,none,a⟩:=ticks_one rfl
  refine ⟨a,?_,Function.update_self ..,?_,?_⟩
  · have H:=ticks_join (ticks_join (ticks_join hCopy hTrim) hPush) hStop
    exact H
  · intro i
    change Function.update s (outKey d) [false] (.radix i)=_
    rw [Function.update_of_ne (by intro e;cases e)]
    exact hRad i
  · change Function.update s (outKey d) [false] .residual=_
    rw [Function.update_of_ne (by intro e;cases e)]
    exact hRes

theorem copy_priceFrom_bound (rad:Fin (d+2)→ℕ) (U:ℕ) (h:∀i,rad i≤U) (i:Fin (d+2)):
    LocalRouteCopy.priceFrom route i (fun j=>List.replicate (rad j-1) false)≤
      (d+2-i.val)*(2*U+4)+1:=by
  rw [LocalRouteCopy.priceFrom,List.length_replicate]
  have hu:=h (route i)
  split
  · rename_i hi
    have H':=copy_priceFrom_bound rad U h ⟨i.val+1,hi⟩
    change LocalRouteCopy.priceFrom route ⟨i.val+1,hi⟩ (fun j=>List.replicate (rad j-1) false)≤(d+2-(i.val+1))*(2*U+4)+1 at H'
    have he:d+2-i.val=d+2-(i.val+1)+1:=by omega
    rw [he,Nat.add_mul]
    omega
  · have he:d+2-i.val=1:=by have:=i.isLt;omega
    rw [he];simp;omega
termination_by d+2-i.val
decreasing_by omega
theorem copy_price_bound (rad:Fin (d+2)→ℕ) (U:ℕ) (h:∀i,rad i≤U):
  copyPrice rad≤(d+2)*(2*U+4)+1:=by
  simpa [copyPrice] using copy_priceFrom_bound rad U h (0:Fin (d+2))
end SharpSparseBases.Algorithm.Binary.PivotRawParams

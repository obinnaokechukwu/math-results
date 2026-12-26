module
public import SharpSparseBases.AlgorithmMachineClassRawQuery
public import SharpSparseBases.AlgorithmMachineClassRawTape
public import SharpSparseBases.AlgorithmMachinePivotRestrictRequests
public import SharpSparseBases.AlgorithmMachineClassGridDenseAxes
public import SharpSparseBases.AlgorithmMachinePivotColumnMarkSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRawClass
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm
open LocalOdometer (initialState capacity)
inductive Bank (K:ℕ) | cls (b:ClassRawQuery.Bank K) | rev | restricted
deriving DecidableEq,Repr,Fintype
inductive Phase (K:ℕ) | cls (p:ClassRawQuery.Phase K) | reset | restrict (p:PivotRestrictRequests.Phase) | done
deriving DecidableEq,Repr
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def clsLayout (K:ℕ):Layout (ClassRawQuery.Alphabet K) (@Alphabet K):=
 ⟨⟨Bank.cls,fun _ _ h=>Bank.cls.inj h⟩,fun _=>Equiv.refl Bool⟩
def restrictSlot {K:ℕ}:PivotRestrictRequests.Bank→Bank K
 | .input=>.cls (.static .incidence) | .mask=>.cls (.static .residual) | .rev=>.rev | .out=>.restricted
def restrictLayout (K:ℕ):Layout PivotRestrictRequests.Alphabet (@Alphabet K):=
 ⟨⟨restrictSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine {K:ℕ}:Phase K→Stmt K
 | .cls p=>relocate (clsLayout K) Phase.cls (fun _=>.reset) (ClassRawQuery.machine p)
 | .reset=>.load (fun _=>none) (.goto fun _=>.restrict .next)
 | .restrict p=>relocate (restrictLayout K) Phase.restrict (fun _=>.done) (PivotRestrictRequests.machine p)
 | .done=>.load (fun _=>none) .halt
def owners {K:ℕ} (r:Fin K→ℕ) (w v:ℕ) (req:List Recount.Request) (res:List Bool):Bank K→List Bool
 | .cls b=>ClassRawQuery.owners r w v req res b
 | _=>[]
def input {K:ℕ} (r:Fin K→ℕ) (w v:ℕ) (req:List Recount.Request) (res:List Bool):Cfg K:=
 ⟨some (.cls (.prep (.copy (.read true)))),none,owners r w v req res⟩
def denseKey (K:ℕ):Bank K:=.cls (ClassRawQuery.denseKey K)
theorem stack_calls {K:ℕ} (p:Phase K):stackCalls (machine p)≤4:=by
 cases p with
 | cls p=>rw [machine,relocate_calls];exact ClassRawQuery.stack_calls p
 | restrict p=>rw [machine,relocate_calls];exact (PivotRestrictRequests.stack_calls p).trans (by decide)
 | _=>simp [machine,stackCalls]
theorem encoded {K:ℕ} (r:Fin K→ℕ) (hr:∀i,0<r i) (U w v:ℕ) (hU:∀i,r i≤U) (hK:0<K)
 (req:List Recount.Request) (res:List Bool) (ha:∀q∈req,∀c∈q,∀i∈c,i<(List.ofFn r).sum)
 (hres:req.length=res.length) (hw:0<w) (hc:res.length<2^w):
 ∃t≤ClassRawStatic.price r w+ClassRawQuery.copyPrice r 0+1+
    ClassDense.clock K U (List.ofFn r).sum (capacity (initialState r)) w v req res+1+
    2*(Recount.recountWire req).length+req.length+5,
 ∃out:Cfg K,Ticks (TM2.step machine) t (input r w v req res) out ∧
 out.l=none ∧ out.var=none ∧ out.stk (denseKey K)=ClassDense.denseTable r res req v ∧
 out.stk .restricted=Recount.recountWire (PivotRestrictRequests.restrict req res) ∧
 (∀i,out.stk (.cls (.axis i))=List.replicate (r i) true) ∧
 (∀i,out.stk (.cls (.radix i))=List.replicate (r i-1) false) ∧
 out.stk (.cls .target)=LevelMatch.tok v:=by
 obtain ⟨t,ht,z,hz,hdata,hRad,hAxis,hStatic,hv⟩:=ClassRawQuery.encoded_query r hr U w v hU hK req res ha hres hw hc
 have hrel:Related (clsLayout K) Phase.cls (fun _=>.reset) (ClassRawQuery.input r w v req res) (input r w v req res):=by
   refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
 obtain ⟨s,hs,hp,hf⟩:=halt_to_next (clsLayout K) Phase.cls (fun _=>.reset) ClassRawQuery.machine machine (fun _=>rfl) hz hrel
 have hCls (j:ClassRawQuery.Bank K):s (.cls j)=z j:=by have H:=congrFun hp j;change List.map id (s (.cls j))=z j at H;simpa using H
 have hRev:s .rev=[]:=hf _ (by intro j e;cases e)
 have hOut:s .restricted=[]:=hf _ (by intro j e;cases e)
 have hReset:TM2.step machine (⟨some .reset,some false,s⟩:Cfg K)=some ⟨some (.restrict .next),none,s⟩:=rfl
 obtain ⟨n,hn,hnTicks⟩:=PivotRestrictRequests.encoded req res hres
 have hrel2:Related (restrictLayout K) Phase.restrict (fun _=>.done)
   (PivotRestrictRequests.cfg (some .next) none (Recount.recountWire req) res [] [])
   (⟨some (.restrict .next),none,s⟩:Cfg K):=by
   refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id]
   cases j with
   | input=>exact (hCls _).trans (hStatic .incidence)
   | mask=>exact (hCls _).trans (hStatic .residual)
   | rev=>exact hRev
   | out=>exact hOut
 obtain ⟨a,ha',hp',hf'⟩:=halt_to_next (restrictLayout K) Phase.restrict (fun _=>.done)
   PivotRestrictRequests.machine machine (fun _=>rfl) hnTicks hrel2
 have hEnd:TM2.step machine (⟨some .done,none,a⟩:Cfg K)=some ⟨none,none,a⟩:=rfl
 refine ⟨_,by omega,_,ticks_join (ticks_join (ticks_join hs (ticks_one hReset)) ha') (ticks_one hEnd),rfl,rfl,?_,?_,?_,?_,?_⟩
 · have H:=hf' (denseKey K) (by intro j;cases j <;> simp [denseKey,restrictLayout,restrictSlot,ClassRawQuery.denseKey])
   exact H.trans ((hCls _).trans hdata)
 · have H:=congrFun hp' PivotRestrictRequests.Bank.out
   change List.map id _=_ at H;simpa [restrictLayout,restrictSlot] using H
 · intro i;exact (hf' (.cls (.axis i)) (by intro j;cases j <;> intro e <;> cases e)).trans ((hCls _).trans (hAxis i))
 · intro i;exact (hf' (.cls (.radix i)) (by intro j;cases j <;> intro e <;> cases e)).trans ((hCls _).trans (hRad i))
 · exact (hf' (.cls .target) (by intro j;cases j <;> intro e <;> cases e)).trans ((hCls _).trans hv)


open ClassGridDenseAxes
variable {d R N C:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem block_exact (rz:∀i,Z i≃Fin (b i)):
 ClassDense.blockOrder (rad R N b) (labels rz)=GreedyBox.canonicalOrder (fun i=>List.ofFn fun j=>(rz i).symm j):=by
 unfold ClassDense.blockOrder labels
 change (List.ofFn fun i:Fin (d+2)=>List.ofFn (label (R:=R) (N:=N) rz (axisOrder d i.rev))).reverse.flatten=_
 rw [ofFn_rev (fun j=>List.ofFn (label rz (axisOrder d j))),List.reverse_reverse,List.ofFn_succ,List.ofFn_succ_last]
 have hmid (i:Fin d):List.ofFn (label (R:=R) (N:=N) rz (axisOrder d i.castSucc.succ))=
    (List.ofFn fun j=>(rz i).symm j).map (fun z=>Sum.inr (Sum.inl ⟨i,z⟩)):=by
   rw [order_mid,List.map_ofFn];rfl
 have hM:(List.ofFn fun i:Fin d=>List.ofFn (label (R:=R) (N:=N) rz (axisOrder d i.castSucc.succ)))=
   (List.ofFn fun i:Fin d=>(List.ofFn fun j=>(rz i).symm j).map (fun z=>Sum.inr (Sum.inl ⟨i,z⟩))) := by congr 1;funext i;exact hmid i
 rw [hM,order_row,order_last];simp only [GreedyBox.canonicalOrder,List.flatten_cons,List.flatten_append,List.flatten_nil,List.append_nil,List.append_assoc];rfl
theorem encoded_source (rz:∀i,Z i≃Fin (b i)) (hr:∀i,0<rad R N b i) (U w v:ℕ)
 (hU:∀i,rad R N b i≤U) (hw:0<w) (hc:C<2^w)
 (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
 (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc:∀c x,x∈incidence c↔x∈E c)
 (remaining:Finset (Fin C)):
 let r:=rad R N b
 let order:=GreedyBox.canonicalOrder (R:=R) (N:=N) (fun i=>List.ofFn fun j=>(rz i).symm j)
 let req:=Recount.sourceRequests order incidence
 let res:=Bitmap.mask remaining
 ∃t≤ClassRawStatic.price r w+ClassRawQuery.copyPrice r 0+1+
    ClassDense.clock (d+2) U (List.ofFn r).sum (capacity (initialState r)) w v req res+1+
    2*(Recount.recountWire req).length+req.length+5,
 ∃out:Cfg (d+2),Ticks (TM2.step machine) t (input r w v req res) out ∧
 out.l=none ∧ out.var=none ∧ out.stk (denseKey (d+2))=
  LocalDense.table (LocalGridMembership.predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) (dyadicClass (restrictRemaining E remaining) v))
     (LocalGridMembership.dims d R N b) ∧
 out.stk .restricted=Recount.recountWire (Recount.sourceRequests order (PivotRestrictRequests.restrictIncidence incidence remaining)) ∧
 (∀i,out.stk (.cls (.axis i))=List.replicate (r i) true) ∧
 (∀i,out.stk (.cls (.radix i))=List.replicate (r i-1) false) ∧
 out.stk (.cls .target)=LevelMatch.tok v:=by
 intro r order req res
 have ho:∀q,q∈order:=by
   intro q
   apply PivotColumnMarkLoop.canonicalOrder_complete
   intro i z;exact List.mem_ofFn.mpr ⟨rz i z,(rz i).symm_apply_apply z⟩
 have hlen:(List.ofFn r).sum=order.length:=by
   have he:=block_exact (R:=R) (N:=N) rz
   change (List.ofFn (rad R N b)).sum=(GreedyBox.canonicalOrder (R:=R) (N:=N) (fun i=>List.ofFn fun j=>(rz i).symm j)).length
   rw [←he];unfold ClassDense.blockOrder
   simp only [List.length_flatten,List.map_reverse,List.sum_reverse,List.map_ofFn,Function.comp_def,List.length_ofFn]
 have ha:∀q∈req,∀c∈q,∀i∈c,i<(List.ofFn r).sum:=by
   intro q hq c hcc i hi
   obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hq
   obtain ⟨x,_,rfl⟩:=List.mem_map.mp hcc
   obtain ⟨a,_,rfl⟩:=List.mem_map.mp hi
   rw [hlen]
   exact List.idxOf_lt_length_iff.mpr (ho a)
 obtain ⟨t,ht,out,hout,hl,hreg,hdata,hinc',haxis,hrad,htarget⟩:=encoded r hr U w v hU (by omega) req res ha (by simp [req,res,Recount.sourceRequests,Bitmap.mask]) hw (by simpa [res,Bitmap.mask] using hc)
 have hclass:ClassDense.denseTable r res req v=LocalDense.table (LocalGridMembership.predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) (dyadicClass (restrictRemaining E remaining) v)) (LocalGridMembership.dims d R N b):=by
   simpa only [r,res,req,order,block_exact] using dense_table_exact rz hr E incidence hinc remaining v
 have hrestrict:PivotRestrictRequests.restrict req res=Recount.sourceRequests order (PivotRestrictRequests.restrictIncidence incidence remaining):=PivotRestrictRequests.restrict_source order incidence remaining
 exact ⟨t,ht,out,hout,hl,hreg,hdata.trans hclass,hinc'.trans (congrArg Recount.recountWire hrestrict),haxis,hrad,htarget⟩
end SharpSparseBases.Algorithm.Binary.PivotRawClass

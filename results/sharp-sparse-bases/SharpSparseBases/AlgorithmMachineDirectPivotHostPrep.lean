module
public import SharpSparseBases.AlgorithmMachineDirectPivotHostLayout
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DirectPivotHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm
theorem childRun {J P:Type} [DecidableEq J] (e:Layout (fun _:J=>Bool) Alphabet)
 (tag:P→Control) (finish:Register→Control) (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
 (code:∀p,machine (tag p)=relocate e tag finish (child p))
 {n:ℕ} {p:P} {q r:Register} {a b:J→List Bool} {s:Store}
 (h:Ticks (TM2.step child) n ⟨some p,q,a⟩ ⟨none,r,b⟩)
 (hsym:∀j,e.symbols j=Equiv.refl Bool) (ha:∀j,s (e.slot j)=a j):
 ∃u,Ticks (TM2.step machine) n (cfg (some (tag p)) q s) (cfg (some (finish r)) r u) ∧
    (∀j,u (e.slot j)=b j) ∧ (∀j,(∀k,j≠e.slot k)→u j=s j):=by
 have hrel:Related e tag finish (⟨some p,q,a⟩:TM2.Cfg (fun _:J=>Bool) P Register) (cfg (some (tag p)) q s):=by
   refine ⟨rfl,rfl,?_⟩;funext j;change List.map (e.symbols j).symm (s (e.slot j))=a j
   rw [ha,hsym];simp
 obtain ⟨u,hu,hp,hf⟩:=halt_to_next e tag finish child machine code h hrel
 refine ⟨u,hu,?_,hf⟩;intro j;have H:=congrFun hp j
 change List.map (e.symbols j).symm _=_ at H
 rw [hsym] at H;simpa using H

theorem reconcile {J:Type} (e:J↪Bank) {s u v:Store}
 (p:∀j,u (e j)=v (e j)) (f:∀j,(∀k,j≠e k)→u j=s j)
 (fv:∀j,(∀k,j≠e k)→v j=s j):u=v:=by
 funext j
 by_cases he:∃k,j=e k
 · obtain ⟨k,rfl⟩:=he;exact p k
 · have H:∀k,j≠e k:=fun k h=>he ⟨k,h⟩
   exact (f j H).trans (fv j H).symm

def afterTokens (tab:List Bool) (R N r w:ℕ):Store
 | .token j=>PivotTokenFields.owners (fun _=>true) (dimensions R N r) 3 j
 | k=>owners tab R N r w [] k
theorem tokensRun (tab:List Bool) (R N r w:ℕ):
 Ticks (TM2.step machine) (PivotTokenFields.cost (dimensions R N r) 0+1)
  (input tab R N r w) (cfg (some (.copy .target (.read false))) none (afterTokens tab R N r w)):=by
 have h:=PivotTokenFields.encoded (fun _=>true) (dimensions R N r)
 obtain ⟨s,hs,p,f⟩:=childRun tokenLayout Phase.tokens (fun _=>.copy .target (.read false))
  (PivotTokenFields.machine (fun _=>true)) (fun _=>rfl) h (fun _=>rfl)
  (s:=owners tab R N r w []) (by intro j;rcases j with ⟨i,k⟩;cases k <;> rfl)
 have he:s=afterTokens tab R N r w:=by
   apply reconcile tokenLayout.slot p f
   intro j h
   cases j with
   | token k=>exact False.elim (h k rfl)
   | _=>rfl
 rw [he] at hs
 exact hs

def forwardDst (c:Copy):Bank:=copySlot c .forwardCopy
def reverseDst (c:Copy):Bank:=copySlot c .reverseCopy
theorem copyForward (c:Copy) (s:Store) (xs:List Bool)
 (hsrc:s (copySlot c .source)=xs) (hs:s .saved=[]) (hr:s (reverseDst c)=[]) (hf:s (forwardDst c)=[]):
 Ticks (TM2.step machine) (3*xs.length+4) (cfg (some (.copy c (.read false))) none s)
 (cfg (some (afterCopy c)) none (Function.update s (forwardDst c) xs)):=by
 have h:=CopyWord.encoded_forward_copy xs none
 obtain ⟨u,hu,p,f⟩:=childRun (copyLayout c) (Phase.copy c) (fun _=>afterCopy c) CopyWord.machine
   (fun _=>rfl) h (fun _=>rfl) (s:=s) (by intro j;cases j <;> assumption)
 have he:u=Function.update s (forwardDst c) xs:=by
   refine reconcile (copyLayout c).slot ?_ f ?_
   · intro j
     change u (copySlot c j)=Function.update s (forwardDst c) xs (copySlot c j)
     have H:∀k:CopyWord.Bank,k≠.forwardCopy→copySlot c k≠forwardDst c:=fun k hk h=>hk ((copyLayout c).slot.injective h)
     cases j with
     | source=>rw [Function.update_of_ne (H .source (by decide))];exact (p .source).trans hsrc.symm
     | saved=>rw [Function.update_of_ne (H .saved (by decide))];exact (p .saved).trans hs.symm
     | reverseCopy=>rw [Function.update_of_ne (H .reverseCopy (by decide))];exact (p .reverseCopy).trans hr.symm
     | forwardCopy=>change u (forwardDst c)=Function.update s (forwardDst c) xs (forwardDst c);rw [Function.update_self];exact p .forwardCopy
   · intro j hj
     exact Function.update_of_ne (hj .forwardCopy) _ _
 rw [he] at hu
 exact hu
theorem copyReverse (c:Copy) (s:Store) (xs:List Bool)
 (hsrc:s (copySlot c .source)=xs) (hs:s .saved=[]) (hr:s (reverseDst c)=[]) (hf:s (forwardDst c)=[]):
 Ticks (TM2.step machine) (2*xs.length+3) (cfg (some (.copy c (.read true))) none s)
 (cfg (some (afterCopy c)) none (Function.update s (reverseDst c) xs.reverse)):=by
 have h:=CopyWord.encoded_reverse_copy xs none
 obtain ⟨u,hu,p,f⟩:=childRun (copyLayout c) (Phase.copy c) (fun _=>afterCopy c) CopyWord.machine
   (fun _=>rfl) h (fun _=>rfl) (s:=s) (by intro j;cases j <;> assumption)
 have he:u=Function.update s (reverseDst c) xs.reverse:=by
   refine reconcile (copyLayout c).slot ?_ f ?_
   · intro j
     change u (copySlot c j)=Function.update s (reverseDst c) xs.reverse (copySlot c j)
     have H:∀k:CopyWord.Bank,k≠.reverseCopy→copySlot c k≠reverseDst c:=fun k hk h=>hk ((copyLayout c).slot.injective h)
     cases j with
     | source=>rw [Function.update_of_ne (H .source (by decide))];exact (p .source).trans hsrc.symm
     | saved=>rw [Function.update_of_ne (H .saved (by decide))];exact (p .saved).trans hs.symm
     | forwardCopy=>rw [Function.update_of_ne (H .forwardCopy (by decide))];exact (p .forwardCopy).trans hf.symm
     | reverseCopy=>change u (reverseDst c)=Function.update s (reverseDst c) xs.reverse (reverseDst c);rw [Function.update_self];exact p .reverseCopy
   · intro j hj
     exact Function.update_of_ne (hj .reverseCopy) _ _
 rw [he] at hu
 exact hu

theorem seedRun (s:Store) (w:ℕ) (hw:0<w)
 (hs:s .width=List.replicate w false) (hsaved:s .saved=[]) (hz:s (raw .zero)=[]) (hu:s (raw .unit)=[]):
 Ticks (TM2.step machine) (2*w+5) (cfg (some (.seed (.field (.read true)))) none s)
 (cfg (some (.copy .weight (.read false))) none
   (Function.update (Function.update s (raw .zero) (bits w 0)) (raw .unit) (bits w 1))):=by
 have h:=RawSeedWords.encoded_binary w 0 hw
 obtain ⟨v,hv,p,f⟩:=childRun seedLayout Phase.seed (fun _=>.copy .weight (.read false)) RawSeedWords.machine
   (fun _=>rfl) h (fun _=>rfl) (s:=s) (by intro j;cases j <;> first | exact hs.trans (RawSeedWords.zero_bits w).symm | assumption)
 have he:v=Function.update (Function.update s (raw .zero) (bits w 0)) (raw .unit) (bits w 1):=by
   refine reconcile seedLayout.slot ?_ f ?_
   · intro j;cases j with
     | input=>change v .width=Function.update (Function.update s (raw .zero) (bits w 0)) (raw .unit) (bits w 1) .width;rw [Function.update_of_ne (show Bank.width≠raw .unit by decide),Function.update_of_ne (show Bank.width≠raw .zero by decide),hs];exact (p .input).trans (RawSeedWords.zero_bits w)
     | saved=>change v .saved=Function.update (Function.update s (raw .zero) (bits w 0)) (raw .unit) (bits w 1) .saved;rw [Function.update_of_ne (show Bank.saved≠raw .unit by decide),Function.update_of_ne (show Bank.saved≠raw .zero by decide)];exact (p .saved).trans hsaved.symm
     | mask=>change v (raw .zero)=Function.update (Function.update s (raw .zero) (bits w 0)) (raw .unit) (bits w 1) (raw .zero);rw [Function.update_of_ne (show raw .zero≠raw .unit by decide),Function.update_self];exact p .mask
     | radix=>change v (raw .unit)=Function.update (Function.update s (raw .zero) (bits w 0)) (raw .unit) (bits w 1) (raw .unit);rw [Function.update_self];exact p .radix
   · intro j hj
     rw [Function.update_of_ne (show j≠raw .unit from hj .radix),Function.update_of_ne (show j≠raw .zero from hj .mask)]
 rw [he] at hv
 exact hv

theorem weightsRun (s:Store) (rad:Fin 2→ℕ) (w:ℕ)
 (ha:∀j,s (weightsSlot j)=(AuxiliaryCostWire.input rad (bits w 1) (bits w 1)).stk j):
 Ticks (TM2.step machine) (AuxiliaryCostWire.price rad (bits w 1) (bits w 1))
   (cfg (some (.weights (AuxiliaryCostWire.phaseAt 2 2))) none s)
   (cfg (some .markers) none (Function.update s (raw .weights) (WeightScan.rawWeights w (AuxiliaryCostWire.costs rad 1)))):=by
 have h:=AuxiliaryCostWire.encoded_bits rad w 1
 obtain ⟨u,hu,p,f⟩:=childRun weightsLayout Phase.weights (fun _=>.markers) AuxiliaryCostWire.machine
   (fun _=>rfl) h (fun _=>rfl) ha
 have he:u=Function.update s (raw .weights) (WeightScan.rawWeights w (AuxiliaryCostWire.costs rad 1)):=by
   refine reconcile weightsLayout.slot ?_ f ?_
   · intro j
     change u (weightsSlot j)=Function.update s (raw .weights) _ (weightsSlot j)
     have H:∀k:AuxiliaryCostWire.Bank 2,k≠.out→weightsSlot k≠raw .weights:=fun k hk h=>hk (weights_inj h)
     by_cases hj:j=.out
     · subst j;change u (raw .weights)=Function.update s (raw .weights) _ (raw .weights);rw [Function.update_self];exact p .out
     · rw [Function.update_of_ne (H j hj),ha j]
       cases j with
       | axis i=>exact p (.axis i)
       | unit=>exact p .unit
       | weight=>exact p .weight
       | temp k=>exact p (.temp k)
       | out=>contradiction
   · intro j hj;exact Function.update_of_ne (hj .out) _ _
 rw [he] at hu
 exact hu

def marked (s:Store):Store:=
 Function.update (Function.update (Function.update s (raw .incidence) [false]) (raw .tail) [false]) (raw .sentinel) [false]
theorem markersRun (s:Store) (hi:s (raw .incidence)=[]) (ht:s (raw .tail)=[]) (hs:s (raw .sentinel)=[]):
 Ticks (TM2.step machine) 1 (cfg (some .markers) none s) (cfg (some (.request .nextTarget)) none (marked s)):=by
 apply ticks_one
 simp [machine,TM2.step,TM2.stepAux,cfg,marked,raw,Function.update,show s (Bank.cycle (.static .incidence))=[] from hi,show s (Bank.cycle (.static .tail))=[] from ht,show s (Bank.cycle (.static .sentinel))=[] from hs]

end SharpSparseBases.Algorithm.Binary.DirectPivotHost

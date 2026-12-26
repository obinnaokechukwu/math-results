module
public import SharpSparseBases.AlgorithmMachineCompactIngressWeighted
public import SharpSparseBases.AlgorithmMachineAdaptiveCanonicalTM2
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactWeightedHost
open Turing Turing.TM2to1 StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open SharpSparseBases.Algorithm CompactIngress CompactWidthHorner AdaptiveFamilyCompose AdaptiveRationalHost
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
abbrev HBank (d:ℕ):=AdaptiveRationalHost.Bank d (ActualFrame d)
abbrev HPhase (d:ℕ):=AdaptiveRationalHost.Phase d (AdaptiveFamilyCompose.Phase d (PivotPhase d) (SamplePhase d))
abbrev K (d:ℕ):ℕ:=3*(d+2)+2
noncomputable def P (d:ℕ):Polynomial ℕ:=widthPoly (d+2)
noncomputable def L (d:ℕ):ℕ:=(P d).natDegree+1
inductive Bank (d L:ℕ) | ingress (b:CompactIngressMachine.Bank L) | host (b:HBank d)
noncomputable instance bankDecEq (d L:ℕ):DecidableEq (Bank d L):=Classical.decEq _
inductive Phase (d L:ℕ) | ingress (q:CompactIngressMachine.Phase (K d) L) | host (q:HPhase d) | done
abbrev Alphabet {d L:ℕ} (_:Bank d L):Type:=Bool
abbrev Cfg (d L:ℕ):=TM2.Cfg (@Alphabet d L) (Phase d L) (Option Bool)
abbrev Stmt (d L:ℕ):=TM2.Stmt (@Alphabet d L) (Phase d L) (Option Bool)
def streamKey (d:ℕ):HBank d:=.inl (.ready (.raw (.guard (.header .stream))))
def ingressSlot {d L:ℕ}:CompactIngressMachine.Bank L→Bank d L
 | .pad .out=>.host (streamKey d)
 | b=>.ingress b
def ingressLayout (d L:ℕ):Layout (@CompactIngressMachine.Alphabet L) (@Alphabet d L):=
 ⟨⟨ingressSlot,by
    intro i j h
    cases i with
    | compute i=>cases j with
      | compute j=>exact Bank.ingress.inj h
      | pad j=>cases j <;> cases h
    | pad i=>cases j with
      | compute j=>cases i <;> cases h
      | pad j=>cases i <;> cases j <;> first | rfl | cases h
    ⟩,fun _=>Equiv.refl Bool⟩
def hostLayout (d L:ℕ):Layout (AdaptiveRationalHost.Alphabet d (ActualFrame d)) (@Alphabet d L):=
 ⟨⟨Bank.host,fun _ _ e=>Bank.host.inj e⟩,fun _=>Equiv.refl Bool⟩
def hostStart (d:ℕ):HPhase d:=.raw (.ready (.raw (.guard (.header (RawHeader.phaseAt (K d) 0)))))
noncomputable def machine (d L:ℕ):Phase d L→Stmt d L
 | .ingress q=>relocate (ingressLayout d L) Phase.ingress (fun _=>.host (hostStart d)) (CompactIngressMachine.machine (P d) q)
 | .host q=>relocate (hostLayout d L) Phase.host (fun _=>.done) (actualMachine d q)
 | .done=>.halt
def initial (d L:ℕ) (raw:List Bool):Cfg d L:=⟨some (.ingress (.compute (.count .scan))),none,fun
 | .ingress b=>(CompactIngressMachine.initial (K d) L raw).stk b
 | .host _=>[]⟩
def hostOwners {d:ℕ} (raw:List Bool):HBank d→List Bool
 | .inl (.ready (.raw (.guard (.header .stream))))=>raw
 | _=>[]
def afterIngress {d L:ℕ} (raw:List Bool) (v:Fin (2*L+2)→ℕ):Cfg d L:=⟨some (.host (hostStart d)),none,fun
 | .ingress b=>(CompactIngressMachine.output (K:=K d) none [] v).stk b
 | .host b=>hostOwners raw b⟩
def finalCfg {d L:ℕ} (q:Option (Phase d L)) (flag:Option Bool) (z:HBank d→List Bool) (v:Fin (2*L+2)→ℕ):Cfg d L:=⟨q,flag,fun
 | .ingress b=>(CompactIngressMachine.output (K:=K d) none [] v).stk b
 | .host b=>z b⟩
theorem host_input_eq {d:ℕ} (w N m:ℕ) (sizes:Fin (d+2)→ℕ) (fr:Fin (d+2)→Fraction) (rs:List Recount.Request):
    AdaptiveRationalHost.rawOwners (X:=ActualFrame d) (RawRationalGlobal.input w N m sizes fr (SparseExpand.encodeBinary w rs)).stk=
      hostOwners (RawHeader.wireFrom (RawRationalReady.headerFields w N m sizes fr) 0++
        SparseRepresentatives.inputWire (SparseExpand.encodeBinary w rs)):=by
  funext k
  cases k with
  | inr k=>rfl
  | inl k=>cases k with
    | ready k=>cases k with
      | raw k=>cases k with
        | guard k=>cases k with
          | header k=>cases k <;> rfl
          | _=>rfl
        | _=>rfl
      | _=>rfl
    | _=>rfl
set_option linter.unreachableTactic false in
theorem ingress_run {d:ℕ} (N:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction):
    let raw:=compactInput N sizes qs fr
    let w:=2*RawArithmeticBudget.weightedWidth N sizes qs fr+1
    let v:=UnaryHornerCircuit.evalFrom gates 0 (CompactWidthHorner.seed (P d) (L d) raw.length)
    let padded:=RawHeader.wireFrom (RawRationalReady.headerFields w N qs.length sizes fr) 0++
      SparseRepresentatives.inputWire (SparseExpand.encodeBinary w qs)
    ∃ t≤CompactIngressMachine.clock (P d) raw.length,
      Ticks (TM2.step (machine d (L d))) t (initial d (L d) raw) (afterIngress padded v):=by
  intro raw w v padded
  obtain ⟨t,ht,h⟩:=CompactIngressMachine.encoded_weighted N sizes qs fr
  obtain ⟨s,hT,hp,hf⟩:=halt_to_next (ingressLayout d (L d)) Phase.ingress (fun _=>.host (hostStart d))
    (CompactIngressMachine.machine (P d)) (machine d (L d)) (fun _=>rfl) h
    (b:=initial d (L d) raw)
    (by
      refine ⟨rfl,rfl,?_⟩
      funext k;change List.map id _=_;rw [List.map_id]
      cases k with
      | compute k=>rfl
      | pad k=>cases k <;> rfl)
  have hs:s=(afterIngress padded v).stk:=by
    funext k
    by_cases hk:∃j,k=ingressSlot j
    · obtain ⟨j,rfl⟩:=hk
      have he:=congrFun hp j
      change List.map id _=_ at he
      rw [List.map_id] at he
      cases j with
      | compute k=>exact he
      | pad k=>cases k <;> exact he
    · have he:=hf k (fun j e=>hk ⟨j,e⟩)
      cases k with
      | ingress k=>cases k with
        | compute k=>exact False.elim (hk ⟨.compute k,rfl⟩)
        | pad k=>cases k <;> exact he
      | host b=>
        have hn:b≠streamKey d:=fun e=>hk ⟨.pad .out,by rw [e];rfl⟩
        have hzero:(hostOwners padded : HBank d→List Bool) b=[]:=by
          cases b with
          | inr k=>rfl
          | inl k=>cases k with
            | ready k=>cases k with
              | raw k=>cases k with
                | guard k=>cases k with
                  | header k=>cases k <;> first | rfl | exact False.elim (hn rfl)
                  | _=>rfl
                | _=>rfl
              | _=>rfl
            | _=>rfl
        exact he.trans hzero.symm
  rw [hs] at hT;exact ⟨t,ht,hT⟩
theorem host_run {d L:ℕ} (padded:List Bool) (v:Fin (2*L+2)→ℕ) (t:ℕ) (flag:Option Bool) (z:HBank d→List Bool)
    (h:Ticks (TM2.step (actualMachine d)) t (AdaptiveRationalHost.cfg (some (hostStart d)) none (hostOwners padded))
      (AdaptiveRationalHost.cfg none flag z)):
    Ticks (TM2.step (machine d L)) (t+1) (afterIngress padded v) (finalCfg none flag z v):=by
  obtain ⟨s,hT,hp,hf⟩:=halt_to_next (hostLayout d L) Phase.host (fun _=>.done)
    (actualMachine d) (machine d L) (fun _=>rfl) h
    (b:=afterIngress padded v)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have hs:s=(finalCfg (some .done) flag z v).stk:=by
    funext k;cases k with
    | ingress k=>exact hf (.ingress k) (by intro j;cases j <;> simp [hostLayout])
    | host k=>have he:=congrFun hp k;change List.map id _=_ at he;rw [List.map_id] at he;exact he
  rw [hs] at hT
  exact ticks_join hT (ticks_one rfl)

noncomputable def totalClock (d S:ℕ):ℕ:=CompactIngressMachine.clock (P d) S+allInputRawClock d S (pivotParkP d S) (sampleParkP d S)+1
theorem totalClock_poly (d:ℕ):CompactIngressClock.BoundedPoly (totalClock d):=
  CompactIngressClock.add_poly (CompactIngressClock.add_poly (CompactIngressMachine.clock_poly (P d)) (actual_all_raw_clock_poly d))
    (CompactIngressClock.const_poly 1)
end SharpSparseBases.Algorithm.Binary.CompactWeightedHost

module
public import SharpSparseBases.AlgorithmMachineCompactWidthSeed
public import SharpSparseBases.AlgorithmMachineCompactIngressLength
public import SharpSparseBases.AlgorithmMachineCompactIngressPolynomial
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactWidthCompute
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CompactWidthHorner
inductive Bank (L:ℕ) | raw | rev | calc (k:CompactWidthSeed.B L) deriving DecidableEq,Fintype
inductive Phase (L:ℕ) | count (q:CompactIngressLength.Phase) | calc (q:CompactWidthSeed.Phase L) | done deriving DecidableEq,Fintype
abbrev Alphabet (L:ℕ) (_:Bank L):Type:=Bool
abbrev Cfg (L:ℕ):=TM2.Cfg (Alphabet L) (Phase L) (Option Bool)
abbrev Stmt (L:ℕ):=TM2.Stmt (Alphabet L) (Phase L) (Option Bool)
def countSlot (L:ℕ):CompactIngressLength.Bank→Bank L
 | .input=>.raw | .reverse=>.rev | .count=>.calc (.source (sizeKey L))
def countLayout (L:ℕ):Layout CompactIngressLength.Alphabet (Alphabet L):=
 ⟨⟨countSlot L,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def calcLayout (L:ℕ):Layout (CompactWidthSeed.A L) (Alphabet L):=
 ⟨⟨Bank.calc,fun _ _ e=>Bank.calc.inj e⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (p:Polynomial ℕ) {L:ℕ}:Phase L→Stmt L
 | .count q=>relocate (countLayout L) Phase.count (fun _=>.calc (CompactWidthSeed.phaseAt L 0)) (CompactIngressLength.machine q)
 | .calc q=>relocate (calcLayout L) Phase.calc (fun _=>.done) (CompactWidthSeed.machine p q)
 | .done=>.halt
def initial (L:ℕ) (raw:List Bool):Cfg L:=⟨some (.count .scan),none,fun
 | .raw=>raw | _=>[]⟩
def frame {L:ℕ} (q:Option (Phase L)) (raw:List Bool) (v:Fin (2*L+2)→ℕ):Cfg L:=
 ⟨q,none,fun | .raw=>raw | .rev=>[] | .calc k=>CompactWidthSeed.owners v k⟩
def width (L:ℕ):Bank L:=.calc (.source (widthKey L))
theorem count_run (p:Polynomial ℕ) (L:ℕ) (raw:List Bool):
    Ticks (TM2.step (machine p)) (2*raw.length+3) (initial L raw)
      (frame (some (.calc (CompactWidthSeed.phaseAt L 0))) raw (fun i=>if i=sizeKey L then raw.length else 0)):=by
  have h:=CompactIngressLength.encoded raw [] none
  simp only [List.append_nil] at h
  obtain ⟨s,ht,hp,hf⟩:=halt_to_next (countLayout L) Phase.count (fun _=>.calc (CompactWidthSeed.phaseAt L 0))
    CompactIngressLength.machine (machine p) (fun _=>rfl) h
    (b:=initial L raw) (by
      refine ⟨rfl,rfl,?_⟩
      funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl)
  have he:s=(frame (some (.calc (CompactWidthSeed.phaseAt L 0))) raw (fun i=>if i=sizeKey L then raw.length else 0)).stk:=by
    funext k
    by_cases h:∃j,k=countSlot L j
    · obtain ⟨j,rfl⟩:=h
      have hh:=congrFun hp j
      change List.map id _=_ at hh
      rw [List.map_id] at hh
      cases j <;> exact hh
    · have hh:=hf k (fun j e=>h ⟨j,e⟩)
      cases k with
      | raw=>exact False.elim (h ⟨.input,rfl⟩)
      | rev=>exact False.elim (h ⟨.reverse,rfl⟩)
      | «calc» k=>cases k with
        | source i=>
          have hn:i≠sizeKey L:=fun e=>h ⟨.count,by subst i;rfl⟩
          simpa [initial,frame,CompactWidthSeed.owners,FiniteFanout.owners,UnaryHornerGate.words,UnaryHornerGate.tok,LocalUnaryAddress.tokens,hn] using hh
        | child k=>exact hh
        | work=>exact hh
  rw [he] at ht;exact ht
theorem encoded (p:Polynomial ℕ) (raw:List Bool):
    let L:=p.natDegree+1
    let v:=UnaryHornerCircuit.evalFrom gates 0 (CompactWidthHorner.seed p L raw.length)
    ∃ t≤2*raw.length+3+L+UnaryHornerCircuit.priceFrom gates 0 (CompactWidthHorner.seed p L raw.length)+2,
      Ticks (TM2.step (machine p)) t (initial L raw) (frame none raw v) ∧
      (frame (none:Option (Phase L)) raw v).stk (width L)=List.replicate (p.eval raw.length) false:=by
  intro L v
  have h1:=count_run p L raw
  obtain ⟨t,hT,h2,hW⟩:=CompactWidthSeed.encoded p raw.length
  obtain ⟨s,ht,hp,hf⟩:=halt_to_next (calcLayout L) Phase.calc (fun _=>.done)
    (CompactWidthSeed.machine p) (machine p) (fun _=>rfl) h2
    (b:=frame (some (.calc (CompactWidthSeed.phaseAt L 0))) raw (fun i=>if i=sizeKey L then raw.length else 0))
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have hs:s=(frame (some .done) raw v).stk:=by
    funext k
    cases k with
    | raw=>exact hf .raw (by intro k;cases k <;> simp [calcLayout])
    | rev=>exact hf .rev (by intro k;cases k <;> simp [calcLayout])
    | «calc» k=>have hh:=congrFun hp k;change List.map id _=_ at hh;rw [List.map_id] at hh;exact hh
  rw [hs] at ht
  have h3:TM2.step (machine p) (frame (some .done) raw v)=some (frame none raw v):=rfl
  change t≤L+UnaryHornerCircuit.priceFrom gates 0 (CompactWidthHorner.seed p L raw.length)+1 at hT
  exact ⟨_,by omega,ticks_join (ticks_join h1 ht) (ticks_one h3),hW⟩
theorem encoded_width (d:ℕ) (raw:List Bool):
    let p:=CompactIngress.widthPoly (d+2)
    let L:=p.natDegree+1
    let v:=UnaryHornerCircuit.evalFrom gates 0 (CompactWidthHorner.seed p L raw.length)
    ∃ t≤2*raw.length+3+L+UnaryHornerCircuit.priceFrom gates 0 (CompactWidthHorner.seed p L raw.length)+2,
      Ticks (TM2.step (machine p)) t (initial L raw) (frame none raw v) ∧
      (frame (none:Option (Phase L)) raw v).stk (width L)=List.replicate (2*RawArithmeticBudget.P_common (d+2) raw.length+1) false:=by
  intro p L v
  simpa only [p,CompactIngress.widthPoly_eval] using encoded p raw
end SharpSparseBases.Algorithm.Binary.CompactWidthCompute

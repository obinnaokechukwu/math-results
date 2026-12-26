module
public import SharpSparseBases.AlgorithmMachineCompactWidthCompute
public import SharpSparseBases.AlgorithmMachineCompactIngressFields
public import SharpSparseBases.AlgorithmMachineCompactIngressClock
public import SharpSparseBases.AlgorithmMachineCompactPadSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactIngressMachine
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open SharpSparseBases.Algorithm
open CompactIngress CompactWidthHorner
inductive Bank (L:ℕ) | compute (b:CompactWidthCompute.Bank L) | pad (b:CompactPad.Bank) deriving DecidableEq,Fintype
inductive Phase (K L:ℕ) | compute (p:CompactWidthCompute.Phase L) | pad (p:CompactPad.Phase K) | done deriving DecidableEq,Fintype
abbrev Alphabet {L:ℕ} (_:Bank L):Type:=Bool
abbrev Cfg (K L:ℕ):=TM2.Cfg (@Alphabet L) (Phase K L) (Option Bool)
abbrev Stmt (K L:ℕ):=TM2.Stmt (@Alphabet L) (Phase K L) (Option Bool)
def computeLayout (L:ℕ):Layout (CompactWidthCompute.Alphabet L) (@Alphabet L):=
 ⟨⟨Bank.compute,fun _ _ e=>Bank.compute.inj e⟩,fun _=>Equiv.refl Bool⟩
def padSlot (L:ℕ):CompactPad.Bank→Bank L
 | .stream=>.compute .raw
 | .width=>.compute (CompactWidthCompute.width L)
 | k=>.pad k
def padLayout (L:ℕ):Layout CompactPad.Alphabet (@Alphabet L):=
 ⟨⟨padSlot L,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (p:Polynomial ℕ) {K L:ℕ}:Phase K L→Stmt K L
 | .compute q=>relocate (computeLayout L) Phase.compute (fun _=>.pad (CompactPad.headerAt K 0)) (CompactWidthCompute.machine p q)
 | .pad q=>relocate (padLayout L) Phase.pad (fun _=>.done) (CompactPad.machine q)
 | .done=>.halt
def initial (K L:ℕ) (raw:List Bool):Cfg K L:=⟨some (.compute (.count .scan)),none,fun
 | .compute k=>(CompactWidthCompute.initial L raw).stk k
 | .pad _=>[]⟩
def afterCompute {K L:ℕ} (raw:List Bool) (v:Fin (2*L+2)→ℕ):Cfg K L:=⟨some (.pad (CompactPad.headerAt K 0)),none,fun
 | .compute k=>(CompactWidthCompute.frame none raw v).stk k
 | .pad _=>[]⟩
def output {K L:ℕ} (q:Option (Phase K L)) (out:List Bool) (v:Fin (2*L+2)→ℕ):Cfg K L:=⟨q,none,fun
 | .compute k=>(CompactWidthCompute.frame none [] v).stk k
 | .pad .out=>out
 | .pad _=>[]⟩
theorem compute_run (p:Polynomial ℕ) (K:ℕ) (raw:List Bool):
    let L:=p.natDegree+1
    let v:=UnaryHornerCircuit.evalFrom gates 0 (CompactWidthHorner.seed p L raw.length)
    ∃ t≤2*raw.length+3+L+UnaryHornerCircuit.priceFrom gates 0 (CompactWidthHorner.seed p L raw.length)+2,
      Ticks (TM2.step (machine p)) t (initial K L raw) (afterCompute (K:=K) raw v) ∧
      (afterCompute (K:=K) raw v).stk (padSlot L .width)=List.replicate (p.eval raw.length) false:=by
  intro L v
  obtain ⟨t,hT,h2,hW⟩:=CompactWidthCompute.encoded p raw
  obtain ⟨s,ht,hp,hf⟩:=halt_to_next (computeLayout L) Phase.compute (fun _=>.pad (CompactPad.headerAt K 0))
    (CompactWidthCompute.machine p) (machine p) (fun _=>rfl) h2
    (b:=initial K L raw)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have hs:s=(afterCompute (K:=K) raw v).stk:=by
    funext k
    cases k with
    | compute k=>have hh:=congrFun hp k;change List.map id _=_ at hh;rw [List.map_id] at hh;exact hh
    | pad k=>exact hf (.pad k) (by intro j;cases j <;> simp [computeLayout])
  rw [hs] at ht
  exact ⟨t,hT,ht,hW⟩
theorem pad_run (p:Polynomial ℕ) {K L:ℕ} (w:ℕ) (xs:Fin K→ℕ) (qs:List Recount.Request)
    (v:Fin (2*L+2)→ℕ)
    (hw:v (widthKey L)=w)
    (hh:∀i,(RawPadding.compactWord (xs i)).length≤w)
    (hq:∀r∈qs,∀c∈r,∀x∈c,(RawPadding.compactWord x).length≤w):
    ∃ n≤CompactPad.sourceClock w (CompactPad.sourceInput xs qs).length,
      Ticks (TM2.step (machine p)) n
        (afterCompute (K:=K) (CompactPad.sourceInput xs qs) v)
        (output (some .done) (CompactPad.paddedInput w xs qs) v):=by
  obtain ⟨n,hn,h⟩:=CompactPad.encoded_source w xs qs hh hq
  obtain ⟨s,ht,hp,hf⟩:=halt_to_next (padLayout L) Phase.pad (fun _=>.done)
    CompactPad.machine (machine p) (fun _=>rfl) h
    (b:=afterCompute (CompactPad.sourceInput xs qs) v)
    (by
      refine ⟨rfl,rfl,?_⟩
      funext k;change List.map id _=_;rw [List.map_id]
      cases k <;> try rfl
      change List.replicate (v (widthKey L)) false=List.replicate w false
      rw [hw])
  have hs:s=(output (some (.done:Phase K L)) (CompactPad.paddedInput w xs qs) v).stk:=by
    funext k
    by_cases hk:∃ j,k=padSlot L j
    · obtain ⟨j,rfl⟩:=hk
      have he:=congrFun hp j
      change List.map id _=_ at he
      rw [List.map_id] at he
      cases j <;> try exact he
      change s (padSlot L .width)=List.replicate (v (widthKey L)) false
      rw [hw];exact he
    · have hf':=hf k (fun j e=>hk ⟨j,e⟩)
      cases k with
      | compute k=>cases k with
        | raw=>exact False.elim (hk ⟨.stream,rfl⟩)
        | rev=>exact hf'
        | «calc» k=>exact hf'
      | pad k=>cases k with
        | width=>exact hf'
        | stream=>exact hf'
        | saved=>exact False.elim (hk ⟨.saved,rfl⟩)
        | budget=>exact False.elim (hk ⟨.budget,rfl⟩)
        | len=>exact False.elim (hk ⟨.len,rfl⟩)
        | rev=>exact False.elim (hk ⟨.rev,rfl⟩)
        | out=>exact False.elim (hk ⟨.out,rfl⟩)
  rw [hs] at ht
  exact ⟨n,hn,ht⟩
noncomputable def clock (p:Polynomial ℕ) (S:ℕ):ℕ:=
  2*S+3+(p.natDegree+1)+UnaryHornerCircuit.priceFrom gates 0 (CompactWidthHorner.seed p (p.natDegree+1) S)+2+
    CompactPad.sourceClock (p.eval S) S+1
theorem encoded (p:Polynomial ℕ) {K:ℕ} (xs:Fin K→ℕ) (qs:List Recount.Request)
    (hh:∀i,(RawPadding.compactWord (xs i)).length≤p.eval (CompactPad.sourceInput xs qs).length)
    (hq:∀r∈qs,∀c∈r,∀x∈c,(RawPadding.compactWord x).length≤p.eval (CompactPad.sourceInput xs qs).length):
    let raw:=CompactPad.sourceInput xs qs
    let L:=p.natDegree+1
    let w:=p.eval raw.length
    let v:=UnaryHornerCircuit.evalFrom gates 0 (CompactWidthHorner.seed p L raw.length)
    ∃ t≤clock p raw.length,
      Ticks (TM2.step (machine p)) t (initial K L raw) (output none (CompactPad.paddedInput w xs qs) v):=by
  intro raw L w v
  obtain ⟨t,ht,h1,hW⟩:=compute_run p K raw
  have hv:v (widthKey L)=w:=by
    have e:=congrArg List.length hW
    change (List.replicate (v (widthKey L)) false).length=(List.replicate w false).length at e
    simpa using e
  obtain ⟨n,hn,h2⟩:=pad_run p w xs qs v hv hh hq
  have h3:TM2.step (machine p) (output (some (.done:Phase K L)) (CompactPad.paddedInput w xs qs) v)=
    some (output none (CompactPad.paddedInput w xs qs) v):=rfl
  refine ⟨_,?_,ticks_join (ticks_join h1 h2) (ticks_one h3)⟩
  unfold clock
  change t≤2*raw.length+3+(p.natDegree+1)+UnaryHornerCircuit.priceFrom gates 0 (CompactWidthHorner.seed p (p.natDegree+1) raw.length)+2 at ht
  exact Nat.add_le_add_right (Nat.add_le_add ht hn) 1
theorem clock_poly (p:Polynomial ℕ):CompactIngressClock.BoundedPoly (clock p):=by
  open CompactIngressClock in
  unfold clock CompactPad.sourceClock CompactPad.unitClock RawPadding.factor
  exact add_poly (add_poly (add_poly (add_poly (add_poly (add_poly (mul_poly (const_poly 2) id_poly) (const_poly 3))
      (const_poly (p.natDegree+1))) (width_price_poly p)) (const_poly 2))
      (add_poly (mul_poly (add_poly (add_poly (mul_poly (const_poly 4) (padded_width_poly p)) (const_poly 7))
        (add_poly (mul_poly (const_poly 2) (padded_width_poly p)) (const_poly 3))) id_poly) (const_poly 2))) (const_poly 1)
end SharpSparseBases.Algorithm.Binary.CompactIngressMachine

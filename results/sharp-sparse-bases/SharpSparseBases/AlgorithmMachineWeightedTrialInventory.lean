module
public import SharpSparseBases.AlgorithmMachineDescriptorScalarProvision
public import SharpSparseBases.AlgorithmMachineWeightedTrialPrefixSource
import Mathlib.Tactic

/-! Real unary arithmetic, then paid context and scalar provisioning on the
same original arithmetic pool. Each input owner of the weighted trial
is a physical alias (not a re-rendered word). The three actual projected
tables are preserved and used in their separate source orders. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedTrialInventory
open Turing StackLinker CountedStackCompiler ConditionalTM2
open DescriptorArithmeticCircuit (seed gates values)
abbrev ABank:=UnaryHornerCircuit.Bank 38
abbrev CBank:=DescriptorContextProvision.Bank
abbrev SBank:=DescriptorScalarProvision.Bank
abbrev ISource:=DescriptorInitialPair.Source
inductive Bank | ar (b:ABank) | ctx (b:CBank) | scalar (b:SBank)
  | tableI | tableM | tableY | empty | blankIndex | trial (b:WeightedPrefixJoin.Bank)
  deriving DecidableEq
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase | seed | ar (p:UnaryHornerCircuit.Phase 30) | ctx (p:DescriptorContextProvision.Phase)
 | scalar (p:DescriptorScalarProvision.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def arLayout:Layout (@UnaryHornerCircuit.Alphabet 38) Alphabet:=⟨⟨Bank.ar,fun _ _ h=>Bank.ar.inj h⟩,fun _=>Equiv.refl Bool⟩
def ctxSlot:CBank→Bank
 | .source i=>.ar (.source i)
 | b=>.ctx b
def ctxInv:Bank→CBank
 | .ar (.source i)=>.source i
 | .ctx b=>b
 | _=>.work
theorem ctx_inj:Function.Injective ctxSlot:=Function.LeftInverse.injective (g:=ctxInv) (by intro b;cases b <;> rfl)
def ctxLayout:Layout DescriptorContextProvision.Alphabet Alphabet:=⟨⟨ctxSlot,ctx_inj⟩,fun _=>Equiv.refl Bool⟩
def scalarSlot:SBank→Bank
 | .source i=>.ar (.source i)
 | b=>.scalar b
def scalarInv:Bank→SBank
 | .ar (.source i)=>.source i
 | .scalar b=>b
 | _=>.work
theorem scalar_inj:Function.Injective scalarSlot:=Function.LeftInverse.injective (g:=scalarInv) (by intro b;cases b <;> rfl)
def scalarLayout:Layout DescriptorScalarProvision.Alphabet Alphabet:=⟨⟨scalarSlot,scalar_inj⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
 | .seed=>.push (.ar (.source 7)) (fun _=>false) (.goto fun _=>.ar (UnaryHornerCircuit.entry 0))
 | .ar p=>relocate arLayout Phase.ar (fun _=>.ctx DescriptorContextProvision.start) (UnaryHornerCircuit.machine gates p)
 | .ctx p=>relocate ctxLayout Phase.ctx (fun _=>.scalar DescriptorScalarProvision.start) (DescriptorContextProvision.machine p)
 | .scalar p=>relocate scalarLayout Phase.scalar (fun _=>.done) (DescriptorScalarProvision.machine p)
 | .done=>.halt
def owners (v:Fin 38→ℕ) (c:DescriptorContextProvision.Work→List Bool) (s:DescriptorScalarProvision.Work→List Bool)
    (I M Y:List Bool):Bank→List Bool
 | .ar b=>(UnaryHornerCircuit.cfg none v :UnaryHornerCircuit.Cfg 38 30).stk b
 | .ctx (.child b)=>c b
 | .scalar (.child b)=>s b
 | .tableI=>I | .tableM=>M | .tableY=>Y
 | _=>[]
def cfg (p:Option Phase) (v:Fin 38→ℕ) (c:DescriptorContextProvision.Work→List Bool)
    (s:DescriptorScalarProvision.Work→List Bool) (I M Y:List Bool):Cfg:=⟨p,none,owners v c s I M Y⟩
def rawSeed (R C N B g k:ℕ):Fin 38→ℕ:=Function.update (seed R C N B g k) 7 0
def input (R C N B g k:ℕ) (I M Y:List Bool):Cfg:=cfg (some .seed) (rawSeed R C N B g k) (fun _=>[]) (fun _=>[]) I M Y
def output (R C N B g k:ℕ) (I M Y:List Bool):Cfg:=
  let v:=values R C N B g k
  cfg none v (DescriptorContextProvision.finalWords v) (DescriptorScalarProvision.completed v) I M Y
theorem seed_step (R C N B g k:ℕ) (I M Y:List Bool):
    TM2.step machine (input R C N B g k I M Y)=some (cfg (some (.ar (UnaryHornerCircuit.entry 0))) (seed R C N B g k) (fun _=>[]) (fun _=>[]) I M Y):=by
  simp only [machine,TM2.step,TM2.stepAux,input,cfg,owners]
  congr 1
  congr 1
  funext j
  by_cases hj:j=.ar (.source 7)
  · subst j;rfl
  · rw [Function.update_of_ne hj]
    cases j with
    | ar b=>cases b with
      | source i=>
        have hi:i≠7:=by intro e;subst i;exact hj rfl
        change UnaryHornerGate.tok (rawSeed R C N B g k i)=UnaryHornerGate.tok (seed R C N B g k i)
        rw [rawSeed,Function.update_of_ne hi]
      | _=>rfl
    | ctx b=>cases b <;> rfl
    | scalar b=>cases b <;> rfl
    | _=>rfl
theorem ar_run (R C N B g k:ℕ) (I M Y:List Bool):
    Ticks (TM2.step machine) (UnaryHornerCircuit.priceFrom gates 0 (seed R C N B g k))
      (cfg (some (.ar (UnaryHornerCircuit.entry 0))) (seed R C N B g k) (fun _=>[]) (fun _=>[]) I M Y)
      (cfg (some (.ctx DescriptorContextProvision.start)) (values R C N B g k) (fun _=>[]) (fun _=>[]) I M Y):=by
  have h:=DescriptorArithmeticCircuit.encoded R C N B g k
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next arLayout Phase.ar (fun _=>.ctx DescriptorContextProvision.start)
    (UnaryHornerCircuit.machine gates) machine (fun _=>rfl) h
    (b:=cfg (some (.ar (UnaryHornerCircuit.entry 0))) (seed R C N B g k) (fun _=>[]) (fun _=>[]) I M Y)
    (by refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];rfl)
  have he:z=owners (values R C N B g k) (fun _=>[]) (fun _=>[]) I M Y:=by
    funext b;cases b with
    | ar b=>have e:=congrFun hp b;change (z (.ar b)).map id=_ at e;simpa [owners,UnaryHornerCircuit.cfg] using e
    | ctx b=>cases b <;> exact hf _ (by intro k;change _ ≠ Bank.ar k;simp)
    | scalar b=>cases b <;> exact hf _ (by intro k;change _ ≠ Bank.ar k;simp)
    | _=>exact hf _ (by intro k;change _ ≠ Bank.ar k;simp)
  rw [he] at hz;exact hz
theorem ctx_run (R C N B g k:ℕ) (I M Y:List Bool) (hR:0<R):
    let v:=values R C N B g k
    Ticks (TM2.step machine) (DescriptorContextProvision.price v)
      (cfg (some (.ctx DescriptorContextProvision.start)) v (fun _=>[]) (fun _=>[]) I M Y)
      (cfg (some (.scalar DescriptorScalarProvision.start)) v (DescriptorContextProvision.finalWords v) (fun _=>[]) I M Y):=by
  intro v
  have h:=DescriptorContextProvision.source_run R C N B g k hR
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next ctxLayout Phase.ctx (fun _=>.scalar DescriptorScalarProvision.start)
    DescriptorContextProvision.machine machine (fun _=>rfl) h
    (b:=cfg (some (.ctx DescriptorContextProvision.start)) v (fun _=>[]) (fun _=>[]) I M Y)
    (by refine ⟨rfl,rfl,?_⟩;funext b;cases b <;> change List.map id _=_ <;> rw [List.map_id] <;> rfl)
  have he:z=owners v (DescriptorContextProvision.finalWords v) (fun _=>[]) I M Y:=by
    funext b
    have get (q:CBank):z (ctxSlot q)=DescriptorContextProvision.store v (DescriptorContextProvision.finalWords v) q:=by
      have e:=congrFun hp q;change (z (ctxSlot q)).map id=_ at e;simpa using e
    cases b with
    | ar b=>cases b with
      | source i=>exact get (.source i)
      | _=>exact hf _ (by intro q;cases q <;> simp [ctxLayout,ctxSlot])
    | ctx b=>cases b with
      | source i=>exact hf _ (by intro q;cases q <;> simp [ctxLayout,ctxSlot])
      | child q=>exact get (.child q)
      | work=>exact get .work
    | scalar b=>cases b <;> exact hf _ (by intro q;cases q <;> simp [ctxLayout,ctxSlot])
    | _=>exact hf _ (by intro q;cases q <;> simp [ctxLayout,ctxSlot])
  rw [he] at hz;exact hz
theorem scalar_run (R C N B g k:ℕ) (I M Y:List Bool) (hR:0<R):
    let v:=values R C N B g k
    Ticks (TM2.step machine) (DescriptorScalarProvision.price v)
      (cfg (some (.scalar DescriptorScalarProvision.start)) v (DescriptorContextProvision.finalWords v) (fun _=>[]) I M Y)
      (cfg (some .done) v (DescriptorContextProvision.finalWords v) (DescriptorScalarProvision.completed v) I M Y):=by
  intro v
  have h:=DescriptorScalarProvision.source_run R C N B g k hR
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next scalarLayout Phase.scalar (fun _=>.done)
    DescriptorScalarProvision.machine machine (fun _=>rfl) h
    (b:=cfg (some (.scalar DescriptorScalarProvision.start)) v (DescriptorContextProvision.finalWords v) (fun _=>[]) I M Y)
    (by refine ⟨rfl,rfl,?_⟩;funext b;cases b <;> change List.map id _=_ <;> rw [List.map_id] <;> rfl)
  have he:z=owners v (DescriptorContextProvision.finalWords v) (DescriptorScalarProvision.completed v) I M Y:=by
    funext b
    have get (q:SBank):z (scalarSlot q)=DescriptorScalarProvision.store v (DescriptorScalarProvision.completed v) q:=by
      have e:=congrFun hp q;change (z (scalarSlot q)).map id=_ at e;simpa using e
    cases b with
    | ar b=>cases b with
      | source i=>exact get (.source i)
      | _=>exact hf _ (by intro q;cases q <;> simp [scalarLayout,scalarSlot])
    | scalar b=>cases b with
      | source i=>exact hf _ (by intro q;cases q <;> simp [scalarLayout,scalarSlot])
      | child q=>exact get (.child q)
      | work=>exact get .work
    | ctx b=>cases b <;> exact hf _ (by intro q;cases q <;> simp [scalarLayout,scalarSlot])
    | _=>exact hf _ (by intro q;cases q <;> simp [scalarLayout,scalarSlot])
  rw [he] at hz;exact hz
def price (R C N B g k:ℕ):ℕ:=
  let v:=values R C N B g k
  1+UnaryHornerCircuit.priceFrom gates 0 (seed R C N B g k)+DescriptorContextProvision.price v+DescriptorScalarProvision.price v+1
theorem encoded (R C N B g k:ℕ) (I M Y:List Bool) (hR:0<R):
    Ticks (TM2.step machine) (price R C N B g k) (input R C N B g k I M Y) (output R C N B g k I M Y):=by
  have ha:=ticks_join (ticks_one (seed_step R C N B g k I M Y)) (ar_run R C N B g k I M Y)
  have hc:=ticks_join ha (ctx_run R C N B g k I M Y hR)
  have hs:=ticks_join hc (scalar_run R C N B g k I M Y hR)
  have hh:=ticks_join hs (ticks_one (show TM2.step machine (cfg (some .done) (values R C N B g k) (DescriptorContextProvision.finalWords (values R C N B g k)) (DescriptorScalarProvision.completed (values R C N B g k)) I M Y)=some (output R C N B g k I M Y) from rfl))
  exact hh

def sourceSlot:ISource→Bank
 | .empty=>.empty | .sentinel=>.ar (.source 7)
 | .context i=>if i=19 then .blankIndex else .ctx (.child (.context i))
 | .dim i=>.ctx (.child (.dim i))
 | .tableI=>.tableI | .tableM=>.tableM | .tableY=>.tableY
 | .pairCap=>.ctx (.child .pairCap) | .pairQuery=>.ctx (.child .pairQuery)
 | .zeroV=>.scalar (.child .zeroV)
 | .count b=>.scalar (.child (.count b))
 | .index b=>.scalar (.child (.index b))
 | .gkMSB=>.scalar (.child (.msb false)) | .gkLSB=>.scalar (.child (.bin 0))
 | .oneV=>.scalar (.child (.msb true))
def sourceBack:Bank→ISource
 | .ar (.source _)=>.sentinel
 | .blankIndex=>.context 19
 | .ctx (.child (.context i))=>.context i
 | .ctx (.child (.dim i))=>.dim i
 | .ctx (.child .pairCap)=>.pairCap
 | .ctx (.child .pairQuery)=>.pairQuery
 | .tableI=>.tableI | .tableM=>.tableM | .tableY=>.tableY
 | .scalar (.child .zeroV)=>.zeroV
 | .scalar (.child (.count b))=>.count b
 | .scalar (.child (.index b))=>.index b
 | .scalar (.child (.msb b))=>if b then .oneV else .gkMSB
 | .scalar (.child (.bin _))=>.gkLSB
 | _=>.empty
theorem source_back (s:ISource):sourceBack (sourceSlot s)=s:=by
  cases s with
  | context i=>by_cases h:i=19 <;> simp [sourceSlot,sourceBack,h]
  | _=>rfl
noncomputable def trialSlot:WeightedPrefixJoin.Bank→Bank
 | .initial (.source i)=>sourceSlot ((Fintype.equivFin ISource).symm i)
 | .remaining=>.scalar (.child .remaining)
 | .index=>.scalar (.child .totalIndex)
 | .den=>.scalar (.child (.ones .out))
 | b=>.trial b
noncomputable def trialBack:Bank→WeightedPrefixJoin.Bank
 | .trial b=>b
 | .scalar (.child .remaining)=>.remaining
 | .scalar (.child .totalIndex)=>.index
 | .scalar (.child (.ones .out))=>.den
 | b=>.initial (.source (DescriptorInitialPair.sources (sourceBack b)))
theorem trial_source_back (s:ISource):trialBack (sourceSlot s)=.initial (.source (DescriptorInitialPair.sources s)):=by
  cases s with
  | context i=>by_cases h:i=19 <;> simp [sourceSlot,trialBack,sourceBack,h]
  | _=>rfl
theorem trial_inj:Function.Injective trialSlot:=by
  apply Function.LeftInverse.injective (g:=trialBack)
  intro j
  cases j with
  | initial b=>cases b with
    | source i=>
      change trialBack (sourceSlot ((Fintype.equivFin ISource).symm i))=.initial (.source i)
      rw [trial_source_back]
      change WeightedPrefixJoin.Bank.initial (.source ((Fintype.equivFin ISource) ((Fintype.equivFin ISource).symm i)))=_
      rw [Equiv.apply_symm_apply]
    | _=>rfl
  | _=>rfl
noncomputable def trialLayout:Layout WeightedPrefixJoin.Alphabet Alphabet:=⟨⟨trialSlot,trial_inj⟩,fun _=>Equiv.refl Bool⟩
open DescriptorRanks DescriptorCanonicalRanks
theorem counts_exact {R C N B:ℕ} (g k:ℕ) (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q):
    let v:=values R C N B g k
    v 17=DescriptorInitialPair.countJ R B N hR hP ∧ v 19=(pairs R C hK).length ∧
    v 37=DescriptorInitialPair.countJ R B N hR hP+(pairs R C hK).length:=by
  intro v
  have hr:0<R:=by simpa [hitRad] using hR 0
  have hb:0<B:=by simpa [penaltyRad] using hP 2
  have hn:0<N:=by simpa [penaltyRad] using hP 0
  have hc:0<C:=by simpa [pairedRad] using hK 2
  have h1: (hits R hR).length=R:=by simp [hits,DescriptorEnumeration.tuples,hit_capacity R hr]
  have h2: (penalties R B N hP).length=R*B*B*N*N:=by simp [penalties,DescriptorEnumeration.tuples,penalty_capacity R B N hr hb hn]
  have h3: (pairs R C hK).length=C*R*R:=by simp [pairs,DescriptorEnumeration.tuples,paired_capacity R C hr hc]
  rw [show v=DescriptorArithmeticCircuit.expected R C N B g k from DescriptorArithmeticCircuit.values_exact R C N B g k]
  simp [DescriptorArithmeticCircuit.expected,DescriptorInitialPair.countJ,h1,h2,h3]
  constructor
  · ring
  · constructor
    · ring
    · ring
theorem source_view {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ) (hy:y.val=0) (hc:c.val=0)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q):
    let w:=DescriptorInitialPair.sourceWords I marks y c g k hR hP hK
    ∀ s,(output R C N B g k (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks)).stk (sourceSlot s)=w s:=by
  intro w s
  let v:=values R C N B g k
  have hV:v 34=RawScoreLoop.initialWidth R C N B g k:=(DescriptorArithmeticCircuit.exact_widths R C N B g k).2.2.1
  have h7:v 7=1:=by rw [show v=DescriptorArithmeticCircuit.expected R C N B g k from DescriptorArithmeticCircuit.values_exact R C N B g k];rfl
  have hg:v 36=g*k:=(DescriptorArithmeticCircuit.exact_widths R C N B g k).2.2.2.2.2.1
  obtain ⟨hJ,hK',hT⟩:=counts_exact g k hR hP hK
  change v 17=DescriptorInitialPair.countJ R B N hR hP at hJ
  change v 19=(pairs R C hK).length at hK'
  change v 37=DescriptorInitialPair.countJ R B N hR hP+(pairs R C hK).length at hT
  have hcontext:=DescriptorContextProvision.context_source (B:=B) (N:=N) g k y c hy hc
  have hpair:=DescriptorContextProvision.pair_source R C N B g k
  cases s with
  | empty | tableI | tableM | tableY=>rfl
  | sentinel=>change List.replicate (v 7) false=[false];rw [h7];rfl
  | context i=>
    by_cases hi:i=19
    · subst i;rfl
    · have hs:sourceSlot (.context i)=.ctx (.child (.context i)):=by simp [sourceSlot,hi]
      rw [hs]
      change DescriptorContextProvision.finalWords v (.context i)=PenaltySourceState.blank y c k ([]:List (ColumnToken B N)) (RawScoreLoop.initialWidth R C N B g k) 0 i
      rw [hcontext i]
      unfold PenaltySourceState.blank
      rw [Function.update_of_ne hi,Function.update_of_ne hi]
      rfl
  | dim i=>exact DescriptorContextProvision.dims_source R C N B g k i
  | pairCap=>exact hpair.1
  | pairQuery=>exact hpair.2
  | zeroV=>change DescriptorScalarProvision.completed v .zeroV=List.replicate _ false;rw [DescriptorScalarProvision.scalar_zero,hV];rfl
  | count b=>
    cases b
    · change DescriptorScalarProvision.completed v (.count false)=List.replicate _ false;rw [DescriptorScalarProvision.scalar_counts];simpa [DescriptorContextProvision.tok] using congrArg (fun n=>List.replicate n false) hJ
    · change DescriptorScalarProvision.completed v (.count true)=List.replicate _ false;rw [DescriptorScalarProvision.scalar_counts];simpa [DescriptorContextProvision.tok] using congrArg (fun n=>List.replicate n false) hK'
  | index b=>
    cases b
    · change DescriptorScalarProvision.completed v (.index false)=List.replicate _ false;rw [DescriptorScalarProvision.scalar_indices];simpa [DescriptorContextProvision.tok] using congrArg (fun n=>List.replicate (n-1) false) hJ
    · change DescriptorScalarProvision.completed v (.index true)=List.replicate _ false;rw [DescriptorScalarProvision.scalar_indices];simpa [DescriptorContextProvision.tok] using congrArg (fun n=>List.replicate (n-1) false) hK'
  | gkMSB=>change DescriptorScalarProvision.completed v (.msb false)=_;rw [DescriptorScalarProvision.scalar_msb,hV,hg];rfl
  | gkLSB=>change DescriptorScalarProvision.completed v (.bin 0)=_;rw [DescriptorScalarProvision.scalar_gk,hV,hg];rfl
  | oneV=>change DescriptorScalarProvision.completed v (.msb true)=_;rw [DescriptorScalarProvision.scalar_msb,hV];rfl

theorem trial_view {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ) (hy:y.val=0) (hc:c.val=0)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q):
    let wI:=DescriptorInitialPair.sourceWords I marks y c g k hR hP hK
    let wP:=DescriptorPrefixInput.source I marks y c g k hR hP hK
    project trialLayout (output R C N B g k (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) (CellMarkPenalty.table marks)).stk=
      (WeightedTrialPrefix.input wI (wP .remaining) (wP .idx) (wP .den)).stk:=by
  intro wI wP
  let v:=values R C N B g k
  obtain ⟨hJ,hK',hT⟩:=counts_exact g k hR hP hK
  change v 17=DescriptorInitialPair.countJ R B N hR hP at hJ
  change v 19=(pairs R C hK).length at hK'
  change v 37=DescriptorInitialPair.countJ R B N hR hP+(pairs R C hK).length at hT
  have h3:v 3=B:=by rw [show v=DescriptorArithmeticCircuit.expected R C N B g k from DescriptorArithmeticCircuit.values_exact R C N B g k];rfl
  have hV:v 34=PrefixSelect.integerCandidateWidth R C N B g k:=(DescriptorArithmeticCircuit.exact_widths R C N B g k).2.2.1
  have h20:v 20=RawArgmax.termCount R C N B:=(DescriptorArithmeticCircuit.exact_widths R C N B g k).2.1
  have hpos:0<v 34:=by rw [hV];unfold PrefixSelect.integerCandidateWidth clearedWidth;omega
  funext j
  change List.map id _=_
  rw [List.map_id]
  cases j with
  | initial b=>cases b with
    | source i=>exact source_view I marks y c g k hy hc hR hP hK ((Fintype.equivFin ISource).symm i)
    | _=>rfl
  | remaining=>
    change DescriptorScalarProvision.completed v .remaining=List.replicate (B-1) false
    rw [DescriptorScalarProvision.scalar_remaining,h3];rfl
  | index=>
    change DescriptorScalarProvision.completed v .totalIndex=List.replicate (DescriptorInitialPair.countJ R B N hR hP+(pairs R C hK).length-1) false
    rw [DescriptorScalarProvision.scalar_totalIndex,hT];rfl
  | den=>
    change DescriptorScalarProvision.completed v (.ones .out)=MultiplierProduct.wire (PrefixSelect.integerCandidateWidth R C N B g k) (List.replicate (RawArgmax.termCount R C N B) 1)
    rw [DescriptorScalarProvision.scalar_den v hpos,hV,h20]
  | _=>rfl
theorem encoded_source {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ) (hy:y.val=0) (hc:c.val=0)
    (hR:∀q,0<hitRad R q) (hP:∀q,0<penaltyRad R B N q) (hK:∀q,0<pairedRad R C q):
    let di:=DenseRowRead.dense I
    let dm:=DenseRowRead.markedDense I marks
    let dy:=CellMarkPenalty.table marks
    let wI:=DescriptorInitialPair.sourceWords I marks y c g k hR hP hK
    let wP:=DescriptorPrefixInput.source I marks y c g k hR hP hK
    Ticks (TM2.step machine) (price R C N B g k) (input R C N B g k di dm dy) (output R C N B g k di dm dy) ∧
      project trialLayout (output R C N B g k di dm dy).stk=(WeightedTrialPrefix.input wI (wP .remaining) (wP .idx) (wP .den)).stk:=by
  exact ⟨encoded R C N B g k _ _ _ (Nat.zero_lt_of_lt y.isLt),trial_view I marks y c g k hy hc hR hP hK⟩
end SharpSparseBases.Algorithm.Binary.WeightedTrialInventory

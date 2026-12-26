module
public import SharpSparseBases.AlgorithmMachineTwoFactorRecord
public import SharpSparseBases.AlgorithmMachineCompactFactor

/-! Full row/pair factor stream producer: physically parses each literal
(kind, prefix multiplicity) record, copies the common unary remaining
budget, generates the actual factor, wraps it and drains the consumed
slot words. The accumulated forward stream is in reverse factor order
as required by the compact DP controller. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFactorRows
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | child (j : TwoFactorLoop.Bank) | raw | save | ell | copyWork | recordWork | agg
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | read (p : CompactRecord.Phase) | prepare (p : LocalRouteCopy.Phase 2)
  | factor (p : TwoFactorLoop.Phase) | wrap (p : TwoFactorRecord.Phase)
  | retire (p : LocalRouteDrain.Phase 4) | endSave | done deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def idx : TwoFactorLoop.Bank:=.inl TwoFactorIteration.index
def cnt : TwoFactorLoop.Bank:=.inl TwoFactorIteration.count
def kindSlot : TwoFactorLoop.Bank:=.inl .kind
def remSlot : TwoFactorLoop.Bank:=.inl .remaining
def outSlot : TwoFactorLoop.Bank:=.inl TwoFactorIteration.outBank
def zeroSlot : TwoFactorLoop.Bank:=.inl (.block (.inr (.inr (.inl .zero))))
def readSlot : CompactRecord.Bank→Bank
  | .source=>.raw | .save=>.save | .first=>.child kindSlot | .second=>.child cnt
def readLayout : Layout CompactRecord.Alphabet Alphabet :=
  ⟨⟨readSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def readNext (r : Reg):Phase:=if r=some true then .prepare (.copy 0 .take) else .endSave
def prepSlot : LocalRouteCopy.Bank 2 2→Bank
  | .source j=>![Bank.ell,.child zeroSlot] j
  | .dest j=>![Bank.child remSlot,.child idx] j
  | .work=>.copyWork
def prepLayout : Layout (LocalRouteCopy.Alphabet (S:=2) (D:=2)) Alphabet :=
  ⟨⟨prepSlot,by intro a b h;cases a <;> cases b <;> first | rfl |
       (rename_i i j;fin_cases i <;> fin_cases j <;> first | rfl | cases h) |
       (rename_i i;fin_cases i <;> cases h)⟩,fun _=>Equiv.refl Bool⟩
def factorLayout : Layout TwoFactorLoop.Alphabet Alphabet :=
  ⟨⟨Bank.child,fun _ _ h=>Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
def wrapSlot : TwoFactorRecord.Bank→Bank
  | .word=>.child outSlot | .work=>.recordWork | .out=>.agg
def wrapLayout : Layout TwoFactorRecord.Alphabet Alphabet :=
  ⟨⟨wrapSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def retireSlot : LocalRouteCopy.Bank 0 4→Bank
  | .source j=>Fin.elim0 j
  | .dest j=>![Bank.child idx,.child cnt,.child kindSlot,.save] j
  | .work=>.copyWork
def retireLayout : Layout (LocalRouteDrain.Alphabet (S:=0) (D:=4)) Alphabet :=
  ⟨⟨retireSlot,by
    intro a b h
    cases a with
    | source i=>exact Fin.elim0 i
    | dest i=>cases b with
      | source j=>exact Fin.elim0 j
      | dest j=>fin_cases i <;> fin_cases j <;> first | rfl | cases h
      | work=>fin_cases i <;> cases h
    | work=>cases b with
      | source j=>exact Fin.elim0 j
      | dest j=>fin_cases j <;> cases h
      | work=>rfl⟩,fun _=>Equiv.refl Bool⟩
def route : Fin 2→Fin 2:=id
def machine : Phase→Stmt
  | .read p=>relocate readLayout Phase.read readNext (CompactRecord.machine p)
  | .prepare p=>relocate prepLayout Phase.prepare (fun _=>.factor (.iteration (.prepare (.copy 0 .take)))) (LocalRouteCopy.machine route p)
  | .factor p=>relocate factorLayout Phase.factor (fun _=>.wrap .reverse) (TwoFactorLoop.machine p)
  | .wrap p=>relocate wrapLayout Phase.wrap (fun _=>.retire (.clear 0)) (TwoFactorRecord.machine p)
  | .retire p=>relocate retireLayout Phase.retire (fun _=>.read .next) (LocalRouteDrain.machine p)
  | .endSave=>.pop .save (fun _ x=>x) (.branch Option.isSome (.goto fun _=>.endSave) (.goto fun _=>.done))
  | .done=>.halt

def childState (w : ℕ) (i rem n kind out : List Bool) : TwoFactorLoop.Bank→List Bool
  | .inl (.block (.inr (.inr (.inl .index))))=>i
  | .inl (.block (.inr (.inl .count)))=>n
  | .inl (.block (.inr (.inr (.inl .zero))))=>bits w 0
  | .inl (.block (.inr (.inr (.inl .one))))=>bits w 1
  | .inl (.block (.inr (.inr (.inl .out))))=>out
  | .inl .remaining=>rem | .inl .kind=>kind | .inl .seed=>(bits w 1).reverse
  | .inl .terminator=>[false] | _=>[]
def owners (w l : ℕ) (i rem n kind out raw save agg : List Bool) : Bank→List Bool
  | .child j=>childState w i rem n kind out j
  | .raw=>raw | .save=>save | .ell=>List.replicate l true | .agg=>agg | _=>[]
def cfg (p : Phase) (r : Reg) (w l : ℕ) (i rem n kind out raw save agg : List Bool):Cfg :=
  ⟨some p,r,owners w l i rem n kind out raw save agg⟩
def start (w l : ℕ) (raw agg : List Bool) : Cfg := cfg (.read .next) none w l [] [] [] [] [] raw [] agg
def output (w l : ℕ) (raw agg : List Bool) : Cfg := ⟨none,none,owners w l [] [] [] [] [] raw [] agg⟩
def columnWire (w : ℕ) (x : TwoPlanList.Kind×ℕ):List Bool := CompactRecord.record x.1.wire (bits w x.2)
def rowsWire (w : ℕ) (xs : List (TwoPlanList.Kind×ℕ)):List Bool := xs.flatMap (columnWire w)++[false]
def factor (l : ℕ) (x : TwoPlanList.Kind×ℕ):Factor :=
  match x.1 with | .first c=>firstMultiplicityFactor l x.2 c | .pair c d=>pairMultiplicityFactor l x.2 c d
theorem child_exact (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) :
    childState w (bits w i) (List.replicate rem true) (bits w n) k.wire out=
      (TwoFactorLoop.input w i rem n k out).stk := by
  funext q
  cases q with
  | inr q=>cases q <;> rfl
  | inl q=>cases q with
    | block q=>cases q with
      | inl q=>rfl
      | inr q=>cases q with
        | inl q=>cases q <;> rfl
        | inr q=>cases q with
          | inr q=>rfl
          | inl q=>cases q <;> rfl
    | _=>rfl
theorem stack_calls (p : Phase):stackCalls (machine p)≤4 := by
  cases p with
  | read p=>rw [machine,relocate_calls];exact (CompactRecord.stack_calls p).trans (by decide)
  | prepare p=>rw [machine,relocate_calls];exact (LocalRouteCopy.stack_calls route p).trans (by decide)
  | factor p=>rw [machine,relocate_calls];exact TwoFactorLoop.stack_calls p
  | wrap p=>rw [machine,relocate_calls];exact (TwoFactorRecord.stack_calls p).trans (by decide)
  | retire p=>rw [machine,relocate_calls];exact (LocalRouteDrain.stack_calls p).trans (by decide)
  | endSave=>decide
  | done=>decide

theorem read_run (w l : ℕ) (x : TwoPlanList.Kind×ℕ) (raw agg : List Bool) :
    Ticks (TM2.step machine) (2*x.1.wire.length+2*w+4)
      (start w l (columnWire w x++raw) agg)
      (cfg (.prepare (.copy 0 .take)) (some true) w l [] [] (bits w x.2) x.1.wire []
        raw (columnWire w x).reverse agg) := by
  have h:=CompactRecord.record_run x.1.wire (bits w x.2) raw [] none
  simp only [List.append_nil,bits_length] at h
  have hr : Related readLayout Phase.read readNext
      (CompactRecord.cfg .next none (columnWire w x++raw) [] [] []) (start w l (columnWire w x++raw) agg) := by
    refine ⟨rfl,rfl,?_⟩
    funext j;change ((start w l (columnWire w x++raw) agg).stk (readSlot j)).map id=_
    rw [List.map_id];cases j <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next readLayout Phase.read readNext CompactRecord.machine machine (fun _=>rfl) h hr
  have hget (j : CompactRecord.Bank) :
      u (readSlot j)=owners w l [] [] (bits w x.2) x.1.wire [] raw (columnWire w x).reverse agg (readSlot j) := by
    have h:=congrFun huv j;change (u (readSlot j)).map id=_ at h;rw [List.map_id] at h;cases j <;> exact h
  have he : u=owners w l [] [] (bits w x.2) x.1.wire [] raw (columnWire w x).reverse agg := by
    funext q
    by_cases hq:∃ j,q=readSlot j
    · obtain ⟨j,rfl⟩:=hq;exact hget j
    · have hf:=huf q (fun j e=>hq ⟨j,e⟩)
      rw [hf]
      cases q with
      | child q=>cases q with
        | inr q=>cases q <;> rfl
        | inl q=>cases q with
          | block q=>cases q with
            | inl q=>rfl
            | inr q=>cases q with
              | inl q=>cases q <;> first | rfl | exact False.elim (hq ⟨.second,rfl⟩)
              | inr q=>cases q with
                | inr q=>rfl
                | inl q=>cases q <;> rfl
          | kind=>exact False.elim (hq ⟨.first,rfl⟩)
          | _=>rfl
      | raw=>exact False.elim (hq ⟨.source,rfl⟩)
      | save=>exact False.elim (hq ⟨.save,rfl⟩)
      | _=>rfl
  subst u
  exact hu

def prepSrc (w l : ℕ) : Fin 2→List Bool:=![List.replicate l true,bits w 0]
theorem prepare_run (w l : ℕ) (x : TwoPlanList.Kind×ℕ) (raw save agg : List Bool) :
    Ticks (TM2.step machine) (LocalRouteCopy.priceFrom route 0 (prepSrc w l))
      (cfg (.prepare (.copy 0 .take)) (some true) w l [] [] (bits w x.2) x.1.wire [] raw save agg)
      (cfg (.factor (.iteration (.prepare (.copy 0 .take)))) none w l (bits w 0) (List.replicate l true)
        (bits w x.2) x.1.wire [] raw save agg) := by
  have h:=LocalRouteCopy.encoded_from route (0:Fin 2) (prepSrc w l) (fun _=>[]) (some true)
  have hr : Related prepLayout Phase.prepare (fun _=>.factor (.iteration (.prepare (.copy 0 .take))))
      (LocalRouteCopy.cfg (some (.copy 0 .take)) (some true) (prepSrc w l) (fun _=>[]))
      (cfg (.prepare (.copy 0 .take)) (some true) w l [] [] (bits w x.2) x.1.wire [] raw save agg) := by
    refine ⟨rfl,rfl,?_⟩
    funext j;change ((owners w l [] [] (bits w x.2) x.1.wire [] raw save agg) (prepSlot j)).map id=_
    rw [List.map_id];cases j with
    | source j=>fin_cases j <;> rfl
    | dest j=>fin_cases j <;> rfl
    | work=>rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next prepLayout Phase.prepare (fun _=>.factor (.iteration (.prepare (.copy 0 .take))))
    (LocalRouteCopy.machine route) machine (fun _=>rfl) h hr
  let dest:=owners w l (bits w 0) (List.replicate l true) (bits w x.2) x.1.wire [] raw save agg
  have hget (j : LocalRouteCopy.Bank 2 2) : u (prepSlot j)=dest (prepSlot j) := by
    have h:=congrFun huv j;change (u (prepSlot j)).map id=_ at h
    rw [List.map_id] at h
    cases j with
    | source j=>fin_cases j <;> exact h
    | dest j=>simp only [LocalRouteCopy.owners,List.append_nil] at h;fin_cases j <;> exact h
    | work=>exact h
  have he : u=dest := by
    funext q
    by_cases hq:∃ j,q=prepSlot j
    · obtain ⟨j,rfl⟩:=hq;exact hget j
    · have hf:=huf q (fun j e=>hq ⟨j,e⟩)
      rw [hf]
      cases q with
      | child q=>cases q with
        | inr q=>cases q <;> rfl
        | inl q=>cases q with
          | block q=>cases q with
            | inl q=>rfl
            | inr q=>cases q with
              | inl q=>cases q <;> rfl
              | inr q=>cases q with
                | inr q=>rfl
                | inl q=>cases q <;> first | rfl | exact False.elim (hq ⟨.dest 1,rfl⟩)
          | remaining=>exact False.elim (hq ⟨.dest 0,rfl⟩)
          | _=>rfl
      | _=>rfl
  subst u
  exact hu


theorem factor_run (w l : ℕ) (x : TwoPlanList.Kind×ℕ) (raw save agg : List Bool)
    (hw : 0<w) (hf : x.2+l<2^w)
    (hFit : ∀ j≤l, factorialWeight l j<2^w ∧
      factorialWeight l j*(x.2+j)<2^w ∧ factorialWeight l j*(x.2+j)*(x.2+j)<2^w) :
    ∃ t ≤ TwoFactorLoop.loopBound w l l x.1,Ticks (TM2.step machine) t
      (cfg (.factor (.iteration (.prepare (.copy 0 .take)))) none w l (bits w 0) (List.replicate l true)
        (bits w x.2) x.1.wire [] raw save agg)
      (cfg (.wrap .reverse) none w l (bits w l) [] (bits w (x.2+l)) x.1.wire
        (CompactEntry.factorWire w w (factor l x)).reverse raw save agg) := by
  obtain ⟨t,ht,h⟩:=TwoFactorLoop.encoded_factor w l x.2 x.1 [] hw hf hFit
  have hr : Related factorLayout Phase.factor (fun _=>.wrap .reverse)
      (TwoFactorLoop.input w 0 l x.2 x.1 [])
      (cfg (.factor (.iteration (.prepare (.copy 0 .take)))) none w l (bits w 0) (List.replicate l true)
        (bits w x.2) x.1.wire [] raw save agg) := by
    refine ⟨rfl,rfl,?_⟩
    funext j;change ((childState w (bits w 0) (List.replicate l true) (bits w x.2) x.1.wire []) j).map id=_
    rw [List.map_id,child_exact]
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next factorLayout Phase.factor (fun _=>.wrap .reverse)
    TwoFactorLoop.machine machine (fun _=>rfl) h hr
  have hc:=child_exact w l 0 (x.2+l) x.1 (CompactEntry.factorWire w w (factor l x)).reverse
  have he : u=owners w l (bits w l) [] (bits w (x.2+l)) x.1.wire
        (CompactEntry.factorWire w w (factor l x)).reverse raw save agg := by
    funext q
    cases q with
    | child q=>
      have h:=congrFun huv q;change (u (.child q)).map id=_ at h
      rw [List.map_id] at h
      rw [show owners w l (bits w l) [] (bits w (x.2+l)) x.1.wire
        (CompactEntry.factorWire w w (factor l x)).reverse raw save agg (.child q)=
          childState w (bits w l) (List.replicate 0 true) (bits w (x.2+l)) x.1.wire
            (CompactEntry.factorWire w w (factor l x)).reverse q by rfl]
      rw [hc]
      simp only [List.append_nil] at h
      change u (.child q)=TwoFactorLoop.owners w l 0 (x.2+l) x.1 (CompactEntry.factorWire w w (factor l x)).reverse [] q at h ⊢
      exact h
    | _=>apply huf;intro j h;cases h
  subst u
  exact ⟨t,ht,hu⟩

theorem wrap_run (w l : ℕ) (x : TwoPlanList.Kind×ℕ) (raw save agg : List Bool) :
    Ticks (TM2.step machine) (2*(CompactEntry.factorWire w w (factor l x)).length+3)
      (cfg (.wrap .reverse) none w l (bits w l) [] (bits w (x.2+l)) x.1.wire
        (CompactEntry.factorWire w w (factor l x)).reverse raw save agg)
      (cfg (.retire (.clear 0)) none w l (bits w l) [] (bits w (x.2+l)) x.1.wire []
        raw save (CompactFactor.factorRecord w w (factor l x)++agg)) := by
  let word:=CompactEntry.factorWire w w (factor l x)
  let dest:=owners w l (bits w l) [] (bits w (x.2+l)) x.1.wire [] raw save (CompactFactor.factorRecord w w (factor l x)++agg)
  have h:=TwoFactorRecord.encoded_record word agg none
  have hr : Related wrapLayout Phase.wrap (fun _=>.retire (.clear 0))
      (TwoFactorRecord.cfg .reverse none word.reverse [] agg)
      (cfg (.wrap .reverse) none w l (bits w l) [] (bits w (x.2+l)) x.1.wire word.reverse raw save agg) := by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((owners w l (bits w l) [] (bits w (x.2+l)) x.1.wire word.reverse raw save agg (wrapSlot j))).map id=_
    rw [List.map_id];cases j <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next wrapLayout Phase.wrap (fun _=>.retire (.clear 0))
    TwoFactorRecord.machine machine (fun _=>rfl) h hr
  have hget (j : TwoFactorRecord.Bank) : u (wrapSlot j)=dest (wrapSlot j) := by
    have h:=congrFun huv j;change (u (wrapSlot j)).map id=_ at h
    rw [List.map_id] at h;cases j <;> exact h
  have he : u=dest := by
    funext q
    by_cases hq:∃ j,q=wrapSlot j
    · obtain ⟨j,rfl⟩:=hq;exact hget j
    · have h:=huf q (fun j e=>hq ⟨j,e⟩)
      rw [h]
      cases q with
      | child q=>cases q with
        | inr q=>cases q <;> rfl
        | inl q=>cases q with
          | block q=>cases q with
            | inl q=>rfl
            | inr q=>cases q with
              | inl q=>cases q <;> rfl
              | inr q=>cases q with
                | inr q=>rfl
                | inl q=>cases q <;> first | rfl | exact False.elim (hq ⟨.word,rfl⟩)
          | _=>rfl
      | agg=>exact False.elim (hq ⟨.out,rfl⟩)
      | _=>rfl
  subst u
  exact hu

def retired (w l : ℕ) (x : TwoPlanList.Kind×ℕ) (save : List Bool) : Fin 4→List Bool:=
  ![bits w l,bits w (x.2+l),x.1.wire,save]
theorem retire_run (w l : ℕ) (x : TwoPlanList.Kind×ℕ) (raw save agg : List Bool) :
    Ticks (TM2.step machine) (LocalRouteDrain.priceFrom 0 (retired w l x save))
      (cfg (.retire (.clear 0)) none w l (bits w l) [] (bits w (x.2+l)) x.1.wire [] raw save agg)
      (start w l raw agg) := by
  let src0 : Fin 0→List Bool:=Fin.elim0
  have h:=LocalRouteDrain.encoded_from (0:Fin 4) src0 (retired w l x save) none
  have hr : Related retireLayout Phase.retire (fun _=>.read .next)
      (LocalRouteDrain.cfg (some (.clear 0)) none src0 (retired w l x save))
      (cfg (.retire (.clear 0)) none w l (bits w l) [] (bits w (x.2+l)) x.1.wire [] raw save agg) := by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((owners w l (bits w l) [] (bits w (x.2+l)) x.1.wire [] raw save agg (retireSlot j))).map id=_
    rw [List.map_id]
    cases j with
    | source j=>exact Fin.elim0 j
    | dest j=>fin_cases j <;> rfl
    | work=>rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next retireLayout Phase.retire (fun _=>.read .next)
    LocalRouteDrain.machine machine (fun _=>rfl) h hr
  have hget (j : LocalRouteCopy.Bank 0 4) : u (retireSlot j)=(start w l raw agg).stk (retireSlot j) := by
    have h:=congrFun huv j;change (u (retireSlot j)).map id=_ at h
    rw [List.map_id] at h
    cases j with
    | source j=>exact Fin.elim0 j
    | dest j=>simp only [LocalRouteCopy.owners] at h;fin_cases j <;> exact h
    | work=>exact h
  have he : u=(start w l raw agg).stk := by
    funext q
    by_cases hq:∃ j,q=retireSlot j
    · obtain ⟨j,rfl⟩:=hq;exact hget j
    · have h:=huf q (fun j e=>hq ⟨j,e⟩)
      rw [h]
      cases q with
      | child q=>cases q with
        | inr q=>cases q <;> rfl
        | inl q=>cases q with
          | block q=>cases q with
            | inl q=>rfl
            | inr q=>cases q with
              | inl q=>cases q <;> first | rfl | exact False.elim (hq ⟨.dest 1,rfl⟩)
              | inr q=>cases q with
                | inr q=>rfl
                | inl q=>cases q <;> first | rfl | exact False.elim (hq ⟨.dest 0,rfl⟩)
          | kind=>exact False.elim (hq ⟨.dest 2,rfl⟩)
          | _=>rfl
      | save=>exact False.elim (hq ⟨.dest 3,rfl⟩)
      | _=>rfl
  subst u
  exact hu

def oneBound (w l : ℕ) (x : TwoPlanList.Kind×ℕ) : ℕ :=
   2*x.1.wire.length+2*w+4+LocalRouteCopy.priceFrom route 0 (prepSrc w l)+
   TwoFactorLoop.loopBound w l l x.1+2*(CompactEntry.factorWire w w (factor l x)).length+3+
   LocalRouteDrain.priceFrom 0 (retired w l x (columnWire w x).reverse)
theorem one_column (w l : ℕ) (x : TwoPlanList.Kind×ℕ) (raw agg : List Bool)
    (hw : 0<w) (hf : x.2+l<2^w)
    (hFit : ∀ j≤l, factorialWeight l j<2^w ∧
      factorialWeight l j*(x.2+j)<2^w ∧ factorialWeight l j*(x.2+j)*(x.2+j)<2^w) :
    ∃ t ≤ oneBound w l x,Ticks (TM2.step machine) t
      (start w l (columnWire w x++raw) agg)
      (start w l raw (CompactFactor.factorRecord w w (factor l x)++agg)) := by
  have h:=read_run w l x raw agg
  have hp:=prepare_run w l x raw (columnWire w x).reverse agg
  obtain ⟨t,ht,hf⟩:=factor_run w l x raw (columnWire w x).reverse agg hw hf hFit
  have hw:=wrap_run w l x raw (columnWire w x).reverse agg
  have hr:=retire_run w l x raw (columnWire w x).reverse (CompactFactor.factorRecord w w (factor l x)++agg)
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join (ticks_join h hp) hf) hw) hr⟩
  unfold oneBound
  omega


set_option linter.unusedSimpArgs false in
theorem end_run (w l : ℕ) (raw agg : List Bool) :
    Ticks (TM2.step machine) 5 (start w l (false::raw) agg) (output w l raw agg) := by
  have h:=CompactRecord.record_end raw [] none
  have hr : Related readLayout Phase.read readNext
      (CompactRecord.cfg .next none (false::raw) [] [] []) (start w l (false::raw) agg) := by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((start w l (false::raw) agg).stk (readSlot j)).map id=_
    rw [List.map_id];cases j <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next readLayout Phase.read readNext CompactRecord.machine machine (fun _=>rfl) h hr
  let dest:=owners w l [] [] [] [] [] raw [false] agg
  have hget (j : CompactRecord.Bank) : u (readSlot j)=dest (readSlot j) := by
    have h:=congrFun huv j;change (u (readSlot j)).map id=_ at h
    rw [List.map_id] at h;cases j <;> exact h
  have he : u=dest := by
    funext q
    by_cases hq:∃ j,q=readSlot j
    · obtain ⟨j,rfl⟩:=hq;exact hget j
    · have h:=huf q (fun j e=>hq ⟨j,e⟩)
      rw [h]
      cases q with
      | raw=>exact False.elim (hq ⟨.source,rfl⟩)
      | save=>exact False.elim (hq ⟨.save,rfl⟩)
      | _=>rfl
  subst u
  have h1 : TM2.step machine (cfg .endSave (some false) w l [] [] [] [] [] raw [false] agg)=
      some (cfg .endSave (some false) w l [] [] [] [] [] raw [] agg) := by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
    funext q;cases q <;> rfl
  have h2 : TM2.step machine (cfg .endSave (some false) w l [] [] [] [] [] raw [] agg)=
      some (cfg .done none w l [] [] [] [] [] raw [] agg) := by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
  have h3 : TM2.step machine (cfg .done none w l [] [] [] [] [] raw [] agg)=some (output w l raw agg):=rfl
  exact ticks_join hu (.cons h1 (.cons h2 (.cons h3 (.nil _))))

def rowsBound (w l : ℕ) (xs : List (TwoPlanList.Kind×ℕ)) : ℕ := (xs.map (oneBound w l)).sum+5

theorem encoded_rows (w l : ℕ) (xs : List (TwoPlanList.Kind×ℕ)) (tail agg : List Bool)
    (hw : 0<w) (hFit : ∀ x∈xs, x.2+l<2^w ∧
      ∀ j≤l, factorialWeight l j<2^w ∧
        factorialWeight l j*(x.2+j)<2^w ∧ factorialWeight l j*(x.2+j)*(x.2+j)<2^w) :
    ∃ t ≤ rowsBound w l xs,Ticks (TM2.step machine) t
      (start w l (rowsWire w xs++tail) agg)
      (output w l tail ((xs.reverse.map (factor l)).flatMap (CompactFactor.factorRecord w w)++agg)) := by
  induction xs generalizing agg with
  | nil=>exact ⟨5,by simp [rowsBound],end_run w l tail agg⟩
  | cons x xs ih=>
    have h:=hFit x (by simp)
    obtain ⟨t,ht,h1⟩:=one_column w l x (rowsWire w xs++tail) agg hw h.1 h.2
    obtain ⟨s,hs,h2⟩:=ih (CompactFactor.factorRecord w w (factor l x)++agg) (fun y hy=>hFit y (by simp [hy]))
    have htotal:=ticks_join h1 h2
    refine ⟨t+s,?_,?_⟩
    · simp [rowsBound] at hs ⊢;omega
    · simpa [rowsWire,List.reverse_cons,List.flatMap_append,List.append_assoc] using htotal

theorem encoded_factor_stream (w l : ℕ) (xs : List (TwoPlanList.Kind×ℕ))
    (hw : 0<w) (hFit : ∀ x∈xs, x.2+l<2^w ∧
      ∀ j≤l, factorialWeight l j<2^w ∧
        factorialWeight l j*(x.2+j)<2^w ∧ factorialWeight l j*(x.2+j)*(x.2+j)<2^w) :
    ∃ t ≤ rowsBound w l xs,Ticks (TM2.step machine) t
      (start w l (rowsWire w xs) [false])
      (output w l [] (CompactFactor.factorsWire w w (xs.map (factor l)).reverse)) := by
  obtain ⟨t,ht,h⟩:=encoded_rows w l xs [] [false] hw hFit
  exact ⟨t,ht,by simpa [CompactFactor.factorsWire,List.map_reverse] using h⟩

end SharpSparseBases.Algorithm.Binary.TwoFactorRows

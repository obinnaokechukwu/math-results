module
public import SharpSparseBases.AlgorithmMachineTwoFactorialTerms
public import SharpSparseBases.AlgorithmMachineLocalRouteDrain

/-! Physical preparation and retirement of an actual local factor block.
The static raw kind, counter, remaining budget and seed are copied into
the child using the charged copy controller. Only the four used numeric
scratch words are retired; the block's genuine emitted stream survives. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFactorIteration
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | block (j : TwoFactorialTerms.Bank) | remaining | seed | kind | terminator | work
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | prepare (p : LocalRouteCopy.Phase 5) | block (p : TwoFactorialTerms.Phase)
  | drain (p : LocalRouteDrain.Phase 4) | done deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def index : Bank:=.block (.inr (.inr (.inl .index)))
def count : Bank:=.block (.inr (.inl .count))
def outBank : Bank:=.block (.inr (.inr (.inl .out)))
def prepSource (i : Fin 5) : Bank:=![index,.remaining,.seed,.kind,.terminator] i
def prepTarget (i : Fin 5) : Bank:=![
  .block (.inl (.inl (.emit .word))),.block (.inl (.inl .remaining)),
  .block (.inl (.inr (.inl (.inl .multiplier)))),
  .block (.inr (.inr (.inr ()))),.block (.inl (.inl .out))] i
def clearTarget (i : Fin 4) : Bank:=![
  prepTarget 0,.block (.inr (.inl .weight)),
  .block (.inr (.inl (.mul false .accumulator))),.block (.inr (.inl (.mul true .accumulator)))] i
def prepSlot : LocalRouteCopy.Bank 5 5→Bank
  | .source i=>prepSource i | .dest i=>prepTarget i | .work=>.work
def prepLayout : Layout (LocalRouteCopy.Alphabet (S:=5) (D:=5)) Alphabet :=
  ⟨⟨prepSlot,by intro a b h;cases a <;> cases b <;> first | rfl | (rename_i i j;fin_cases i <;> fin_cases j <;> first | rfl | cases h) | (rename_i i;fin_cases i <;> cases h)⟩,fun _=>Equiv.refl Bool⟩
def blockLayout : Layout TwoFactorialTerms.Alphabet Alphabet := ⟨⟨Bank.block,fun _ _ h=>Bank.block.inj h⟩,fun _=>Equiv.refl Bool⟩
def drainSlot : LocalRouteCopy.Bank 0 4→Bank
  | .source i=>Fin.elim0 i | .dest i=>clearTarget i | .work=>.work
def drainLayout : Layout (LocalRouteDrain.Alphabet (S:=0) (D:=4)) Alphabet :=
  ⟨⟨drainSlot,by
    intro a b h
    cases a with
    | source i=>exact Fin.elim0 i
    | dest i=>
      cases b with
      | source j=>exact Fin.elim0 j
      | dest j=>fin_cases i <;> fin_cases j <;> first | rfl | cases h
      | work=>fin_cases i <;> cases h
    | work=>
      cases b with
      | source j=>exact Fin.elim0 j
      | dest j=>fin_cases j <;> cases h
      | work=>rfl⟩,fun _=>Equiv.refl Bool⟩
def route : Fin 5→Fin 5:=id
def machine : Phase→Stmt
  | .prepare p=>relocate prepLayout Phase.prepare (fun _=>.block (.factorial (.range .next))) (LocalRouteCopy.machine route p)
  | .block p=>relocate blockLayout Phase.block (fun _=>.drain (.clear 0)) (TwoFactorialTerms.machine p)
  | .drain p=>relocate drainLayout Phase.drain (fun _=>.done) (LocalRouteDrain.machine p)
  | .done=>.halt
def liveBlock (w i n : ℕ) (out : List Bool) : TwoFactorialTerms.Bank→List Bool
  | .inr (.inl .count)=>bits w n
  | .inr (.inr (.inl .index))=>bits w i
  | .inr (.inr (.inl .zero))=>bits w 0
  | .inr (.inr (.inl .one))=>bits w 1
  | .inr (.inr (.inl .out))=>out
  | _=>[]
def owners (w rem : ℕ) (k : TwoPlanList.Kind) (s : TwoFactorialTerms.Bank→List Bool) : Bank→List Bool
  | .block j=>s j | .remaining=>List.replicate rem true | .seed=>(bits w 1).reverse
  | .kind=>k.wire | .terminator=>[false] | .work=>[]
def input (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) : Cfg :=
  ⟨some (.prepare (.copy 0 .take)),none,owners w rem k (liveBlock w i n out)⟩
def output (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) : Cfg :=
  ⟨none,none,owners w rem k (liveBlock w i n out)⟩
def prepared (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) : Bank→List Bool :=
  owners w rem k (TwoFactorialTerms.input w w i rem n out k.wire).stk
def src (w i rem : ℕ) (k : TwoPlanList.Kind) : Fin 5→List Bool :=
  ![bits w i,List.replicate rem true,(bits w 1).reverse,k.wire,[false]]
def retired (w i rem n : ℕ) : Fin 4→List Bool :=
  ![bits w (i+rem),bits w (factorialWeight (i+rem) i),bits w (factorialWeight (i+rem) i*n),
    bits w (factorialWeight (i+rem) i*n*n)]
theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | prepare p=>rw [machine,relocate_calls];exact (LocalRouteCopy.stack_calls route p).trans (by decide)
  | block p=>rw [machine,relocate_calls];exact TwoFactorialTerms.stack_calls p
  | drain p=>rw [machine,relocate_calls];exact (LocalRouteDrain.stack_calls p).trans (by decide)
  | done=>decide

private theorem prep_src (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) (j : Fin 5) :
    (input w i rem n k out).stk (prepSource j)=src w i rem k j := by fin_cases j <;> rfl
private theorem prep_dest_empty (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) (j : Fin 5) :
    (input w i rem n k out).stk (prepTarget j)=[] := by fin_cases j <;> rfl
private theorem prepared_src (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) (j : Fin 5) :
    prepared w i rem n k out (prepSource j)=src w i rem k j := by fin_cases j <;> rfl
private theorem prepared_dest (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) (j : Fin 5) :
    prepared w i rem n k out (prepTarget j)=src w i rem k j := by fin_cases j <;> rfl
private theorem prepared_frame (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) (q : Bank)
    (hq : ∀ i, q≠prepTarget i) :
    prepared w i rem n k out q=(input w i rem n k out).stk q := by
  cases q with
  | block q=>
    cases q with
    | inl q=>
      cases q with
      | inl q=>cases q with
        | emit q=>cases q <;> first | rfl | exact False.elim (hq 0 rfl)
        | remaining=>exact False.elim (hq 1 rfl)
        | out=>exact False.elim (hq 4 rfl)
        | _=>rfl
      | inr q=>cases q with
        | inr q=>rfl
        | inl q=>cases q with
          | inr q=>cases q <;> rfl
          | inl q=>cases q <;> first | rfl | exact False.elim (hq 2 rfl)
    | inr q=>cases q with
      | inl q=>cases q <;> first | rfl | (rename_i side q;cases side <;> cases q <;> rfl)
      | inr q=>cases q with
        | inr q=>exact False.elim (hq 3 rfl)
        | inl q=>cases q <;> rfl
  | _=>rfl

theorem prepare_run (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) :
    Ticks (TM2.step machine) (LocalRouteCopy.priceFrom route 0 (src w i rem k))
      (input w i rem n k out)
      ⟨some (.block (.factorial (.range .next))),none,prepared w i rem n k out⟩ := by
  have h:=LocalRouteCopy.encoded_from route (0:Fin 5) (src w i rem k) (fun _=>[]) none
  have hr : Related prepLayout Phase.prepare (fun _=>.block (.factorial (.range .next)))
      (LocalRouteCopy.cfg (some (.copy 0 .take)) none (src w i rem k) (fun _=>[]))
      (input w i rem n k out) := by
    refine ⟨rfl,rfl,?_⟩
    funext j;change ((input w i rem n k out).stk (prepSlot j)).map id=_
    rw [List.map_id];cases j with
    | source j=>exact prep_src w i rem n k out j
    | dest j=>exact prep_dest_empty w i rem n k out j
    | work=>rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next prepLayout Phase.prepare (fun _=>.block (.factorial (.range .next)))
    (LocalRouteCopy.machine route) machine (fun _=>rfl) h hr
  have hget (j : LocalRouteCopy.Bank 5 5) : u (prepSlot j)=prepared w i rem n k out (prepSlot j) := by
    have h:=congrFun huv j;change (u (prepSlot j)).map id=_ at h
    rw [List.map_id] at h
    cases j with
    | source j=>exact h.trans (prepared_src w i rem n k out j).symm
    | dest j=>simp [LocalRouteCopy.owners,route] at h;exact h.trans (prepared_dest w i rem n k out j).symm
    | work=>exact h
  have he : u=prepared w i rem n k out := by
    funext q
    by_cases hq : ∃ j, q=prepSlot j
    · obtain ⟨j,rfl⟩:=hq;exact hget j
    · have hf:=huf q (fun j e=>hq ⟨j,e⟩)
      exact hf.trans (prepared_frame w i rem n k out q (fun i e=>hq ⟨.dest i,e⟩)).symm
  subst u
  exact hu

def afterBlock (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) : Bank→List Bool :=
  owners w rem k (TwoFactorialTerms.output w w i rem n out []).stk
private theorem retired_value (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) (j : Fin 4) :
    afterBlock w i rem n k out (clearTarget j)=retired w i rem n j := by fin_cases j <;> rfl
private theorem cleared_val (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) (j : Fin 4) :
    (output w i rem n k out).stk (clearTarget j)=[] := by fin_cases j <;> rfl
private theorem retired_frame (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) (q : Bank)
    (hq : ∀ j, q≠clearTarget j) : afterBlock w i rem n k out q=(output w i rem n k out).stk q := by
  cases q with
  | block q=>
    cases q with
    | inl q=>cases q with
      | inl q=>cases q with
        | emit q=>cases q <;> first | rfl | exact False.elim (hq 0 rfl)
        | _=>rfl
      | inr q=>cases q with
        | inr q=>rfl
        | inl q=>cases q with
          | inr q=>cases q <;> rfl
          | inl q=>cases q <;> rfl
    | inr q=>cases q with
      | inl q=>cases q with
        | weight=>exact False.elim (hq 1 rfl)
        | mul side q=>cases side <;> cases q <;>
            first | rfl | exact False.elim (hq 2 rfl) | exact False.elim (hq 3 rfl)
        | _=>rfl
      | inr q=>cases q with
        | inr q=>rfl
        | inl q=>cases q <;> rfl
  | _=>rfl

theorem drain_run (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) :
    Ticks (TM2.step machine) (LocalRouteDrain.priceFrom 0 (retired w i rem n)+1)
      ⟨some (.drain (.clear 0)),none,afterBlock w i rem n k out⟩ (output w i rem n k out) := by
  let src0 : Fin 0→List Bool:=Fin.elim0
  have h:=LocalRouteDrain.encoded_from (0:Fin 4) src0 (retired w i rem n) none
  have hr : Related drainLayout Phase.drain (fun _=>.done)
      (LocalRouteDrain.cfg (some (.clear 0)) none src0 (retired w i rem n))
      ⟨some (.drain (.clear 0)),none,afterBlock w i rem n k out⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext j;change ((afterBlock w i rem n k out (drainSlot j)).map id)=_
    rw [List.map_id];cases j with
    | source j=>exact Fin.elim0 j
    | dest j=>exact retired_value w i rem n k out j
    | work=>rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next drainLayout Phase.drain (fun _=>.done)
    LocalRouteDrain.machine machine (fun _=>rfl) h hr
  have hget (j : LocalRouteCopy.Bank 0 4) : u (drainSlot j)=(output w i rem n k out).stk (drainSlot j) := by
    have h:=congrFun huv j;change (u (drainSlot j)).map id=_ at h
    rw [List.map_id] at h
    cases j with
    | source j=>exact Fin.elim0 j
    | dest j=>simp [LocalRouteCopy.owners] at h;exact h.trans (cleared_val w i rem n k out j).symm
    | work=>exact h
  have he : u=(output w i rem n k out).stk := by
    funext q
    by_cases hq : ∃ j, q=drainSlot j
    · obtain ⟨j,rfl⟩:=hq;exact hget j
    · have hf:=huf q (fun j e=>hq ⟨j,e⟩)
      exact hf.trans (retired_frame w i rem n k out q (fun i e=>hq ⟨.dest i,e⟩))
  subst u
  have hlast : TM2.step machine ⟨some .done,none,(output w i rem n k out).stk⟩=some (output w i rem n k out):=rfl
  exact ticks_join hu (ticks_one hlast)


def iterationBound (w rem : ℕ) (k : TwoPlanList.Kind) : ℕ :=
  rem*(6*w+11)+3+rem*(20*w^2+21*w+9)+2*w+7+
      (w+2)+(40*w^2+38*w+18+k.wire.length+TwoPlanList.prices w w k.plan)+1+
      LocalRouteCopy.priceFrom route 0 (src w 0 rem k) + (4*w+6)

private theorem src_length (w i rem : ℕ) (k : TwoPlanList.Kind) (j : Fin 5) :
    (src w i rem k j).length=(src w 0 rem k j).length := by fin_cases j <;> simp [src,bits_length]
set_option linter.unusedSimpArgs false in
private theorem prep_price (w i rem : ℕ) (k : TwoPlanList.Kind) :
    LocalRouteCopy.priceFrom route 0 (src w i rem k)=LocalRouteCopy.priceFrom route 0 (src w 0 rem k) := by
  unfold LocalRouteCopy.priceFrom
  simp [route,src_length]
  -- closed finite recursion
  unfold LocalRouteCopy.priceFrom
  simp [route,src_length]
  unfold LocalRouteCopy.priceFrom
  simp [route,src_length]
  unfold LocalRouteCopy.priceFrom
  simp [route,src_length]
  unfold LocalRouteCopy.priceFrom
  simp [route,src_length]
set_option linter.unusedSimpArgs false in
private theorem drain_price (w i rem n : ℕ) :
    LocalRouteDrain.priceFrom 0 (retired w i rem n)+1=4*w+6 := by
  unfold LocalRouteDrain.priceFrom
  simp [retired,bits_length]
  unfold LocalRouteDrain.priceFrom
  simp [retired,bits_length]
  unfold LocalRouteDrain.priceFrom
  simp [retired,bits_length]
  unfold LocalRouteDrain.priceFrom
  simp [retired,bits_length]
  omega

theorem encoded_iteration (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool)
    (hw : 0<w) (hi : i+rem<2^w) (hn : n<2^w)
    (hW : factorialWeight (i+rem) i<2^w)
    (h1 : factorialWeight (i+rem) i*n<2^w)
    (h2 : factorialWeight (i+rem) i*n*n<2^w) :
    ∃ t ≤ iterationBound w rem k,Ticks (TM2.step machine) t (input w i rem n k out)
      (output w i rem n k ((TwoPlanList.wires w w i n (factorialWeight (i+rem) i) k.plan).reverse++out)) := by
  have hp:=prepare_run w i rem n k out
  have hprice:=prep_price w i rem k
  rw [hprice] at hp
  obtain ⟨t,ht,h⟩:=TwoFactorialTerms.encoded_local w w i rem n k out [] hw hi hn hW h1 h2
  simp only [List.append_nil] at h
  have hr : Related blockLayout Phase.block (fun _=>.drain (.clear 0))
      (TwoFactorialTerms.input w w i rem n out k.wire)
      ⟨some (.block (.factorial (.range .next))),none,prepared w i rem n k out⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((TwoFactorialTerms.input w w i rem n out k.wire).stk j).map id=_
    simp
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next blockLayout Phase.block (fun _=>.drain (.clear 0))
    TwoFactorialTerms.machine machine (fun _=>rfl) h hr
  let newout:=(TwoPlanList.wires w w i n (factorialWeight (i+rem) i) k.plan).reverse++out
  have he : u=afterBlock w i rem n k newout := by
    funext q
    cases q with
    | block q=>have h:=congrFun huv q;change (u (.block q)).map id=_ at h
               simpa [afterBlock,owners,newout,TwoFactorialTerms.output] using h
    | _=>apply huf;intro j h;cases h
  subst u
  have hd:=drain_run w i rem n k newout
  rw [drain_price] at hd
  refine ⟨_,?_,ticks_join (ticks_join hp hu) hd⟩
  unfold iterationBound
  omega

end SharpSparseBases.Algorithm.Binary.TwoFactorIteration

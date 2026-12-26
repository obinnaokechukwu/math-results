module
public import SharpSparseBases.AlgorithmMachineTwoFactorIteration

/-! Physical local factor repetition: the remaining unary budget controls
the loop, while both binary counters i and f+i are incremented by the
actual ripple machine. It emits every literal source monomial, not a
supplied list. The factor terminator is physically prepended at retirement. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFactorLoop
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev Bank:=TwoFactorIteration.Bank ⊕ Bool
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | iteration (p : TwoFactorIteration.Phase) | advance
  | inc (side : Bool) (p : UnaryBinary.Phase) | seedCount | done deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def iterLayout : Layout TwoFactorIteration.Alphabet Alphabet :=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def incWord (side : Bool) : Bank:=.inl (if side then TwoFactorIteration.count else TwoFactorIteration.index)
def incSlot (side : Bool) : UnaryBinary.Bank→Bank
  | .word=>incWord side | .count=>.inr false | .work=>.inr true
def incLayout (side : Bool) : Layout UnaryBinary.Alphabet Alphabet :=
  ⟨⟨incSlot side,by intro a b h;cases side <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def incNext : Bool→Phase | false=>.seedCount | true=>.iteration (.prepare (.copy 0 .take))
def machine : Phase→Stmt
  | .iteration p=>relocate iterLayout Phase.iteration (fun _=>.advance) (TwoFactorIteration.machine p)
  | .advance=>.pop (.inl .remaining) (fun _ x=>x) (.branch Option.isSome
     (.push (.inr false) (fun _=>true) (.goto fun _=>.inc false .next))
     (.push (.inl TwoFactorIteration.outBank) (fun _=>false) (.goto fun _=>.done)))
  | .inc side p=>relocate (incLayout side) (Phase.inc side) (fun _=>incNext side) (UnaryBinary.machine p)
  | .seedCount=>.push (.inr false) (fun _=>true) (.goto fun _=>.inc true .next)
  | .done=>.halt
def owners (w i rem n : ℕ) (k : TwoPlanList.Kind) (out token : List Bool) : Bank→List Bool
  | .inl q=>(TwoFactorIteration.output w i rem n k out).stk q
  | .inr false=>token | .inr true=>[]
def cfg (p : Phase) (r : Reg) (w i rem n : ℕ) (k : TwoPlanList.Kind) (out token : List Bool):Cfg :=
  ⟨some p,r,owners w i rem n k out token⟩
def input (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool):Cfg :=
  cfg (.iteration (.prepare (.copy 0 .take))) none w i rem n k out []
def output (w i n : ℕ) (k : TwoPlanList.Kind) (out : List Bool):Cfg :=
  ⟨none,none,owners w i 0 n k out []⟩
theorem stack_calls (p : Phase):stackCalls (machine p)≤4 := by
  cases p with
  | iteration p=>rw [machine,relocate_calls];exact TwoFactorIteration.stack_calls p
  | inc side p=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls p).trans (by decide)
  | advance=>decide
  | seedCount=>decide
  | done=>decide

theorem block_run (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool)
    (hw : 0<w) (hi : i+rem<2^w) (hn : n<2^w)
    (hW : factorialWeight (i+rem) i<2^w)
    (h1 : factorialWeight (i+rem) i*n<2^w)
    (h2 : factorialWeight (i+rem) i*n*n<2^w) :
    ∃ t ≤ TwoFactorIteration.iterationBound w rem k,
      Ticks (TM2.step machine) t (input w i rem n k out)
        (cfg .advance none w i rem n k
          ((TwoPlanList.wires w w i n (factorialWeight (i+rem) i) k.plan).reverse++out) []) := by
  obtain ⟨t,ht,h⟩:=TwoFactorIteration.encoded_iteration w i rem n k out hw hi hn hW h1 h2
  have hr : Related iterLayout Phase.iteration (fun _=>.advance)
      (TwoFactorIteration.input w i rem n k out) (input w i rem n k out) := by
    refine ⟨rfl,rfl,?_⟩
    funext q;change ((TwoFactorIteration.input w i rem n k out).stk q).map id=_;simp
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next iterLayout Phase.iteration (fun _=>.advance)
    TwoFactorIteration.machine machine (fun _=>rfl) h hr
  let newout:=(TwoPlanList.wires w w i n (factorialWeight (i+rem) i) k.plan).reverse++out
  have he : u=owners w i rem n k newout [] := by
    funext j
    cases j with
    | inl j=>have h:=congrFun huv j;change (u (.inl j)).map id=_ at h
             simpa [owners,newout,TwoFactorIteration.output] using h
    | inr j=>cases j <;> exact huf _ (by intro a h;cases h)
  subst u
  exact ⟨t,ht,hu⟩

theorem inc_run (side : Bool) (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool)
    (r : Reg) (hfit : (if side then n else i)+1<2^w) :
    Ticks (TM2.step machine) (2*w+5)
      (cfg (.inc side .next) r w i rem n k out [true])
      (cfg (incNext side) none w (if side then i else i+1) rem (if side then n+1 else n) k out []) := by
  let x:=if side then n else i
  have hx : x+1<2^w:=hfit
  have h:=UnaryBinary.convert_run w x [true] r (by simpa using hx)
  have hr : Related (incLayout side) (Phase.inc side) (fun _=>incNext side)
      (UnaryBinary.cfg .next r [true] (bits w x) [])
      (cfg (.inc side .next) r w i rem n k out [true]) := by
    refine ⟨rfl,rfl,?_⟩
    funext j;change ((owners w i rem n k out [true]) (incSlot side j)).map id=_
    rw [List.map_id];cases side <;> cases j <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next (incLayout side) (Phase.inc side) (fun _=>incNext side)
    UnaryBinary.machine machine (fun _=>rfl) h hr
  have hget (j : UnaryBinary.Bank) :
      u (incSlot side j)=UnaryBinary.owners [] (bits w (x+1)) [] j := by
    have h:=congrFun huv j;change (u (incSlot side j)).map id=_ at h;simpa using h
  let dest:=owners w (if side then i else i+1) rem (if side then n+1 else n) k out []
  have he : u=dest := by
    funext q
    by_cases hq:q=incWord side
    · subst q;cases side <;> exact hget .word
    · cases q with
      | inr q=>
        cases q
        · exact hget .count
        · exact hget .work
      | inl q=>
        have hframe := huf (.inl q) (by intro j;cases j <;> first | exact hq | (intro h;cases h))
        rw [hframe]
        cases side <;> cases q with
        | block j=>
          cases j with
          | inl j=>rfl
          | inr j=>cases j with
            | inl j=>cases j <;> first | rfl | exact False.elim (hq rfl)
            | inr j=>cases j with
              | inr j=>rfl
              | inl j=>cases j <;> first | rfl | exact False.elim (hq rfl)
        | _=>rfl
  subst u
  simpa [Nat.add_assoc,cfg,dest] using hu

set_option linter.unusedSimpArgs false in
theorem advance_run (w i rem n : ℕ) (k : TwoPlanList.Kind) (out : List Bool)
    (hi : i+1<2^w) (hn : n+1<2^w) :
    Ticks (TM2.step machine) (4*w+12)
      (cfg .advance none w i (rem+1) n k out [])
      (input w (i+1) rem (n+1) k out) := by
  have hstep : TM2.step machine (cfg .advance none w i (rem+1) n k out [])=
      some (cfg (.inc false .next) (some true) w i rem n k out [true]) := by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,TwoFactorIteration.output,TwoFactorIteration.owners,
      Function.update,List.replicate_succ]
    funext q;cases q with
    | inr q=>cases q <;> rfl
    | inl q=>cases q <;> rfl
  have h1:=inc_run false w i rem n k out (some true) hi
  have hseed : TM2.step machine (cfg .seedCount none w (i+1) rem n k out [])=
      some (cfg (.inc true .next) none w (i+1) rem n k out [true]) := by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update]
    funext q;cases q with
    | inl q=>rfl
    | inr q=>cases q <;> rfl
  have h2:=inc_run true w (i+1) rem n k out none hn
  have ht:=ticks_join (ticks_join (ticks_join (ticks_one hstep) h1) (ticks_one hseed)) h2
  convert ht using 1
  · omega
  · rfl

set_option linter.unusedSimpArgs false in
theorem finish_run (w i n : ℕ) (k : TwoPlanList.Kind) (out : List Bool) :
    Ticks (TM2.step machine) 2 (cfg .advance none w i 0 n k out [])
      (output w i n k (false::out)) := by
  have h : TM2.step machine (cfg .advance none w i 0 n k out [])=
      some (cfg .done none w i 0 n k (false::out) []) := by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,TwoFactorIteration.output,TwoFactorIteration.owners,Function.update,
      TwoFactorIteration.outBank,TwoFactorIteration.liveBlock]
    funext q;cases q with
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
  have h' : TM2.step machine (cfg .done none w i 0 n k (false::out) [])=
      some (output w i n k (false::out)):=rfl
  exact .cons h (.cons h' (.nil _))


def segment (w l f i count : ℕ) (k : TwoPlanList.Kind) : List Bool :=
  (List.range' i count).flatMap fun j=>TwoPlanList.wires w w j (f+j) (factorialWeight l j) k.plan

set_option linter.unusedSimpArgs false in
theorem iteration_bound_mono (w a b : ℕ) (k : TwoPlanList.Kind) (h : a≤b) :
    TwoFactorIteration.iterationBound w a k≤TwoFactorIteration.iterationBound w b k := by
  have hp (r : ℕ) : LocalRouteCopy.priceFrom TwoFactorIteration.route 0 (TwoFactorIteration.src w 0 r k)=
      2*(2*w+r+k.wire.length+1)+21 := by
    unfold LocalRouteCopy.priceFrom
    simp [TwoFactorIteration.route,TwoFactorIteration.src,bits_length]
    unfold LocalRouteCopy.priceFrom
    simp [TwoFactorIteration.route,TwoFactorIteration.src,bits_length]
    unfold LocalRouteCopy.priceFrom
    simp [TwoFactorIteration.route,TwoFactorIteration.src,bits_length]
    unfold LocalRouteCopy.priceFrom
    simp [TwoFactorIteration.route,TwoFactorIteration.src,bits_length]
    unfold LocalRouteCopy.priceFrom
    simp [TwoFactorIteration.route,TwoFactorIteration.src,bits_length]
    omega
  unfold TwoFactorIteration.iterationBound
  rw [hp,hp]
  gcongr

def loopBound (w l rem : ℕ) (k : TwoPlanList.Kind) : ℕ :=
  (rem+1)*(TwoFactorIteration.iterationBound w l k+4*w+12)+2

theorem encoded_from (w l f i rem : ℕ) (k : TwoPlanList.Kind) (out : List Bool)
    (he : i+rem=l) (hw : 0<w) (hf : f+l<2^w)
    (hFit : ∀ j≤l, factorialWeight l j<2^w ∧
      factorialWeight l j*(f+j)<2^w ∧ factorialWeight l j*(f+j)*(f+j)<2^w) :
    ∃ t ≤ loopBound w l rem k,Ticks (TM2.step machine) t
      (input w i rem (f+i) k out)
      (output w l (f+l) k (false::(segment w l f i (rem+1) k).reverse++out)) := by
  induction rem generalizing i out with
  | zero=>
    have h:=hFit i (by omega)
    obtain ⟨t,ht,hb⟩:=block_run w i 0 (f+i) k out hw (by omega) (by omega)
      (by rw [he]; exact h.1) (by rw [he]; exact h.2.1) (by rw [he]; exact h.2.2)
    let v:= (TwoPlanList.wires w w i (f+i) (factorialWeight l i) k.plan).reverse++out
    rw [he] at hb
    have hdone:=finish_run w i (f+i) k v
    have hf0:=ticks_join hb hdone
    have hc:=iteration_bound_mono w 0 l k (Nat.zero_le _)
    have hil:i=l:=by omega
    refine ⟨t+2,?_,?_⟩
    · unfold loopBound;simp;omega
    · simpa [hil,segment,List.range'_succ,v] using hf0
  | succ rem ih=>
    have h:=hFit i (by omega)
    obtain ⟨t,ht,hb⟩:=block_run w i (rem+1) (f+i) k out hw (by omega) (by omega)
      (by rw [he]; exact h.1) (by rw [he]; exact h.2.1) (by rw [he]; exact h.2.2)
    rw [he] at hb
    let newout:=(TwoPlanList.wires w w i (f+i) (factorialWeight l i) k.plan).reverse++out
    have ha:=advance_run w i rem (f+i) k newout (by omega) (by omega)
    have hnext:(i+1)+rem=l:=by omega
    obtain ⟨u,hu,hr⟩:=ih (i+1) newout hnext
    have hh : f+i+1=f+(i+1):=by omega
    rw [hh] at ha
    have htotal:=ticks_join (ticks_join hb ha) hr
    have hc:=iteration_bound_mono w (rem+1) l k (by omega)
    refine ⟨t+(4*w+12)+u,?_,?_⟩
    · unfold loopBound at hu ⊢
      rw [show rem+1+1=rem+1+1 by rfl,Nat.add_mul,Nat.one_mul]
      omega
    · simpa [segment,List.range'_succ,List.reverse_append,List.append_assoc,newout] using htotal

theorem segment_factor (w l f : ℕ) (k : TwoPlanList.Kind) :
    segment w l f 0 (l+1) k =
      (match k with | .first c=>firstMultiplicityFactor l f c | .pair c d=>pairMultiplicityFactor l f c d).flatMap
        (CompactEntry.monomialWire w w) := by
  unfold segment
  rw [←List.range_eq_range']
  cases k with
  | first c=>
    simp only
    rw [firstMultiplicityFactor_plan,List.flatMap_assoc]
    apply List.flatMap_congr;intro j _;exact TwoFactorialTerms.localWire_exact w w l f j (.first c)
  | pair c d=>
    simp only
    rw [pairMultiplicityFactor_plan,List.flatMap_assoc]
    apply List.flatMap_congr;intro j _;exact TwoFactorialTerms.localWire_exact w w l f j (.pair c d)

theorem encoded_factor (w l f : ℕ) (k : TwoPlanList.Kind) (out : List Bool)
    (hw : 0<w) (hf : f+l<2^w)
    (hFit : ∀ j≤l, factorialWeight l j<2^w ∧
      factorialWeight l j*(f+j)<2^w ∧ factorialWeight l j*(f+j)*(f+j)<2^w) :
    ∃ t ≤ loopBound w l l k,Ticks (TM2.step machine) t (input w 0 l f k out)
      (output w l (f+l) k
        ((CompactEntry.factorWire w w
          (match k with | .first c=>firstMultiplicityFactor l f c | .pair c d=>pairMultiplicityFactor l f c d)).reverse++out)) := by
  obtain ⟨t,ht,h⟩:=encoded_from w l f 0 l k out (by simp) hw hf hFit
  refine ⟨t,ht,?_⟩
  simpa [CompactEntry.factorWire,List.reverse_append,segment_factor] using h

end SharpSparseBases.Algorithm.Binary.TwoFactorLoop

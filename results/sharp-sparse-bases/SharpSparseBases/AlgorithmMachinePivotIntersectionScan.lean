module
public import SharpSparseBases.AlgorithmMachinePivotCellPair
public import SharpSparseBases.AlgorithmMachineLocalAddressPrice
import Mathlib.Tactic
/-! Actual last-coordinate scan of two rows at fixed intermediate tuple.
Each iteration invokes both genuine dense-class lookups, increments the
unary intersection count if both true, and advances the same physical
last-coordinate digit. No supplied row-score or pair results. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotIntersectionScan
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank (K:ℕ) | child (b:PivotCellPair.Bank K) | remaining deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | next | pair (p:PivotCellPair.Phase K) | advance | done deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.next⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
def layout (K:ℕ):Layout (@PivotCellPair.Alphabet K) (@Alphabet K):=
  ⟨⟨Bank.child,fun _ _ h=>Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
def go {K:ℕ} (p:Phase K):Stmt K:=.goto fun _=>p
def machine {K:ℕ} (axis last i:Fin K):Phase K→Stmt K
  | .next=>.pop .remaining (fun _ b=>b) (.branch Option.isSome
      (.load (fun _=>none) (go (.pair (PivotCellPair.start i false)))) (go .done))
  | .pair p=>relocate (layout K) Phase.pair (fun _=>.advance) (PivotCellPair.machine axis i p)
  | .advance=>.push (.child (.child (.addr (.digit last)))) (fun _=>false) (go .next)
  | .done=>.halt
def owners {K:ℕ} (axis:Fin K) (rad digit:Fin K→ℕ) (row:Bool→ℕ) (data:List Bool) (remaining count:ℕ):Bank K→List Bool
  | .child b=>PivotCellPair.owners axis rad digit row data (fun _=>[]) count b
  | .remaining=>List.replicate remaining true
def cfg {K:ℕ} (axis:Fin K) (p:Option (Phase K)) (v:Register) (rad digit:Fin K→ℕ)
    (row:Bool→ℕ) (data:List Bool) (remaining count:ℕ):Cfg K:=
  ⟨p,v,owners axis rad digit row data remaining count⟩

theorem stack_calls {K:ℕ} (axis last i:Fin K) (p:Phase K):stackCalls (machine axis last i p)≤4:=by
  cases p with
  | pair p=>rw [machine,relocate_calls];exact PivotCellPair.stack_calls axis i p
  | _=>simp [machine,go,stackCalls]

set_option linter.unusedSimpArgs false in
theorem nextStep {K:ℕ} (axis last i:Fin K) (rad digit:Fin K→ℕ) (row:Bool→ℕ) (data:List Bool)
    (remaining count:ℕ) (v:Register):
    TM2.step (machine axis last i) (cfg axis (some .next) v rad digit row data (remaining+1) count)=
      some (cfg axis (some (.pair (PivotCellPair.start i false))) none rad digit row data remaining count):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update,List.replicate_succ]
  funext k;cases k <;> rfl

theorem pairRun {K:ℕ} (axis last:Fin K) (hK:0<K) (rad digit:Fin K→ℕ) (row:Bool→ℕ)
    (data:List Bool) (remaining count:ℕ)
    (h:∀b,data[LocalDense.address (List.ofFn rad) (List.ofFn (PivotCellPair.queryDigits axis digit row b))]?.isSome):
    let i:Fin K:=⟨0,hK⟩
    let a:=PivotCellPair.valueAt axis rad digit row data false
    let b:=PivotCellPair.valueAt axis rad digit row data true
    Ticks (TM2.step (machine axis last i))
      (PivotCellPair.lookupClock axis i rad digit row false+PivotCellPair.lookupClock axis i rad digit row true+3)
      (cfg axis (some (.pair (PivotCellPair.start i false))) none rad digit row data remaining count)
      (cfg axis (some .advance) (some b) rad digit row data remaining (count+(a&&b).toNat)):=by
  intro i a b
  have hc:=PivotCellPair.encoded_pair axis hK rad digit row data count h
  have ha:Related (layout K) Phase.pair (fun _=>.advance)
    (PivotCellPair.cfg axis (some (PivotCellPair.start i false)) none rad digit row data (fun _=>[]) count)
    (cfg axis (some (.pair (PivotCellPair.start i false))) none rad digit row data remaining count):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _ = _;rw [List.map_id];rfl
  obtain ⟨t,ht,he,hf⟩:=halt_to_next (layout K) Phase.pair (fun _=>.advance)
    (PivotCellPair.machine axis i) (machine axis last i) (fun _=>rfl) hc ha
  have H:t=owners axis rad digit row data remaining (count+(a&&b).toNat):=by
    funext j;cases j with
    | child k=>have H:=congrFun he k;change List.map id _ = _ at H;rw [List.map_id] at H;exact H
    | remaining=>exact hf _ (by intro k h;cases h)
  rw [H] at ht
  exact ht

def inc {K:ℕ} (last:Fin K) (digit:Fin K→ℕ):Fin K→ℕ:=Function.update digit last (digit last+1)

set_option linter.unusedSimpArgs false in
theorem advanceStep {K:ℕ} (axis last i:Fin K) (hne:last≠axis) (rad digit:Fin K→ℕ)
    (row:Bool→ℕ) (data:List Bool) (remaining count:ℕ) (v:Register):
    TM2.step (machine axis last i) (cfg axis (some .advance) v rad digit row data remaining count)=
      some (cfg axis (some .next) v rad (inc last digit) row data remaining count):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]
  funext k
  cases k with
  | remaining=>rfl
  | child k=>cases k with
    | child k=>cases k with
      | addr k=>cases k with
        | digit j=>by_cases hj:j=last <;> simp_all [owners,PivotCellPair.owners,inc,Function.update,hne,LocalAddressChain.tokens,LocalUnaryAddress.tokens,List.replicate_succ]
        | _=>rfl
      | _=>rfl
    | _=>rfl

def pairBit {K:ℕ} (axis:Fin K) (rad digit:Fin K→ℕ) (row:Bool→ℕ) (data:List Bool):ℕ:=
  (PivotCellPair.valueAt axis rad digit row data false&&PivotCellPair.valueAt axis rad digit row data true).toNat

def scanCount {K:ℕ} (axis last:Fin K) (rad:Fin K→ℕ) (row:Bool→ℕ) (data:List Bool):ℕ→(Fin K→ℕ)→ℕ
  | 0,_=>0
  | m+1,digit=>pairBit axis rad digit row data+scanCount axis last rad row data m (inc last digit)

def advanceDigits {K:ℕ} (last:Fin K) (digit:Fin K→ℕ) (n:ℕ):Fin K→ℕ:=Function.update digit last (digit last+n)

theorem advanceDigits_succ {K:ℕ} (last:Fin K) (digit:Fin K→ℕ) (n:ℕ):
    advanceDigits last (inc last digit) n=advanceDigits last digit (n+1):=by
  funext j;by_cases h:j=last <;> simp [advanceDigits,inc,Function.update,h,Nat.add_comm,Nat.add_left_comm]

theorem oneStage {K:ℕ} (axis last:Fin K) (hne:last≠axis) (hK:0<K) (rad digit:Fin K→ℕ)
    (row:Bool→ℕ) (data:List Bool) (remaining count:ℕ) (v:Register)
    (h:∀b,data[LocalDense.address (List.ofFn rad) (List.ofFn (PivotCellPair.queryDigits axis digit row b))]?.isSome):
    let i:Fin K:=⟨0,hK⟩
    Ticks (TM2.step (machine axis last i))
      (PivotCellPair.lookupClock axis i rad digit row false+PivotCellPair.lookupClock axis i rad digit row true+5)
      (cfg axis (some .next) v rad digit row data (remaining+1) count)
      (cfg axis (some .next) (some (PivotCellPair.valueAt axis rad digit row data true)) rad
        (inc last digit) row data remaining (count+pairBit axis rad digit row data)):=by
  intro i
  have h1:=ticks_one (nextStep axis last i rad digit row data remaining count v)
  have h2:=pairRun axis last hK rad digit row data remaining count h
  have h3:=ticks_one (advanceStep axis last i hne rad digit row data remaining (count+pairBit axis rad digit row data) (some (PivotCellPair.valueAt axis rad digit row data true)))
  change Ticks (TM2.step (machine axis last i)) (PivotCellPair.lookupClock axis i rad digit row false+PivotCellPair.lookupClock axis i rad digit row true+3) _ _ at h2
  have H:=ticks_join (ticks_join h1 h2) h3
  change Ticks (TM2.step (machine axis last i)) (PivotCellPair.lookupClock axis i rad digit row false+PivotCellPair.lookupClock axis i rad digit row true+5) _ _
  convert H using 1; omega


theorem scanRun {K:ℕ} (axis last:Fin K) (hne:last≠axis) (hK:0<K) (rad digit:Fin K→ℕ)
    (row:Bool→ℕ) (data:List Bool) (n count W:ℕ) (v:Register)
    (h:∀k<n,∀b,data[LocalDense.address (List.ofFn rad)
      (List.ofFn (PivotCellPair.queryDigits axis (advanceDigits last digit k) row b))]?.isSome)
    (hW:∀k<n,∀b,PivotCellPair.lookupClock axis ⟨0,hK⟩ rad (advanceDigits last digit k) row b≤W):
    let i:Fin K:=⟨0,hK⟩
    ∃t≤n*(2*W+5),∃reg,Ticks (TM2.step (machine axis last i)) t
      (cfg axis (some .next) v rad digit row data n count)
      (cfg axis (some .next) reg rad (advanceDigits last digit n) row data 0
        (count+scanCount axis last rad row data n digit)):=by
  intro i
  have hzero (dd:Fin K→ℕ):advanceDigits last dd 0=dd:=by funext j;by_cases hj:j=last <;> simp [advanceDigits,Function.update,hj]
  induction n generalizing digit count v with
  | zero=>exact ⟨0,by simp,v,by simpa [scanCount,hzero] using (Ticks.nil (cfg axis (some .next) v rad digit row data 0 count))⟩
  | succ n ih=>
    have h0:∀b,data[LocalDense.address (List.ofFn rad) (List.ofFn (PivotCellPair.queryDigits axis digit row b))]?.isSome:=by
      intro b;simpa [hzero] using h 0 (by omega) b
    have h1:=oneStage axis last hne hK rad digit row data n count v h0
    have hW0 (b:Bool):PivotCellPair.lookupClock axis i rad digit row b≤W:=by simpa [hzero,i] using hW 0 (by omega) b
    have he:∀k,advanceDigits last (inc last digit) k=advanceDigits last digit (k+1):=advanceDigits_succ last digit
    obtain ⟨t,ht,reg,h2⟩:=ih (inc last digit) (count+pairBit axis rad digit row data)
      (some (PivotCellPair.valueAt axis rad digit row data true)) (fun k hk b=>by rw [he];exact h (k+1) (by omega) b)
      (fun k hk b=>by rw [he];exact hW (k+1) (by omega) b)
    refine ⟨PivotCellPair.lookupClock axis i rad digit row false+PivotCellPair.lookupClock axis i rad digit row true+5+t,?_,reg,?_⟩
    · rw [Nat.add_mul,one_mul]
      have hF:=hW0 false;have hT:=hW0 true
      omega
    · rw [scanCount,←Nat.add_assoc,←advanceDigits_succ]
      exact ticks_join h1 h2

set_option linter.unusedSimpArgs false in
theorem nextEnd {K:ℕ} (axis last i:Fin K) (rad digit:Fin K→ℕ) (row:Bool→ℕ)
    (data:List Bool) (count:ℕ) (v:Register):
    TM2.step (machine axis last i) (cfg axis (some .next) v rad digit row data 0 count)=
      some (cfg axis (some .done) none rad digit row data 0 count):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]

theorem encoded_scan {K:ℕ} (axis last:Fin K) (hne:last≠axis) (hK:0<K) (rad digit:Fin K→ℕ)
    (row:Bool→ℕ) (data:List Bool) (n W:ℕ)
    (h:∀k<n,∀b,data[LocalDense.address (List.ofFn rad)
      (List.ofFn (PivotCellPair.queryDigits axis (advanceDigits last digit k) row b))]?.isSome)
    (hW:∀k<n,∀b,PivotCellPair.lookupClock axis ⟨0,hK⟩ rad (advanceDigits last digit k) row b≤W):
    let i:Fin K:=⟨0,hK⟩
    ∃t≤n*(2*W+5)+2,Ticks (TM2.step (machine axis last i)) t
      (cfg axis (some .next) none rad digit row data n 0)
      (cfg axis none none rad (advanceDigits last digit n) row data 0
        (scanCount axis last rad row data n digit)):=by
  intro i
  obtain ⟨t,ht,reg,h1⟩:=scanRun axis last hne hK rad digit row data n 0 W none h hW
  simp only [Nat.zero_add] at h1
  have h2:=ticks_one (nextEnd axis last i rad (advanceDigits last digit n) row data
    (scanCount axis last rad row data n digit) reg)
  have h3:TM2.step (machine axis last i) (cfg axis (some .done) none rad (advanceDigits last digit n) row data 0
    (scanCount axis last rad row data n digit))=
    some (cfg axis none none rad (advanceDigits last digit n) row data 0 (scanCount axis last rad row data n digit)):=rfl
  exact ⟨t+2,by omega,by simpa [Nat.add_assoc] using ticks_join (ticks_join h1 h2) (ticks_one h3)⟩


theorem advanceDigits_zero {K:ℕ} (last:Fin K) (digit:Fin K→ℕ):advanceDigits last digit 0=digit:=by
  funext j;by_cases h:j=last <;> simp [advanceDigits,Function.update,h]

theorem scanCount_eq_sum {K:ℕ} (axis last:Fin K) (rad digit:Fin K→ℕ) (row:Bool→ℕ) (data:List Bool) (n:ℕ):
    scanCount axis last rad row data n digit=
      ((List.range n).map (fun k=>pairBit axis rad (advanceDigits last digit k) row data)).sum:=by
  induction n generalizing digit with
  | zero=>rfl
  | succ n ih=>
    rw [scanCount,ih,List.range_succ_eq_map,List.map_cons,List.sum_cons,advanceDigits_zero,List.map_map]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    simp [advanceDigits_succ]

def pairClockBound (K U size:ℕ):ℕ:=K*((U+1)^K*(2*U+3)+2*U+5)+2*size+11

theorem lookupClock_bound {K:ℕ} (axis:Fin K) (hK:0<K) (rad digit:Fin K→ℕ) (row:Bool→ℕ) (data:List Bool)
    (b:Bool) (U:ℕ) (hr:∀i,rad i≤U) (hd:∀i,digit i≤U) (hb:row b≤U)
    (h:data[LocalDense.address (List.ofFn rad) (List.ofFn (PivotCellPair.queryDigits axis digit row b))]?.isSome):
    PivotCellPair.lookupClock axis ⟨0,hK⟩ rad digit row b≤pairClockBound K U data.length:=by
  let x:=PivotCellPair.queryDigits axis digit row b
  have hdx:∀i,x i≤U:=by
    intro i;by_cases he:i=axis
    · simpa [x,PivotCellPair.queryDigits,Function.update,he] using hb
    · simpa [x,PivotCellPair.queryDigits,Function.update,he] using hd i
  have H:=LocalAddressChain.price_bound ⟨0,hK⟩ 0 U rad x hr hdx
  have haddr:LocalDense.address (List.ofFn rad) (List.ofFn x)<data.length:=by
    by_contra hh
    have he:data[LocalDense.address (List.ofFn rad) (List.ofFn x)]?=none:=List.getElem?_eq_none (by omega)
    rw [he] at h
    contradiction
  simp only [Nat.sub_zero,Nat.zero_add,Nat.one_mul] at H
  unfold PivotCellPair.lookupClock pairClockBound
  change LocalAddressChain.priceFrom ⟨0,hK⟩ 0 rad x+2*LocalDense.address (List.ofFn rad) (List.ofFn x)+11≤_
  omega

end SharpSparseBases.Algorithm.Binary.PivotIntersectionScan

module
public import SharpSparseBases.AlgorithmMachinePivotIntersectionScan
public import SharpSparseBases.AlgorithmMachineCopyWord
public import SharpSparseBases.AlgorithmMachineFieldEmit
import Mathlib.Tactic
/-! Actual row-score table builder for a fixed class, pivot and full
intermediate tuple. A paid scan of every last-column digit computes each
intersection count; the unary score is serialized and last digit
physically drained before the next row digit. No supplied scores. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRowLoop
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank (K:ℕ) | scan (b:PivotIntersectionScan.Bank K) | rows | N | saved | rev | emitRev | emitCount | tail
deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | next | copy (p:CopyWord.Phase) | scan (p:PivotIntersectionScan.Phase K)
  | emit (p:FieldEmit.Phase) | marker | clearLast | incr | done
deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.next⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register

def scanLayout (K:ℕ):Layout (@PivotIntersectionScan.Alphabet K) (@Alphabet K):=
  ⟨⟨Bank.scan,fun _ _ h=>Bank.scan.inj h⟩,fun _=>Equiv.refl Bool⟩
def copySlot {K:ℕ}:CopyWord.Bank→Bank K
  | .source=>.N | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>.scan .remaining
def copyLayout (K:ℕ):Layout CopyWord.Alphabet (@Alphabet K):=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def emitSlot {K:ℕ}:FieldEmit.Bank→Bank K
  | .word=>.scan (.child .count) | .rev=>.emitRev | .count=>.emitCount | .out=>.tail
def emitLayout (K:ℕ):Layout FieldEmit.Alphabet (@Alphabet K):=
  ⟨⟨emitSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def lastBank {K:ℕ} (last:Fin K):Bank K:=.scan (.child (.child (.addr (.digit last))))
def rowBank {K:ℕ}:Bank K:=.scan (.child (.row true))
def go {K:ℕ} (p:Phase K):Stmt K:=.goto fun _=>p
def machine {K:ℕ} (axis last i:Fin K):Phase K→Stmt K
  | .next=>.pop .rows (fun _ b=>b) (.goto fun | some _=>.copy (.read false) | none=>.done)
  | .copy p=>relocate (copyLayout K) Phase.copy (fun _=>.scan .next) (CopyWord.machine p)
  | .scan p=>relocate (scanLayout K) Phase.scan (fun _=>.emit .read) (PivotIntersectionScan.machine axis last i p)
  | .emit p=>relocate (emitLayout K) Phase.emit (fun _=>.marker) (FieldEmit.machine p)
  | .marker=>.push .tail (fun _=>true) (go .clearLast)
  | .clearLast=>.pop (lastBank last) (fun _ b=>b) (.branch Option.isSome (go .clearLast) (go .incr))
  | .incr=>.push rowBank (fun _=>false) (go .next)
  | .done=>.halt
def digitAt {K:ℕ} (last:Fin K) (base:Fin K→ℕ) (y:ℕ):Fin K→ℕ:=Function.update base last y
def rowAt (p x:ℕ):Bool→ℕ:=fun b=>if b then x else p
def owners {K:ℕ} (axis last:Fin K) (rad base:Fin K→ℕ) (p x y:ℕ) (data:List Bool)
    (R N rem score:ℕ) (tail:List Bool):Bank K→List Bool
  | .scan b=>PivotIntersectionScan.owners axis rad (digitAt last base y) (rowAt p x) data rem score b
  | .rows=>List.replicate R true | .N=>List.replicate N true | .tail=>tail | _=>[]
def cfg {K:ℕ} (axis last:Fin K) (pc:Option (Phase K)) (v:Register) (rad base:Fin K→ℕ) (p x y:ℕ)
    (data:List Bool) (R N rem score:ℕ) (tail:List Bool):Cfg K:=
  ⟨pc,v,owners axis last rad base p x y data R N rem score tail⟩
theorem stack_calls {K:ℕ} (axis last i:Fin K) (p:Phase K):stackCalls (machine axis last i p)≤4:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | scan p=>rw [machine,relocate_calls];exact PivotIntersectionScan.stack_calls axis last i p
  | emit p=>rw [machine,relocate_calls];exact (FieldEmit.stack_calls p).trans (by decide)
  | _=>simp [machine,stackCalls,go]
theorem liftExact {J P:Type} [DecidableEq J]
    {h:ℕ}
    (axis last i:Fin h) (e:Layout (fun _:J=>Bool) (@Alphabet h)) (tag:P→Phase h) (finish:Register→Phase h)
    (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
    (code:∀p,machine axis last i (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:J=>Bool) P Register} {v:Register} {s:J→List Bool}
    (ht:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank h→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step (machine axis last i)) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child (machine axis last i) code ht ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht


set_option linter.unusedSimpArgs false in
theorem nextStep {K:ℕ} (axis last i:Fin K) (rad base:Fin K→ℕ) (p x:ℕ) (data:List Bool) (R N:ℕ) (tail:List Bool) (v:Register):
    TM2.step (machine axis last i) (cfg axis last (some .next) v rad base p x 0 data (R+1) N 0 0 tail)=
      some (cfg axis last (some (.copy (.read false))) (some true) rad base p x 0 data R N 0 0 tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update,List.replicate_succ]
  funext k;cases k <;> rfl

theorem copyRun {K:ℕ} (axis last i:Fin K) (rad base:Fin K→ℕ) (p x:ℕ) (data:List Bool) (R N:ℕ) (tail:List Bool):
    Ticks (TM2.step (machine axis last i)) (3*N+4)
      (cfg axis last (some (.copy (.read false))) (some true) rad base p x 0 data R N 0 0 tail)
      (cfg axis last (some (.scan .next)) none rad base p x 0 data R N N 0 tail):=by
  have h:=CopyWord.encoded_forward_copy (List.replicate N true) (some true)
  simp only [List.length_replicate] at h
  apply liftExact axis last i (copyLayout K) Phase.copy (fun _=>.scan .next) CopyWord.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | scan b=>cases b <;> first | rfl | exact (hj .forwardCopy rfl).elim
    | _=>rfl

theorem advanceDigits_zero_to {K:ℕ} (last:Fin K) (base:Fin K→ℕ) (n:ℕ):
    PivotIntersectionScan.advanceDigits last (digitAt last base 0) n=digitAt last base n:=by
  funext j;by_cases h:j=last <;> simp [PivotIntersectionScan.advanceDigits,digitAt,Function.update,h]

def scoreAt {K:ℕ} (axis last:Fin K) (rad base:Fin K→ℕ) (p x N:ℕ) (data:List Bool):ℕ:=
  PivotIntersectionScan.scanCount axis last rad (rowAt p x) data N (digitAt last base 0)

theorem scanRun {K:ℕ} (axis last:Fin K) (hne:last≠axis) (hK:0<K) (rad base:Fin K→ℕ) (p x:ℕ)
    (data:List Bool) (R N W:ℕ) (tail:List Bool)
    (h:∀k<N,∀b,data[LocalDense.address (List.ofFn rad)
      (List.ofFn (PivotCellPair.queryDigits axis (digitAt last base k) (rowAt p x) b))]?.isSome)
    (hW:∀k<N,∀b,PivotCellPair.lookupClock axis ⟨0,hK⟩ rad (digitAt last base k) (rowAt p x) b≤W):
    let i:Fin K:=⟨0,hK⟩
    ∃t≤N*(2*W+5)+2,Ticks (TM2.step (machine axis last i)) t
      (cfg axis last (some (.scan .next)) none rad base p x 0 data R N N 0 tail)
      (cfg axis last (some (.emit .read)) none rad base p x N data R N 0 (scoreAt axis last rad base p x N data) tail):=by
  intro i
  obtain ⟨t,ht,hc⟩:=PivotIntersectionScan.encoded_scan axis last hne hK rad (digitAt last base 0) (rowAt p x) data N W
    (fun k hk b=>by simpa only [advanceDigits_zero_to] using h k hk b)
    (fun k hk b=>by simpa only [advanceDigits_zero_to] using hW k hk b)
  rw [advanceDigits_zero_to] at hc
  refine ⟨t,ht,?_⟩
  apply liftExact axis last i (scanLayout K) Phase.scan (fun _=>.emit .read) (PivotIntersectionScan.machine axis last i) (fun _=>rfl) hc
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _ = _;rw [List.map_id];rfl
  · funext k;change List.map id _ = _;rw [List.map_id];rfl
  · intro j hj;cases j with
    | scan b=>exact (hj b rfl).elim
    | _=>rfl

theorem emitRun {K:ℕ} (axis last i:Fin K) (rad base:Fin K→ℕ) (p x y:ℕ) (data:List Bool) (R N score:ℕ) (tail:List Bool):
    Ticks (TM2.step (machine axis last i)) (3*score+5)
      (cfg axis last (some (.emit .read)) none rad base p x y data R N 0 score tail)
      (cfg axis last (some .marker) none rad base p x y data R N 0 0 (FieldParse.wire (List.replicate score true)++tail)):=by
  have h:=FieldEmit.encoded_field (List.replicate score true) tail none
  simp only [List.length_replicate] at h
  apply liftExact axis last i (emitLayout K) Phase.emit (fun _=>.marker) FieldEmit.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  · intro j hj;cases j with
    | scan b=>cases b with
      | child b=>cases b with
        | count=>exact (hj .word rfl).elim
        | child q=>cases q <;> first | rfl | (rename_i j;cases j <;> rfl)
        | _=>rfl
      | remaining=>rfl
    | tail=>exact (hj .out rfl).elim
    | _=>rfl


set_option linter.unusedSimpArgs false in
theorem markerStep {K:ℕ} (axis last i:Fin K) (rad base:Fin K→ℕ) (p x y:ℕ) (data:List Bool) (R N:ℕ) (tail:List Bool):
    TM2.step (machine axis last i) (cfg axis last (some .marker) none rad base p x y data R N 0 0 tail)=
      some (cfg axis last (some .clearLast) none rad base p x y data R N 0 0 (true::tail)):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem clearStep {K:ℕ} (axis last i:Fin K) (hne:last≠axis) (rad base:Fin K→ℕ)
    (p x y:ℕ) (data:List Bool) (R N:ℕ) (tail:List Bool) (v:Register):
    TM2.step (machine axis last i) (cfg axis last (some .clearLast) v rad base p x (y+1) data R N 0 0 tail)=
      some (cfg axis last (some .clearLast) (some false) rad base p x y data R N 0 0 tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,lastBank,PivotIntersectionScan.owners,PivotCellPair.owners,digitAt,Function.update,hne,LocalAddressChain.tokens,LocalUnaryAddress.tokens,List.replicate_succ]
  funext k
  cases k with
  | scan k=>cases k with
    | child k=>cases k with
      | child k=>cases k with
        | addr k=>cases k with
          | digit j=>by_cases hj:j=last <;> simp_all [owners,PivotIntersectionScan.owners,PivotCellPair.owners,digitAt,Function.update,LocalAddressChain.tokens,LocalUnaryAddress.tokens,List.replicate_succ]
          | _=>rfl
        | _=>rfl
      | _=>rfl
    | remaining=>rfl
  | _=>rfl

set_option linter.unusedSimpArgs false in
theorem clearEnd {K:ℕ} (axis last i:Fin K) (hne:last≠axis) (rad base:Fin K→ℕ)
    (p x:ℕ) (data:List Bool) (R N:ℕ) (tail:List Bool) (v:Register):
    TM2.step (machine axis last i) (cfg axis last (some .clearLast) v rad base p x 0 data R N 0 0 tail)=
      some (cfg axis last (some .incr) none rad base p x 0 data R N 0 0 tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,lastBank,PivotIntersectionScan.owners,PivotCellPair.owners,digitAt,Function.update,hne,LocalAddressChain.tokens,LocalUnaryAddress.tokens]

theorem clearRun {K:ℕ} (axis last i:Fin K) (hne:last≠axis) (rad base:Fin K→ℕ)
    (p x y:ℕ) (data:List Bool) (R N:ℕ) (tail:List Bool) (v:Register):
    Ticks (TM2.step (machine axis last i)) (y+1)
      (cfg axis last (some .clearLast) v rad base p x y data R N 0 0 tail)
      (cfg axis last (some .incr) none rad base p x 0 data R N 0 0 tail):=by
  induction y generalizing v with
  | zero=>exact ticks_one (clearEnd axis last i hne rad base p x data R N tail v)
  | succ y ih=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (clearStep axis last i hne rad base p x y data R N tail v)) (ih (some false)))

set_option linter.unusedSimpArgs false in
theorem incrStep {K:ℕ} (axis last i:Fin K) (rad base:Fin K→ℕ)
    (p x:ℕ) (data:List Bool) (R N:ℕ) (tail:List Bool):
    TM2.step (machine axis last i) (cfg axis last (some .incr) none rad base p x 0 data R N 0 0 tail)=
      some (cfg axis last (some .next) none rad base p (x+1) 0 data R N 0 0 tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,rowBank,PivotIntersectionScan.owners,PivotCellPair.owners,rowAt,LocalAddressChain.tokens,LocalUnaryAddress.tokens,List.replicate_succ,Function.update]
  funext k;cases k with
  | scan b=>cases b with
    | child b=>cases b with
      | row c=>cases c <;> rfl
      | child k=>cases k <;> first | rfl | (rename_i j;cases j <;> rfl)
      | _=>rfl
    | remaining=>rfl
  | _=>rfl

def pushScore (n:ℕ) (tail:List Bool):List Bool:=true::(FieldParse.wire (List.replicate n true)++tail)

theorem scoreAt_le {K:ℕ} (axis last:Fin K) (rad base:Fin K→ℕ) (p x N:ℕ) (data:List Bool):
    scoreAt axis last rad base p x N data≤N:=by
  have aux (digit:Fin K→ℕ) (n:ℕ):PivotIntersectionScan.scanCount axis last rad (rowAt p x) data n digit≤n:=by
    induction n generalizing digit with
    | zero=>rfl
    | succ n ih=>
      rw [PivotIntersectionScan.scanCount]
      have hh:=ih (PivotIntersectionScan.inc last digit)
      have hk:PivotIntersectionScan.pairBit axis rad digit (rowAt p x) data≤1:=by
        unfold PivotIntersectionScan.pairBit;cases (PivotCellPair.valueAt axis rad digit (rowAt p x) data false&&PivotCellPair.valueAt axis rad digit (rowAt p x) data true) <;> decide
      omega
  exact aux _ _

def rowClock (N W:ℕ):ℕ:=1+(3*N+4)+(N*(2*W+5)+2)+(3*N+5)+1+(N+1)+1

theorem oneRow {K:ℕ} (axis last:Fin K) (hne:last≠axis) (hK:0<K) (rad base:Fin K→ℕ) (p x:ℕ)
    (data:List Bool) (R N W:ℕ) (tail:List Bool) (v:Register)
    (h:∀k<N,∀b,data[LocalDense.address (List.ofFn rad)
      (List.ofFn (PivotCellPair.queryDigits axis (digitAt last base k) (rowAt p x) b))]?.isSome)
    (hW:∀k<N,∀b,PivotCellPair.lookupClock axis ⟨0,hK⟩ rad (digitAt last base k) (rowAt p x) b≤W):
    let i:Fin K:=⟨0,hK⟩
    let score:=scoreAt axis last rad base p x N data
    ∃t≤rowClock N W,Ticks (TM2.step (machine axis last i)) t
      (cfg axis last (some .next) v rad base p x 0 data (R+1) N 0 0 tail)
      (cfg axis last (some .next) none rad base p (x+1) 0 data R N 0 0 (pushScore score tail)):=by
  intro i score
  have h1:=ticks_one (nextStep axis last i rad base p x data R N tail v)
  have h2:=copyRun axis last i rad base p x data R N tail
  obtain ⟨t,ht,h3⟩:=scanRun axis last hne hK rad base p x data R N W tail h hW
  have h4:=emitRun axis last i rad base p x N data R N score tail
  have h5:=ticks_one (markerStep axis last i rad base p x N data R N (FieldParse.wire (List.replicate score true)++tail))
  have h6:=clearRun axis last i hne rad base p x N data R N (pushScore score tail) none
  have h7:=ticks_one (incrStep axis last i rad base p x data R N (pushScore score tail))
  refine ⟨1+(3*N+4)+t+(3*score+5)+1+(N+1)+1,?_,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6) h7⟩
  have hs:score≤N:=scoreAt_le axis last rad base p x N data
  unfold rowClock
  omega


def collect {K:ℕ} (axis last:Fin K) (rad base:Fin K→ℕ) (p N:ℕ) (data:List Bool):ℕ→ℕ→List Bool→List Bool
  | 0,_,tail=>tail
  | n+1,x,tail=>collect axis last rad base p N data n (x+1) (pushScore (scoreAt axis last rad base p x N data) tail)

theorem collectRun {K:ℕ} (axis last:Fin K) (hne:last≠axis) (hK:0<K) (rad base:Fin K→ℕ) (p x:ℕ)
    (data:List Bool) (R N W:ℕ) (tail:List Bool) (v:Register)
    (h:∀j<R,∀k<N,∀b,data[LocalDense.address (List.ofFn rad)
      (List.ofFn (PivotCellPair.queryDigits axis (digitAt last base k) (rowAt p (x+j)) b))]?.isSome)
    (hW:∀j<R,∀k<N,∀b,PivotCellPair.lookupClock axis ⟨0,hK⟩ rad (digitAt last base k) (rowAt p (x+j)) b≤W):
    let i:Fin K:=⟨0,hK⟩
    ∃t≤R*rowClock N W,∃reg,Ticks (TM2.step (machine axis last i)) t
      (cfg axis last (some .next) v rad base p x 0 data R N 0 0 tail)
      (cfg axis last (some .next) reg rad base p (x+R) 0 data 0 N 0 0
        (collect axis last rad base p N data R x tail)):=by
  intro i
  induction R generalizing x tail v with
  | zero=>exact ⟨0,by simp,v,by simpa [collect] using Ticks.nil (cfg axis last (some .next) v rad base p x 0 data 0 N 0 0 tail)⟩
  | succ R ih=>
    obtain ⟨t,ht,h1⟩:=oneRow axis last hne hK rad base p x data R N W tail v
      (fun k hk b=>by simpa using h 0 (by omega) k hk b) (fun k hk b=>by simpa using hW 0 (by omega) k hk b)
    obtain ⟨m,hm,reg,h2⟩:=ih (x+1) (pushScore (scoreAt axis last rad base p x N data) tail) none
      (fun j hj k hk b=>by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h (j+1) (by omega) k hk b)
      (fun j hj k hk b=>by simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hW (j+1) (by omega) k hk b)
    refine ⟨t+m,?_,reg,?_⟩
    · rw [Nat.add_mul,one_mul];omega
    · simpa [collect,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ticks_join h1 h2

set_option linter.unusedSimpArgs false in
theorem nextEnd {K:ℕ} (axis last i:Fin K) (rad base:Fin K→ℕ) (p x:ℕ) (data:List Bool) (N:ℕ) (tail:List Bool) (v:Register):
    TM2.step (machine axis last i) (cfg axis last (some .next) v rad base p x 0 data 0 N 0 0 tail)=
      some (cfg axis last (some .done) none rad base p x 0 data 0 N 0 0 tail):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]

theorem encoded_rows {K:ℕ} (axis last:Fin K) (hne:last≠axis) (hK:0<K) (rad base:Fin K→ℕ) (p:ℕ)
    (data:List Bool) (R N W:ℕ)
    (h:∀j<R,∀k<N,∀b,data[LocalDense.address (List.ofFn rad)
      (List.ofFn (PivotCellPair.queryDigits axis (digitAt last base k) (rowAt p j) b))]?.isSome)
    (hW:∀j<R,∀k<N,∀b,PivotCellPair.lookupClock axis ⟨0,hK⟩ rad (digitAt last base k) (rowAt p j) b≤W):
    let i:Fin K:=⟨0,hK⟩
    ∃t≤R*rowClock N W+2,Ticks (TM2.step (machine axis last i)) t
      (cfg axis last (some .next) none rad base p 0 0 data R N 0 0 [false])
      (cfg axis last none none rad base p R 0 data 0 N 0 0 (collect axis last rad base p N data R 0 [false])):=by
  intro i
  obtain ⟨t,ht,reg,h1⟩:=collectRun axis last hne hK rad base p 0 data R N W [false] none
    (fun j hj k hk b=>by simpa using h j hj k hk b) (fun j hj k hk b=>by simpa using hW j hj k hk b)
  simp only [Nat.zero_add] at h1
  have h2:=ticks_one (nextEnd axis last i rad base p R data N (collect axis last rad base p N data R 0 [false]) reg)
  have h3:TM2.step (machine axis last i) (cfg axis last (some .done) none rad base p R 0 data 0 N 0 0 (collect axis last rad base p N data R 0 [false]))=
    some (cfg axis last none none rad base p R 0 data 0 N 0 0 (collect axis last rad base p N data R 0 [false])):=rfl
  exact ⟨t+2,by omega,by simpa [Nat.add_assoc] using ticks_join (ticks_join h1 h2) (ticks_one h3)⟩

theorem collect_eq {K:ℕ} (axis last:Fin K) (rad base:Fin K→ℕ) (p N:ℕ) (data:List Bool) (n x:ℕ) (tail:List Bool):
    collect axis last rad base p N data n x tail=
      (List.range' x n).foldl (fun acc j=>pushScore (scoreAt axis last rad base p j N data) acc) tail:=by
  induction n generalizing x tail with
  | zero=>rfl
  | succ n ih=>rw [collect,List.range'_succ,List.foldl_cons,ih]

end SharpSparseBases.Algorithm.Binary.PivotRowLoop

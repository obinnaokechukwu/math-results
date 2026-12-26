module
public import SharpSparseBases.AlgorithmMachineUnaryMin
public import SharpSparseBases.AlgorithmMachineRecount
import Mathlib.Tactic
/-! Physical representative minimum on the literal framed retained incidence.
Count each cell marker, skip its address frame, compare unary request
lengths using paired physical pops, and restore the complete input wire.
No given cardinalities. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RepresentativeMin
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | wire | saved | count | least | common deriving DecidableEq, Repr, Fintype
inductive Phase | next (seen:Bool) | cell (seen:Bool) | addr (seen:Bool) | skip (seen:Bool)
  | first | compare (p:UnaryMin.Phase) | restore | done
deriving DecidableEq, Repr, Fintype
instance:Inhabited Phase:=⟨.next false⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def minSlot:UnaryMin.Bank→Bank | .left=>.least | .right=>.count | .common=>.common
def minLayout:Layout UnaryMin.Alphabet Alphabet:=
  ⟨⟨minSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def read (f:Bool→Stmt):Stmt:=
  .pop .wire (fun _ b=>b) (.branch Option.isSome (.push .saved (fun b=>b.getD false)
    (.branch (·=some true) (f true) (f false))) (go .done))
def machine:Phase→Stmt
  | .next seen=>read fun b=>if b then go (.cell seen) else if seen then go .restore else .push .least (fun _=>true) (go .restore)
  | .cell seen=>read fun b=>if b then .push .count (fun _=>true) (go (.addr seen)) else go (if seen then .compare .left else .first)
  | .addr seen=>read fun b=>if b then go (.skip seen) else go (.cell seen)
  | .skip seen=>read fun b=>if b then go (.addr seen) else go (.skip seen)
  | .first=>.pop .count (fun _ b=>b) (.branch Option.isSome (.push .least (fun _=>true) (go .first)) (go (.next true)))
  | .compare p=>relocate minLayout Phase.compare (fun _=>.next true) (UnaryMin.machine p)
  | .restore=>.pop .saved (fun _ b=>b) (.branch Option.isSome (.push .wire (fun b=>b.getD false) (go .restore)) (go .done))
  | .done=>.halt
def owners (wire saved:List Bool) (a b:ℕ):Bank→List Bool
  | .wire=>wire | .saved=>saved | .count=>UnaryMin.tokens a | .least=>UnaryMin.tokens b | .common=>[]
def cfg (p:Option Phase) (v:Register) (wire saved:List Bool) (a b:ℕ):Cfg:=
  ⟨p,v,owners wire saved a b⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | next s=>cases s <;> decide
  | cell s=>cases s <;> decide
  | addr s=>cases s <;> decide
  | skip s=>cases s <;> decide
  | first=>decide
  | compare p=>rw [machine,relocate_calls];exact (UnaryMin.stack_calls p).trans (by decide)
  | restore=>decide
  | done=>decide
set_option linter.unusedSimpArgs false in
theorem nextTrue (s:Bool) (v:Register) (wire saved:List Bool) (a b:ℕ):
    TM2.step machine (cfg (some (.next s)) v (true::wire) saved a b)=
      some (cfg (some (.cell s)) (some true) wire (true::saved) a b):=by
  cases s <;> simp [TM2.step,TM2.stepAux,machine,read,go,cfg,owners,UnaryMin.tokens,List.replicate_succ,Function.update]
  all_goals funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem cellTrue (s:Bool) (v:Register) (wire saved:List Bool) (a b:ℕ):
    TM2.step machine (cfg (some (.cell s)) v (true::wire) saved a b)=
      some (cfg (some (.addr s)) (some true) wire (true::saved) (a+1) b):=by
  cases s <;> simp [TM2.step,TM2.stepAux,machine,read,go,cfg,owners,UnaryMin.tokens,List.replicate_succ,Function.update]
  all_goals funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem cellFalse (s:Bool) (v:Register) (wire saved:List Bool) (a b:ℕ):
    TM2.step machine (cfg (some (.cell s)) v (false::wire) saved a b)=
      some (cfg (some (if s then .compare .left else .first)) (some false) wire (false::saved) a b):=by
  cases s <;> simp [TM2.step,TM2.stepAux,machine,read,go,cfg,owners,UnaryMin.tokens,List.replicate_succ,Function.update]
  all_goals funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem addrTrue (s:Bool) (v:Register) (wire saved:List Bool) (a b:ℕ):
    TM2.step machine (cfg (some (.addr s)) v (true::wire) saved a b)=
      some (cfg (some (.skip s)) (some true) wire (true::saved) a b):=by
  cases s <;> simp [TM2.step,TM2.stepAux,machine,read,go,cfg,owners,UnaryMin.tokens,List.replicate_succ,Function.update]
  all_goals funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem addrFalse (s:Bool) (v:Register) (wire saved:List Bool) (a b:ℕ):
    TM2.step machine (cfg (some (.addr s)) v (false::wire) saved a b)=
      some (cfg (some (.cell s)) (some false) wire (false::saved) a b):=by
  cases s <;> simp [TM2.step,TM2.stepAux,machine,read,go,cfg,owners,UnaryMin.tokens,List.replicate_succ,Function.update]
  all_goals funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem skipTrue (s:Bool) (v:Register) (wire saved:List Bool) (a b:ℕ):
    TM2.step machine (cfg (some (.skip s)) v (true::wire) saved a b)=
      some (cfg (some (.addr s)) (some true) wire (true::saved) a b):=by
  cases s <;> simp [TM2.step,TM2.stepAux,machine,read,go,cfg,owners,UnaryMin.tokens,List.replicate_succ,Function.update]
  all_goals funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem skipFalse (s:Bool) (v:Register) (wire saved:List Bool) (a b:ℕ):
    TM2.step machine (cfg (some (.skip s)) v (false::wire) saved a b)=
      some (cfg (some (.skip s)) (some false) wire (false::saved) a b):=by
  cases s <;> simp [TM2.step,TM2.stepAux,machine,read,go,cfg,owners,UnaryMin.tokens,List.replicate_succ,Function.update]
  all_goals funext k;cases k <;> rfl
theorem skipRun (s:Bool) (i:ℕ) (v:Register) (wire saved:List Bool) (a b:ℕ):
    Ticks (TM2.step machine) (i+1)
      (cfg (some (.skip s)) v (List.replicate i false++true::wire) saved a b)
      (cfg (some (.addr s)) (some true) wire (true::(List.replicate i false++saved)) a b):=by
  induction i generalizing saved v with
  | zero=>exact ticks_one (skipTrue s v wire saved a b)
  | succ i ih=>
    have h1:=ticks_one (skipFalse s v (List.replicate i false++true::wire) saved a b)
    have h2:=ih (some false) (false::saved)
    have H:List.replicate (i+1) false ++ saved=List.replicate i false++false::saved:=by rw [List.replicate_succ'];simp
    rw [H]
    simpa [List.replicate_succ,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ticks_join h1 h2

theorem addrRun (s:Bool) (c:Recount.Cell) (v:Register) (tail saved:List Bool) (a b:ℕ):
    Ticks (TM2.step machine) (Recount.cellWire c).length
      (cfg (some (.addr s)) v (Recount.cellWire c++tail) saved a b)
      (cfg (some (.cell s)) (some false) tail ((Recount.cellWire c).reverse++saved) a b):=by
  induction c generalizing saved v with
  | nil=>simpa [Recount.cellWire] using ticks_one (addrFalse s v tail saved a b)
  | cons i cs ih=>
    have h1:=ticks_one (addrTrue s v (List.replicate i false++true::(Recount.cellWire cs++tail)) saved a b)
    have h2:=skipRun s i (some true) (Recount.cellWire cs++tail) (true::saved) a b
    have h3:=ih (some true) (true::(List.replicate i false++true::saved))
    have H:=ticks_join (ticks_join h1 h2) h3
    simp [Recount.cellWire,Recount.addrWire,List.reverse_append,List.reverse_replicate,List.append_assoc] at H ⊢
    convert H using 1; omega

theorem requestRun (s:Bool) (q:Recount.Request) (v:Register) (tail saved:List Bool) (a b:ℕ):
    Ticks (TM2.step machine) (Recount.requestWire q).length
      (cfg (some (.cell s)) v (Recount.requestWire q++tail) saved a b)
      (cfg (some (if s then .compare .left else .first)) (some false) tail
        ((Recount.requestWire q).reverse++saved) (a+q.length) b):=by
  induction q generalizing a saved v with
  | nil=>simpa [Recount.requestWire] using ticks_one (cellFalse s v tail saved a b)
  | cons c qs ih=>
    have h1:=ticks_one (cellTrue s v (Recount.cellWire c++(Recount.requestWire qs++tail)) saved a b)
    have h2:=addrRun s c (some true) (Recount.requestWire qs++tail) (true::saved) (a+1) b
    have h3:=ih (some false) ((Recount.cellWire c).reverse++true::saved) (a+1)
    simpa [Recount.requestWire,List.reverse_append,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_join h1 h2) h3


set_option linter.unusedSimpArgs false in
theorem firstStep (v:Register) (wire saved:List Bool) (a b:ℕ):
    TM2.step machine (cfg (some .first) v wire saved (a+1) b)=
      some (cfg (some .first) (some true) wire saved a (b+1)):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,UnaryMin.tokens,List.replicate_succ,Function.update]
  funext k;cases k <;> rfl
set_option linter.unusedSimpArgs false in
theorem firstEnd (v:Register) (wire saved:List Bool) (b:ℕ):
    TM2.step machine (cfg (some .first) v wire saved 0 b)=
      some (cfg (some (.next true)) none wire saved 0 b):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,UnaryMin.tokens,Function.update]

theorem firstRun (v:Register) (wire saved:List Bool) (a b:ℕ):
    Ticks (TM2.step machine) (a+1) (cfg (some .first) v wire saved a b)
      (cfg (some (.next true)) none wire saved 0 (a+b)):=by
  induction a generalizing b v with
  | zero=>simpa using ticks_one (firstEnd v wire saved b)
  | succ a ih=>simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one (firstStep v wire saved a b)) (ih (some true) (b+1))

theorem compareRun (v:Register) (wire saved:List Bool) (a b:ℕ):
    Ticks (TM2.step machine) (b+a+min b a+4)
      (cfg (some (.compare .left)) v wire saved a b)
      (cfg (some (.next true)) none wire saved 0 (min b a)):=by
  have h:=UnaryMin.encoded_min b a v
  obtain ⟨t,ht,he,hf⟩:=halt_to_next minLayout Phase.compare (fun _=>.next true)
    UnaryMin.machine machine (fun _=>rfl) h (show Related minLayout Phase.compare (fun _=>.next true)
      (UnaryMin.cfg (some .left) v b a 0) (cfg (some (.compare .left)) v wire saved a b) from by
        refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl)
  have hh:t=(owners wire saved 0 (min b a)):=by
    funext j
    cases j with
    | wire=>exact hf _ (by intro k;cases k <;> decide)
    | saved=>exact hf _ (by intro k;cases k <;> decide)
    | least=>have H:=congrFun he .left;change List.map id (t .least)=_ at H;simpa [List.map_id,UnaryMin.owners,owners,UnaryMin.tokens] using H
    | count=>have H:=congrFun he .right;change List.map id (t .count)=_ at H;simpa [List.map_id,UnaryMin.owners,owners,UnaryMin.tokens] using H
    | common=>have H:=congrFun he .common;change List.map id (t .common)=_ at H;simpa [List.map_id,UnaryMin.owners,owners,UnaryMin.tokens] using H
  rw [hh] at ht
  exact ht

def foldMin (seen:Bool) (b:ℕ) (qs:List Recount.Request):ℕ:=
  if seen then qs.foldl (fun m q=>min m q.length) b else
    match qs with | []=>1 | q::qs=>qs.foldl (fun m q=>min m q.length) q.length

set_option linter.unusedSimpArgs false in
theorem endStep (s:Bool) (v:Register) (saved:List Bool) (b:ℕ):
    TM2.step machine (cfg (some (.next s)) v [false] saved 0 b)=
      some (cfg (some .restore) (some false) [] (false::saved) 0 (if s then b else b+1)):=by
  cases s <;> simp [TM2.step,TM2.stepAux,machine,read,go,cfg,owners,UnaryMin.tokens,List.replicate_succ,Function.update]
  all_goals funext k;cases k <;> rfl

def scanClock (qs:List Recount.Request) (B:ℕ):ℕ:=
  (Recount.recountWire qs).length+qs.length*(3*B+5)

theorem scanRun (qs:List Recount.Request) (B:ℕ) (seen:Bool) (b:ℕ) (hb:seen=false→b=0)
    (hB:b≤B) (hQ:∀q∈qs,q.length≤B) (v:Register) (saved:List Bool):
    ∃n≤scanClock qs B,Ticks (TM2.step machine) n
      (cfg (some (.next seen)) v (Recount.recountWire qs) saved 0 b)
      (cfg (some .restore) (some false) [] ((Recount.recountWire qs).reverse++saved) 0 (foldMin seen b qs)):=by
  induction qs generalizing seen b v saved with
  | nil=>
    refine ⟨1,by simp [scanClock,Recount.recountWire],?_⟩
    cases seen
    · have H:=hb rfl;subst b;simpa [Recount.recountWire,foldMin] using ticks_one (endStep false v saved 0)
    · simpa [Recount.recountWire,foldMin] using ticks_one (endStep true v saved b)
  | cons q qs ih=>
    let rest:=Recount.recountWire qs
    let saved':=(Recount.requestWire q).reverse++true::saved
    have h1:=ticks_one (nextTrue seen v (Recount.requestWire q++rest) saved 0 b)
    have h2:=requestRun seen q (some true) rest (true::saved) 0 b
    simp only [Nat.zero_add] at h2
    -- The first count is copied, and later counts are physically compared.
    cases seen with
    | false=>
      have hb0:=hb rfl
      subst b
      have h3:=firstRun (some false) rest saved' q.length 0
      simp only [Nat.add_zero] at h3
      obtain ⟨m,hm,h4⟩:=ih true q.length (by simp) (hQ q (by simp)) (fun q h=>hQ q (by simp [h])) none saved'
      refine ⟨1+(Recount.requestWire q).length+(q.length+1)+m,?_,?_⟩
      · unfold scanClock at *
        have hq:=hQ q (by simp)
        simp [Recount.recountWire,List.length_append,Nat.add_mul] at *
        omega
      · simpa [Recount.recountWire,List.reverse_append,List.append_assoc,foldMin,rest,saved'] using ticks_join (ticks_join (ticks_join h1 h2) h3) h4
    | true=>
      have h3:=compareRun (some false) rest saved' q.length b
      obtain ⟨m,hm,h4⟩:=ih true (min b q.length) (by simp) ((Nat.min_le_left _ _).trans hB) (fun q h=>hQ q (by simp [h])) none saved'
      refine ⟨1+(Recount.requestWire q).length+(b+q.length+min b q.length+4)+m,?_,?_⟩
      · unfold scanClock at *
        have hq:=hQ q (by simp)
        have hm':min b q.length≤B:=(Nat.min_le_left _ _).trans hB
        simp [Recount.recountWire,List.length_append,Nat.add_mul] at *
        omega
      · simpa [Recount.recountWire,List.reverse_append,List.append_assoc,foldMin,rest,saved'] using ticks_join (ticks_join (ticks_join h1 h2) h3) h4


set_option linter.unusedSimpArgs false in
theorem restoreStep (v:Register) (x:Bool) (wire saved:List Bool) (b:ℕ):
    TM2.step machine (cfg (some .restore) v wire (x::saved) 0 b)=
      some (cfg (some .restore) (some x) (x::wire) saved 0 b):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem restoreEnd (v:Register) (wire:List Bool) (b:ℕ):
    TM2.step machine (cfg (some .restore) v wire [] 0 b)=
      some (cfg (some .done) none wire [] 0 b):=by
  simp [TM2.step,TM2.stepAux,machine,go,cfg,owners,Function.update]

theorem restoreRun (v:Register) (wire saved:List Bool) (b:ℕ):
    Ticks (TM2.step machine) (saved.length+1)
      (cfg (some .restore) v wire saved 0 b)
      (cfg (some .done) none (saved.reverse++wire) [] 0 b):=by
  induction saved generalizing wire v with
  | nil=>exact ticks_one (restoreEnd v wire b)
  | cons x xs ih=>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      (ticks_join (ticks_one (restoreStep v x wire xs b)) (ih (some x) (x::wire)))

def clock (qs:List Recount.Request) (B:ℕ):ℕ:=scanClock qs B+(Recount.recountWire qs).length+2

theorem encoded_minimum (qs:List Recount.Request) (B:ℕ) (hQ:∀q∈qs,q.length≤B):
    ∃n≤clock qs B,Ticks (TM2.step machine) n
      (cfg (some (.next false)) none (Recount.recountWire qs) [] 0 0)
      (cfg none none (Recount.recountWire qs) [] 0 (foldMin false 0 qs)):=by
  obtain ⟨n,hn,h1⟩:=scanRun qs B false 0 (by simp) (by simp) hQ none []
  simp only [List.append_nil] at h1
  have h2:=restoreRun (some false) [] (Recount.recountWire qs).reverse (foldMin false 0 qs)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h2
  have h3:TM2.step machine (cfg (some .done) none (Recount.recountWire qs) [] 0 (foldMin false 0 qs))=
    some (cfg none none (Recount.recountWire qs) [] 0 (foldMin false 0 qs)):=rfl
  refine ⟨n+((Recount.recountWire qs).length+1)+1,?_,ticks_join (ticks_join h1 h2) (ticks_one h3)⟩
  unfold clock
  omega

end SharpSparseBases.Algorithm.Binary.RepresentativeMin

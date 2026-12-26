module
public import SharpSparseBases.AlgorithmMachineTokenTag
public import SharpSparseBases.AlgorithmMachinePairForce
public import SharpSparseBases.AlgorithmMachineRawTokenStream
public import SharpSparseBases.AlgorithmMachineWeightedFactors

/-! Actual descriptor tag stream from literal support token records.
Unary position and column ranks are tracked by physical cursor states.
For pair penalties all four source equalities are physically evaluated;
each membership tag is physically looked up in retained descriptor
rows. Every support delimiter is retained in source order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TokenTagStream
open Turing ConditionalTM2 CountedStackCompiler StackLinker
abbrev tokens:=RowLookup.tokens
inductive Mode | hit | pair | paired deriving DecidableEq, Repr, Fintype
inductive Bank | force (k : PairForce.Bank) | tag (k : TokenTag.Bank)
 | stream | pos | col | rows (i : Fin 4) | rev | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | support | token | column | force (p : PairForce.Phase)
 | must | allowed (b : Bool) | resetTag (must allowed : Bool) | tag (p : TokenTag.Phase) | drain | reverse | done | error
deriving DecidableEq, Fintype
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def forceSlot : PairForce.Bank→Bank | .pos=>.pos | .col=>.col | k=>.force k
def forceLayout : Layout PairForce.Alphabet Alphabet:=
 ⟨⟨forceSlot,by intro aa bb h;cases aa <;> cases bb <;> simp_all [forceSlot]⟩,fun _=>Equiv.refl Bool⟩
def tagSlot : TokenTag.Bank→Bank | .col=>.col | .data i=>.rows i | .out=>.rev | k=>.tag k
def tagLayout : Layout TokenTag.Alphabet Alphabet:=
 ⟨⟨tagSlot,by intro aa bb h;cases aa <;> cases bb <;> simp_all [tagSlot]⟩,fun _=>Equiv.refl Bool⟩
def tagStart (m : TokenTag.Mode):Phase:=.tag (.read m 0 (fun _=>false) (.index .take))
def afterColumn : Mode→Phase
 | .hit=>tagStart (.hit false true)
 | .paired=>tagStart .paired
 | .pair=>.force (.compare 0 (fun _=>false) .left)
def pop (k : Bank) (p : Stmt):Stmt:=.pop k (fun _ x=>x) p
def put (k : Bank) (x : Bool) (p : Stmt):Stmt:=.push k (fun _=>x) p
def putReg (k : Bank) (p : Stmt):Stmt:=.push k (fun r=>r.getD false) p
def go (p : Phase):Stmt:=.goto fun _=>p
def machine (m : Mode) : Phase→Stmt
 | .support=>pop .stream (.branch (·=some true) (put .rev true (go .token))
    (.branch (·=some false) (put .rev false (go .reverse)) (go .error)))
 | .token=>pop .stream (.branch (·=some true) (go .column)
    (.branch (·=some false) (put .rev false (put .pos false (go .support))) (go .error)))
 | .column=>pop .stream (.branch (·=some false) (put .col false (go .column))
    (.branch (·=some true) (.load (fun _=>none) (go (afterColumn m))) (go .error)))
 | .force p=>relocate forceLayout Phase.force (fun _=>.must) (PairForce.machine p)
 | .must=>pop (.force .out) (.goto fun r=>r.elim .error Phase.allowed)
 | .allowed b=>pop (.force .out) (.goto fun r=>r.elim .error (fun a=>.resetTag b a))
 | .resetTag b a=>.load (fun _=>none) (go (tagStart (.hit b a)))
 | .tag p=>relocate tagLayout Phase.tag (fun _=>.drain) (TokenTag.machine p)
 | .drain=>pop .col (.goto fun r=>if r.isSome then .drain else .token)
 | .reverse=>pop .rev (.branch Option.isSome (putReg .out (go .reverse)) (go .done))
 | .done | .error=>.halt
def owners (pos col stream : List Bool) (i j a d : ℕ) (rows : Fin 4→List Bool)
    (forceOut rev out : List Bool):Bank→List Bool
 | .pos=>pos | .col=>col | .stream=>stream | .rows k=>rows k | .rev=>rev | .out=>out
 | .force k=>PairForce.owners 0 0 i j a d forceOut k
 | .tag k=>TokenTag.owners [] (fun _=>[]) [] [] k
def cfg (p : Phase) (r : Reg) (pos col stream : List Bool) (i j a d : ℕ) (rows : Fin 4→List Bool)
    (forceOut rev out : List Bool):Cfg:=⟨some p,r,owners pos col stream i j a d rows forceOut rev out⟩
def tagMode (m : Mode) (p y i j a d : ℕ):TokenTag.Mode:=
  match m with
  | .hit=>.hit false true
  | .paired=>.paired
  | .pair=>.hit (decide (p=i∨p=j)) (decide ((p=i→y=a)∧(p=j→y=d)))
def tagAt (m : Mode) (p y i j a d : ℕ) (rows : Fin 4→List Bool):WeightedTag.Tag:=
  TokenTag.tag (tagMode m p y i j a d) (TokenTag.readValue y rows)
theorem stack_calls (m : Mode) (p : Phase):stackCalls (machine m p)≤6:=by
  cases p with
  | force p=>rw [machine,relocate_calls];exact (PairForce.stack_calls p).trans (by decide)
  | tag p=>rw [machine,relocate_calls];exact TokenTag.stack_calls p
  | support | token | column | must | allowed _ | resetTag _ _ | drain | reverse | done | error=>decide +revert

set_option linter.unusedSimpArgs false in
theorem col_step (p col s : List Bool) (i j a d : ℕ) (rows : Fin 4→List Bool) (rev : List Bool) (m : Mode) (r : Reg):
    TM2.step (machine m) (cfg .column r p col (false::s) i j a d rows [] rev [])=
      some (cfg .column (some false) p (false::col) s i j a d rows [] rev []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
theorem col_run (y : ℕ) (p col s : List Bool) (i j a d : ℕ) (rows : Fin 4→List Bool) (rev : List Bool) (m : Mode) (r : Reg):
    ∃ z,Ticks (TM2.step (machine m)) y (cfg .column r p col (tokens y++s) i j a d rows [] rev [])
      (cfg .column z p (tokens y++col) s i j a d rows [] rev []) := by
  induction y generalizing col r with
  | zero=>exact ⟨r,.nil _⟩
  | succ y ih=>
    obtain ⟨z,h⟩:=ih (false::col) (some false)
    have hh : tokens y++false::col=tokens (y+1)++col:=by simp [RowLookup.tokens,List.replicate_succ',List.append_assoc]
    rw [hh] at h
    exact ⟨z,by simpa [RowLookup.tokens,List.replicate_succ] using Ticks.cons (col_step p col (tokens y++s) i j a d rows rev m r) h⟩
set_option linter.unusedSimpArgs false in
theorem parse_token (m : Mode) (p y i j a d : ℕ) (rows : Fin 4→List Bool) (s rev : List Bool) (r : Reg):
    Ticks (TM2.step (machine m)) (y+2)
      (cfg .token r (tokens p) [] (Recount.addrWire y++s) i j a d rows [] rev [])
      (cfg (afterColumn m) none (tokens p) (tokens y) s i j a d rows [] rev []) := by
  have h1 : TM2.step (machine m) (cfg .token r (tokens p) [] (Recount.addrWire y++s) i j a d rows [] rev [])=
      some (cfg .column (some true) (tokens p) [] (tokens y++true::s) i j a d rows [] rev []) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Recount.addrWire,RowLookup.tokens,List.append_assoc,Function.update]
    funext k;cases k <;> rfl
  obtain ⟨z,h2⟩:=col_run y (tokens p) [] (true::s) i j a d rows rev m (some true)
  simp only [List.append_nil] at h2
  have h3 : TM2.step (machine m) (cfg .column z (tokens p) (tokens y) (true::s) i j a d rows [] rev [])=
      some (cfg (afterColumn m) none (tokens p) (tokens y) s i j a d rows [] rev []) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
  have h:=ticks_join (ticks_join (ticks_one h1) h2) (ticks_one h3)
  convert h using 1;omega
def forcePrice (p y i j a d : ℕ):ℕ:=2*(p+p+y+y+i+j+a+d)+29
set_option linter.unusedSimpArgs false in
theorem decide_mode (m : Mode) (p y i j a d : ℕ) (rows : Fin 4→List Bool) (s rev : List Bool):
    ∃ n≤forcePrice p y i j a d,
      Ticks (TM2.step (machine m)) n
        (cfg (afterColumn m) none (tokens p) (tokens y) s i j a d rows [] rev [])
        (cfg (tagStart (tagMode m p y i j a d)) none (tokens p) (tokens y) s i j a d rows [] rev []) := by
  cases m with
  | hit | paired=>exact ⟨0,by omega,.nil _⟩
  | pair=>
    obtain ⟨k,hk,h⟩:=PairForce.encoded p y i j a d
    have hr : Related forceLayout Phase.force (fun _=>.must)
      (PairForce.initial p y i j a d)
      (cfg (afterColumn .pair) none (tokens p) (tokens y) s i j a d rows [] rev []) := by
      refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,forceLayout,forceSlot,cfg,owners,PairForce.initial,PairForce.cfg,PairForce.owners]
    obtain ⟨q,hq,hv,hf⟩:=halt_to_next forceLayout Phase.force (fun _=>.must)
      PairForce.machine (machine .pair) (fun _=>rfl) h hr
    let mb:=decide (p=i∨p=j)
    let ab:=decide ((p=i→y=a)∧(p=j→y=d))
    have he:q=owners (tokens p) (tokens y) s i j a d rows [mb,ab] rev [] := by
      funext k
      have hg (v : PairForce.Bank):q (forceSlot v)=(PairForce.final p y i j a d).stk v:=by
        have hh:=congrFun hv v;change (q (forceSlot v)).map id=_ at hh;simpa [PairForce.final] using hh
      cases k with
      | pos=>exact hg .pos
      | col=>exact hg .col
      | force k=>cases k with
        | pos | col=>apply hf;intro kk;cases kk <;> decide
        | i=>exact hg .i
        | j=>exact hg .j
        | a=>exact hg .a
        | d=>exact hg .d
        | sx=>exact hg .sx
        | sy=>exact hg .sy
        | out=>exact hg .out
      | stream | rows j | tag j | rev | out=>apply hf;intro v;cases v <;> decide +revert
    subst q
    have h1 : TM2.step (machine .pair) (cfg .must none (tokens p) (tokens y) s i j a d rows [mb,ab] rev [])=
        some (cfg (.allowed mb) (some mb) (tokens p) (tokens y) s i j a d rows [ab] rev []) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,PairForce.owners,Function.update];funext k;cases k with | force k=>cases k <;> rfl | _=>rfl
    have h2 : TM2.step (machine .pair) (cfg (.allowed mb) (some mb) (tokens p) (tokens y) s i j a d rows [ab] rev [])=
        some (cfg (.resetTag mb ab) (some ab) (tokens p) (tokens y) s i j a d rows [] rev []) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,PairForce.owners,Function.update];funext k;cases k with | force k=>cases k <;> rfl | _=>rfl
    have h3 : TM2.step (machine .pair) (cfg (.resetTag mb ab) (some ab) (tokens p) (tokens y) s i j a d rows [] rev [])=
        some (cfg (tagStart (tagMode .pair p y i j a d)) none (tokens p) (tokens y) s i j a d rows [] rev []):=rfl
    exact ⟨k+1+1+1,by unfold forcePrice;omega,ticks_join (ticks_join (ticks_join hq (ticks_one h1)) (ticks_one h2)) (ticks_one h3)⟩

set_option linter.unusedSimpArgs false in
theorem tag_child (m : Mode) (p y i j a d : ℕ) (rows : Fin 4→List Bool) (s rev : List Bool)
    (hy:∀ k,y<(rows k).length):
    ∃ n≤4*(TokenTag.onePrice y+1)+2,Ticks (TM2.step (machine m)) n
      (cfg (tagStart (tagMode m p y i j a d)) none (tokens p) (tokens y) s i j a d rows [] rev [])
      (cfg .drain none (tokens p) (tokens y) s i j a d rows [] ((WeightedFactor.tagWire (tagAt m p y i j a d rows)).reverse++rev) []) := by
  obtain ⟨n,hn,h⟩:=TokenTag.encoded_tag (tagMode m p y i j a d) y rows rev hy
  have hr : Related tagLayout Phase.tag (fun _=>.drain)
    (TokenTag.input (tagMode m p y i j a d) y rows rev)
    (cfg (tagStart (tagMode m p y i j a d)) none (tokens p) (tokens y) s i j a d rows [] rev []) := by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,tagLayout,tagSlot,cfg,owners,TokenTag.input,TokenTag.cfg,TokenTag.owners]
  obtain ⟨q,hq,hv,hf⟩:=halt_to_next tagLayout Phase.tag (fun _=>.drain)
    TokenTag.machine (machine m) (fun _=>rfl) h hr
  have he:q=owners (tokens p) (tokens y) s i j a d rows [] ((WeightedFactor.tagWire (tagAt m p y i j a d rows)).reverse++rev) []:=by
    funext k
    have hg (v : TokenTag.Bank):q (tagSlot v)=(TokenTag.output (tagMode m p y i j a d) y rows rev).stk v:=by
      have hh:=congrFun hv v;change (q (tagSlot v)).map id=_ at hh;simpa [TokenTag.output] using hh
    cases k with
    | col=>exact hg .col
    | rows k=>exact hg (.data k)
    | rev=>exact hg .out
    | tag k=>cases k with
      | col | data _ | out=>apply hf;intro v;cases v <;> simp [tagLayout,tagSlot]
      | dense v=>exact hg (.dense v)
      | flag=>exact hg .flag
    | stream | pos | force _ | out=>apply hf;intro v;cases v <;> simp [tagLayout,tagSlot]
  subst q
  exact ⟨n,hn,hq⟩

set_option linter.unusedSimpArgs false in
theorem drain_col (m : Mode) (p y i j a d : ℕ) (rows : Fin 4→List Bool) (s rev : List Bool) (r : Reg) :
    Ticks (TM2.step (machine m)) (y+1)
      (cfg .drain r (tokens p) (tokens y) s i j a d rows [] rev [])
      (cfg .token none (tokens p) [] s i j a d rows [] rev []) := by
  induction y generalizing r with
  | zero=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,RowLookup.tokens,Function.update]
  | succ y ih=>
    have h : TM2.step (machine m) (cfg .drain r (tokens p) (tokens (y+1)) s i j a d rows [] rev [])=
      some (cfg .drain (some false) (tokens p) (tokens y) s i j a d rows [] rev []) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,RowLookup.tokens,List.replicate_succ,Function.update];funext k;cases k <;> rfl
    convert Ticks.cons h (ih (some false)) using 1

def tokenPrice (p y i j a d : ℕ):ℕ:=y+2+forcePrice p y i j a d+(4*(TokenTag.onePrice y+1)+2)+(y+1)
theorem one_token (m : Mode) (p y i j a d : ℕ) (rows : Fin 4→List Bool) (s rev : List Bool) (r : Reg)
    (hy:∀ k,y<(rows k).length):
    ∃ n≤tokenPrice p y i j a d,Ticks (TM2.step (machine m)) n
      (cfg .token r (tokens p) [] (Recount.addrWire y++s) i j a d rows [] rev [])
      (cfg .token none (tokens p) [] s i j a d rows [] ((WeightedFactor.tagWire (tagAt m p y i j a d rows)).reverse++rev) []) := by
  have h1:=parse_token m p y i j a d rows s rev r
  obtain ⟨n,hn,h2⟩:=decide_mode m p y i j a d rows s rev
  obtain ⟨k,hk,h3⟩:=tag_child m p y i j a d rows s rev hy
  have h4:=drain_col m p y i j a d rows s ((WeightedFactor.tagWire (tagAt m p y i j a d rows)).reverse++rev) none
  exact ⟨y+2+n+k+(y+1),by unfold tokenPrice;omega,ticks_join (ticks_join (ticks_join h1 h2) h3) h4⟩

def tagsAt (m : Mode) (p i j a d : ℕ) (rows : Fin 4→List Bool) : List (List ℕ)→List (List WeightedTag.Tag)
 | []=>[]
 | cs::ss=>cs.map (fun y=>tagAt m p y i j a d rows)::tagsAt m (p+1) i j a d rows ss

def tokenListPrice (p i j a d : ℕ) (cs : List ℕ):ℕ:=(cs.map fun y=>tokenPrice p y i j a d).sum

theorem all_tokens (m : Mode) (p i j a d : ℕ) (rows : Fin 4→List Bool) (cs : List ℕ) (s rev : List Bool) (r : Reg)
    (hy:∀ y∈cs,∀ k,y<(rows k).length):
    ∃ n≤tokenListPrice p i j a d cs,∃ z,Ticks (TM2.step (machine m)) n
      (cfg .token r (tokens p) [] (cs.flatMap Recount.addrWire++s) i j a d rows [] rev [])
      (cfg .token z (tokens p) [] s i j a d rows [] ((cs.flatMap fun y=>WeightedFactor.tagWire (tagAt m p y i j a d rows)).reverse++rev) []) := by
  induction cs generalizing r rev with
  | nil=>exact ⟨0,by simp [tokenListPrice],r,.nil _⟩
  | cons y cs ih=>
    obtain ⟨n,hn,h1⟩:=one_token m p y i j a d rows (cs.flatMap Recount.addrWire++s) rev r (hy y (by simp))
    obtain ⟨k,hk,z,h2⟩:=ih ((WeightedFactor.tagWire (tagAt m p y i j a d rows)).reverse++rev) none (fun t ht=>hy t (by simp [ht]))
    refine ⟨n+k,?_,z,?_⟩
    · simp [tokenListPrice] at *;omega
    · simpa [List.flatMap_cons,List.reverse_append,List.append_assoc] using ticks_join h1 h2

def supportPrice (p i j a d : ℕ) : List (List ℕ)→ℕ
 | []=>0
 | cs::ss=>2+tokenListPrice p i j a d cs+supportPrice (p+1) i j a d ss

set_option linter.unusedSimpArgs false in
theorem all_supports (m : Mode) (p i j a d : ℕ) (rows : Fin 4→List Bool) (ss : List (List ℕ)) (s rev : List Bool) (r : Reg)
    (hy:∀ cs∈ss,∀ y∈cs,∀ k,y<(rows k).length):
    ∃ n≤supportPrice p i j a d ss,∃ z,Ticks (TM2.step (machine m)) n
      (cfg .support r (tokens p) [] (ss.flatMap RawTokenStream.supportWire++s) i j a d rows [] rev [])
      (cfg .support z (tokens (p+ss.length)) [] s i j a d rows [] (((tagsAt m p i j a d rows ss).flatMap WeightedFactors.supportRecord).reverse++rev) []) := by
  induction ss generalizing p r rev with
  | nil=>exact ⟨0,by simp [supportPrice],r,by simp [tagsAt];exact .nil _⟩
  | cons cs ss ih=>
    let rest:=ss.flatMap RawTokenStream.supportWire++s
    have h0 : TM2.step (machine m) (cfg .support r (tokens p) [] ((RawTokenStream.supportWire cs)++rest) i j a d rows [] rev [])=
      some (cfg .token (some true) (tokens p) [] (cs.flatMap Recount.addrWire++false::rest) i j a d rows [] (true::rev) []) := by
      simp [RawTokenStream.supportWire,RawTokenStream.tokenWire,TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,List.append_assoc,Function.update];funext k;cases k <;> rfl
    obtain ⟨n,hn,v,h1⟩:=all_tokens m p i j a d rows cs (false::rest) (true::rev) (some true) (hy cs (by simp))
    let rr:=(cs.flatMap fun y=>WeightedFactor.tagWire (tagAt m p y i j a d rows)).reverse++true::rev
    have h2 : TM2.step (machine m) (cfg .token v (tokens p) [] (false::rest) i j a d rows [] rr [])=
      some (cfg .support (some false) (tokens (p+1)) [] rest i j a d rows [] (false::rr) []) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,RowLookup.tokens,List.replicate_succ,Function.update];funext k;cases k <;> rfl
    obtain ⟨k,hk,z,h3⟩:=ih (p+1) (false::rr) (some false) (fun xs hx=>hy xs (by simp [hx]))
    refine ⟨1+n+1+k,?_,z,?_⟩
    · simp [supportPrice] at *;omega
    · have h:=ticks_join (ticks_join (ticks_join (ticks_one h0) h1) (ticks_one h2)) h3
      simpa [rest,rr,RawTokenStream.supportWire,RawTokenStream.tokenWire,tagsAt,WeightedFactors.supportRecord,WeightedFactor.supportWire,List.flatMap_cons,List.flatMap_map,List.reverse_append,List.append_assoc,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm] using h

set_option linter.unusedSimpArgs false in
theorem reverse_tags (m : Mode) (p i j a d : ℕ) (rows : Fin 4→List Bool) (s rev out : List Bool) (r : Reg):
    Ticks (TM2.step (machine m)) (rev.length+1)
      (cfg .reverse r (tokens p) [] s i j a d rows [] rev out)
      (cfg .done none (tokens p) [] s i j a d rows [] [] (rev.reverse++out)) := by
  induction rev generalizing r out with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,putReg,go,Function.update]
  | cons b bs ih=>
    have h : TM2.step (machine m) (cfg .reverse r (tokens p) [] s i j a d rows [] (b::bs) out)=
      some (cfg .reverse (some b) (tokens p) [] s i j a d rows [] bs (b::out)) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,putReg,go,Function.update];funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using Ticks.cons h (ih (b::out) (some b))

def input (_m : Mode) (i j a d : ℕ) (rows : Fin 4→List Bool) (ss : List (List ℕ)):Cfg:=
  cfg .support none [] [] (ss.flatMap RawTokenStream.supportWire++[false]) i j a d rows [] [] []
def output (m : Mode) (i j a d : ℕ) (rows : Fin 4→List Bool) (ss : List (List ℕ)):Cfg:=
  ⟨none,none,owners (tokens ss.length) [] [] i j a d rows [] [] (WeightedFactors.wire (tagsAt m 0 i j a d rows ss))⟩
def price (m : Mode) (i j a d : ℕ) (rows : Fin 4→List Bool) (ss : List (List ℕ)):ℕ:=
  supportPrice 0 i j a d ss+(WeightedFactors.wire (tagsAt m 0 i j a d rows ss)).length+3
set_option linter.unusedSimpArgs false in
theorem encoded (m : Mode) (i j a d : ℕ) (rows : Fin 4→List Bool) (ss : List (List ℕ))
    (hv:∀ cs∈ss,∀ y∈cs,∀ k,y<(rows k).length):
    ∃ n≤price m i j a d rows ss,Ticks (TM2.step (machine m)) n (input m i j a d rows ss) (output m i j a d rows ss) := by
  let W:=(tagsAt m 0 i j a d rows ss).flatMap WeightedFactors.supportRecord
  obtain ⟨n,hn,z,h1⟩:=all_supports m 0 i j a d rows ss [false] [] none hv
  have h2 : TM2.step (machine m) (cfg .support z (tokens ss.length) [] [false] i j a d rows [] W.reverse [])=
      some (cfg .reverse (some false) (tokens ss.length) [] [] i j a d rows [] (false::W.reverse) []) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
  have h3:=reverse_tags m ss.length i j a d rows [] (false::W.reverse) [] (some false)
  have h4 : TM2.step (machine m) (cfg .done none (tokens ss.length) [] [] i j a d rows [] [] (WeightedFactors.wire (tagsAt m 0 i j a d rows ss)))=some (output m i j a d rows ss):=rfl
  have h1':Ticks (TM2.step (machine m)) n (input m i j a d rows ss) (cfg .support z (tokens ss.length) [] [false] i j a d rows [] W.reverse []) := by simpa [input,W,RowLookup.tokens] using h1
  have h3':Ticks (TM2.step (machine m)) ((WeightedFactors.wire (tagsAt m 0 i j a d rows ss)).length+1)
      (cfg .reverse (some false) (tokens ss.length) [] [] i j a d rows [] (false::W.reverse) [])
      (cfg .done none (tokens ss.length) [] [] i j a d rows [] [] (WeightedFactors.wire (tagsAt m 0 i j a d rows ss))) := by
    simpa [WeightedFactors.wire,W,List.reverse_cons,List.append_assoc,Nat.add_comm] using h3
  exact ⟨n+1+((WeightedFactors.wire (tagsAt m 0 i j a d rows ss)).length+1)+1,by unfold price;omega,
    ticks_join (ticks_join (ticks_join h1' (ticks_one h2)) h3') (ticks_one h4)⟩
end SharpSparseBases.Algorithm.Binary.TokenTagStream

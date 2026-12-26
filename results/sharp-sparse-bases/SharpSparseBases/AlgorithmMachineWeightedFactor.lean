module
public import SharpSparseBases.AlgorithmMachineWeightedTag
public import SharpSparseBases.AlgorithmMachineCompactFactor

/-! Each literal token membership tag is parsed from an actual Boolean
word. Its exact finite factor is expanded, and the whole support factor
is physically serialized as a complete compact factor record. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedFactor
open Turing ConditionalTM2 CountedStackCompiler StackLinker
abbrev Tag:=WeightedTag.Tag
def tagBits : Tag→List Bool
  | .hit a b=>[false,a,b,false,false]
  | .paired a b c d=>[true,a,b,c,d]
def decode (k a b c d : Bool) : Tag:=if k then .paired a b c d else .hit a b
def tagWire (t : Tag) : List Bool:=true::tagBits t
def supportWire (ts : List Tag) : List Bool:= ts.flatMap tagWire++[false]
def supportFactor (ts : List Tag) : Factor:=ts.flatMap WeightedTag.factor
inductive Bank | mono (k : TinyMono.Bank) | source | work | out deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase
 | next | kind | a (k : Bool) | b (k a : Bool) | c (k a b : Bool) | d (k a b c : Bool)
 | reset (t : Tag) | tag (p : WeightedTag.Phase) | reverse | emit | done | error
deriving DecidableEq, Repr, Fintype
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def layout : Layout WeightedTag.Alphabet Alphabet:=⟨⟨Bank.mono,fun _ _ h=>Bank.mono.inj h⟩,fun _=>Equiv.refl Bool⟩
def read (f : Bool→Phase) : Stmt:=.pop .source (fun _ x=>x) (.goto fun r=>r.elim .error f)
def machine : Phase→Stmt
 | .next=>.pop .source (fun _ x=>x) (.branch (·=some true) (.goto fun _=>.kind)
      (.branch (·=some false) (.push (.mono .out) (fun _=>false) (.goto fun _=>.reverse)) (.goto fun _=>.error)))
 | .kind=>read Phase.a
 | .a k=>read (Phase.b k)
 | .b k a=>read (Phase.c k a)
 | .c k a b=>read (Phase.d k a b)
 | .d k a b c=>.pop .source (fun _ x=>x) (.branch Option.isSome
      (.goto fun r=>.reset (decode k a b c (r.getD false))) (.goto fun _=>.error))
 | .reset t=>.load (fun _=>none) (.goto fun _=>.tag (.loop t 0))
 | .tag p=>relocate layout Phase.tag (fun _=>.next) (WeightedTag.machine p)
 | .reverse=>.pop (.mono .out) (fun _ x=>x) (.branch Option.isSome
      (.push .work (fun r=>r.getD false) (.goto fun _=>.reverse))
      (.push .out (fun _=>false) (.push .out (fun _=>false) (.goto fun _=>.emit))))
 | .emit=>.pop .work (fun _ x=>x) (.branch Option.isSome
      (.push .out (fun r=>r.getD false) (.push .out (fun _=>true) (.goto fun _=>.emit)))
      (.push .out (fun _=>true) (.goto fun _=>.done)))
 | .done | .error=>.halt
def owners (et ct rev source work out : List Bool) : Bank→List Bool
 | .mono k=>TinyMono.owners [] et ct [] [] rev k
 | .source=>source | .work=>work | .out=>out
def cfg (p : Phase) (r : Reg) (et ct rev source work out : List Bool) : Cfg:=
 ⟨some p,r,owners et ct rev source work out⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
 cases p with
 | tag p=>rw [machine,relocate_calls];exact WeightedTag.stack_calls p
 | reset _ | next | kind | a _ | b _ _ | c _ _ _ | d _ _ _ _ | reverse | emit | done | error=>decide +revert

-- Clearing the register between a decoded tag and the child is a paid
-- transition: the finite tag is retained in the controller label.

set_option linter.unusedSimpArgs false in
theorem read_flags (k a b c d : Bool) (et ct rev tail out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) 7
      (cfg .next r et ct rev (true::k::a::b::c::d::tail) [] out)
      (cfg (.tag (.loop (decode k a b c d) 0)) none et ct rev tail [] out) := by
  have h0 : TM2.step machine (cfg .next r et ct rev (true::k::a::b::c::d::tail) [] out)=some (cfg .kind (some true) et ct rev (k::a::b::c::d::tail) [] out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,TinyMono.owners,read,Function.update]
    funext j;cases j <;> rfl
  have h1 : TM2.step machine (cfg .kind (some true) et ct rev (k::a::b::c::d::tail) [] out)=some (cfg (.a k) (some k) et ct rev (a::b::c::d::tail) [] out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,TinyMono.owners,read,Function.update]
    funext j;cases j <;> rfl
  have h2 : TM2.step machine (cfg (.a k) (some k) et ct rev (a::b::c::d::tail) [] out)=some (cfg (.b k a) (some a) et ct rev (b::c::d::tail) [] out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,TinyMono.owners,read,Function.update]
    funext j;cases j <;> rfl
  have h3 : TM2.step machine (cfg (.b k a) (some a) et ct rev (b::c::d::tail) [] out)=some (cfg (.c k a b) (some b) et ct rev (c::d::tail) [] out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,TinyMono.owners,read,Function.update]
    funext j;cases j <;> rfl
  have h4 : TM2.step machine (cfg (.c k a b) (some b) et ct rev (c::d::tail) [] out)=some (cfg (.d k a b c) (some c) et ct rev (d::tail) [] out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,TinyMono.owners,read,Function.update]
    funext j;cases j <;> rfl
  have h5 : TM2.step machine (cfg (.d k a b c) (some c) et ct rev (d::tail) [] out)=some (cfg (.reset (decode k a b c d)) (some d) et ct rev (tail) [] out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,TinyMono.owners,read,Function.update]
    funext j;cases j <;> rfl
  have h6 : TM2.step machine (cfg (.reset (decode k a b c d)) (some d) et ct rev (tail) [] out)=some (cfg (.tag (.loop (decode k a b c d) 0)) none et ct rev (tail) [] out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,TinyMono.owners,read,Function.update]
  exact Ticks.cons h0 (Ticks.cons h1 (Ticks.cons h2 (Ticks.cons h3 (Ticks.cons h4 (Ticks.cons h5 (Ticks.cons h6 (.nil _)))))))

theorem read_tag (t : Tag) (et ct rev tail out : List Bool) (r : Reg) :
    Ticks (TM2.step machine) 7
      (cfg .next r et ct rev (tagWire t++tail) [] out)
      (cfg (.tag (.loop t 0)) none et ct rev tail [] out) := by
  cases t with
  | hit a b=>simpa [tagWire,tagBits,decode] using read_flags false a b false false et ct rev tail out r
  | paired a b c d=>simpa [tagWire,tagBits,decode] using read_flags true a b c d et ct rev tail out r

theorem one_tag (b w : ℕ) (t : Tag) (rev tail out : List Bool) (r : Reg)
    (hb : 0<b) (hw : 0<w) :
    ∃ n≤7+WeightedTag.tagPrice b w,Ticks (TM2.step machine) n
      (cfg .next r (bits b 0) (bits w 0) rev (tagWire t++tail) [] out)
      (cfg .next none (bits b 0) (bits w 0)
        (((WeightedTag.factor t).flatMap (CompactEntry.monomialWire b w)).reverse++rev) tail [] out) := by
  have h₁:=read_tag t (bits b 0) (bits w 0) rev tail out r
  obtain ⟨n,hn,h⟩:=WeightedTag.encoded_tag b w t rev hb hw
  have hr : Related layout Phase.tag (fun _=>.next)
    (WeightedTag.cfg (.loop t 0) none [] (bits b 0) (bits w 0) rev)
    (cfg (.tag (.loop t 0)) none (bits b 0) (bits w 0) rev tail [] out) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change (TinyMono.owners [] (bits b 0) (bits w 0) [] [] rev k).map id=_;rw [List.map_id];rfl
  obtain ⟨s,hs,hv,hf⟩:=halt_to_next layout Phase.tag (fun _=>.next)
    WeightedTag.machine machine (fun _=>rfl) h hr
  have he : s=owners (bits b 0) (bits w 0)
      (((WeightedTag.factor t).flatMap (CompactEntry.monomialWire b w)).reverse++rev) tail [] out := by
    funext k
    cases k with
    | mono k=>have hh:=congrFun hv k;change (s (.mono k)).map id=_ at hh;simpa [owners] using hh
    | source | work | out=>apply hf;intro k;cases k <;> decide
  subst s
  exact ⟨7+n,by omega,ticks_join h₁ hs⟩

theorem tag_loop (b w : ℕ) (ts : List Tag) (rev tail out : List Bool) (r : Reg)
    (hb : 0<b) (hw : 0<w) :
    ∃ n≤ts.length*(7+WeightedTag.tagPrice b w),∃ z,
      Ticks (TM2.step machine) n
        (cfg .next r (bits b 0) (bits w 0) rev (ts.flatMap tagWire++tail) [] out)
        (cfg .next z (bits b 0) (bits w 0)
          (((supportFactor ts).flatMap (CompactEntry.monomialWire b w)).reverse++rev) tail [] out) := by
  induction ts generalizing rev r with
  | nil=>exact ⟨0,by simp,r,by simp [supportFactor];exact .nil _⟩
  | cons t ts ih=>
    obtain ⟨a,ha,h₁⟩:=one_tag b w t rev (ts.flatMap tagWire++tail) out r hb hw
    obtain ⟨c,hc,z,h₂⟩:=ih (((WeightedTag.factor t).flatMap (CompactEntry.monomialWire b w)).reverse++rev) none
    refine ⟨a+c,?_,z,?_⟩
    · simp [Nat.add_mul];omega
    · simpa [supportFactor,List.flatMap_cons,List.flatMap_append,List.reverse_append,List.append_assoc] using ticks_join h₁ h₂

set_option linter.unusedSimpArgs false in
theorem reverse_step (x : Bool) (et ct rev tail work out : List Bool) (r : Reg) :
    TM2.step machine (cfg .reverse r et ct (x::rev) tail work out)=
      some (cfg .reverse (some x) et ct rev tail (x::work) out) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,TinyMono.owners,Function.update]
  funext k;cases k with
  | mono k=>cases k <;> rfl
  | source | work | out=>rfl

theorem reverse_run (et ct rev tail work out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) rev.length (cfg .reverse r et ct rev tail work out)
      (cfg .reverse z et ct [] tail (rev.reverse++work) out) := by
  induction rev generalizing work r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>obtain ⟨z,h⟩:=ih (x::work) (some x)
                  exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (reverse_step x et ct xs tail work out r) h⟩

set_option linter.unusedSimpArgs false in
theorem emit_step (x : Bool) (et ct tail work out : List Bool) (r : Reg) :
    TM2.step machine (cfg .emit r et ct [] tail (x::work) out)=
      some (cfg .emit (some x) et ct [] tail work (true::x::out)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,TinyMono.owners,Function.update]
  funext k;cases k <;> rfl

theorem emit_run (et ct tail work out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) work.length (cfg .emit r et ct [] tail work out)
      (cfg .emit z et ct [] tail [] ((work.reverse.flatMap fun x=>[true,x])++out)) := by
  induction work generalizing out r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>obtain ⟨z,h⟩:=ih (true::x::out) (some x)
                  exact ⟨z,by simpa [List.reverse_cons,List.flatMap_append,List.append_assoc] using Ticks.cons (emit_step x et ct tail xs out r) h⟩

theorem field_eq (xs : List Bool) :
    CoeffLoad.bitField xs=(xs.flatMap fun x=>[true,x])++[false] := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [CoeffLoad.bitField,ih]

def input (b w : ℕ) (ts : List Tag) (tail out : List Bool) (r : Reg) : Cfg:=
  cfg .next r (bits b 0) (bits w 0) [] (supportWire ts++tail) [] out
def output (b w : ℕ) (ts : List Tag) (tail out : List Bool) : Cfg:=
  ⟨none,none,owners (bits b 0) (bits w 0) [] tail [] (CompactFactor.factorRecord b w (supportFactor ts)++out)⟩
def price (b w : ℕ) (ts : List Tag) : ℕ:=
  ts.length*(7+WeightedTag.tagPrice b w)+2*(CompactEntry.factorWire b w (supportFactor ts)).length+4

set_option linter.unusedSimpArgs false in
theorem encoded_support (b w : ℕ) (ts : List Tag) (tail out : List Bool) (r : Reg)
    (hb : 0<b) (hw : 0<w) :
    ∃ n≤price b w ts,Ticks (TM2.step machine) n (input b w ts tail out r)
      (output b w ts tail out) := by
  let e:=bits b 0
  let c:=bits w 0
  let f:=CompactEntry.factorWire b w (supportFactor ts)
  obtain ⟨n,hn,z,h₁⟩:=tag_loop b w ts [] (false::tail) out r hb hw
  simp only [List.append_nil] at h₁
  have h₂ : TM2.step machine (cfg .next z e c
      (((supportFactor ts).flatMap (CompactEntry.monomialWire b w)).reverse) (false::tail) [] out)=
      some (cfg .reverse (some false) e c f.reverse tail [] out) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,TinyMono.owners,Function.update,f,CompactEntry.factorWire,List.reverse_append]
    funext k;cases k with | mono k=>cases k <;> rfl | source | work | out=>rfl
  obtain ⟨z',h₃⟩:=reverse_run e c f.reverse tail [] out (some false)
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₃
  have h₄ : TM2.step machine (cfg .reverse z' e c [] tail f out)=
      some (cfg .emit none e c [] tail f (false::false::out)) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,TinyMono.owners,Function.update]
    funext k;cases k with | mono k=>cases k <;> rfl | source | work | out=>rfl
  obtain ⟨z'',h₅⟩:=emit_run e c tail f (false::false::out) none
  have h₆ : TM2.step machine (cfg .emit z'' e c [] tail [] ((f.reverse.flatMap fun x=>[true,x])++false::false::out))=
      some (cfg .done none e c [] tail [] (CompactFactor.factorRecord b w (supportFactor ts)++out)) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update,CompactFactor.factorRecord,CompactRecord.record,f,field_eq,List.append_assoc]
    funext k;cases k <;> rfl
  have h₇ : TM2.step machine (cfg .done none e c [] tail [] (CompactFactor.factorRecord b w (supportFactor ts)++out))=
      some (output b w ts tail out):=rfl
  refine ⟨n+1+f.length+1+f.length+1+1,?_,?_⟩
  · unfold price;change n+1+f.length+1+f.length+1+1≤_+2*f.length+4;omega
  have hfin:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) h₃) (ticks_one h₄)) h₅) (ticks_one h₆)) (ticks_one h₇)
  simpa [input,supportWire,List.append_assoc] using hfin

end SharpSparseBases.Algorithm.Binary.WeightedFactor

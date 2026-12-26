module
public import SharpSparseBases.AlgorithmMachineRecount

/-! Actual singleton dense-mark block to unary output-rank record.
Consume the given width and precisely that many source bits; the
one-hot position is computed by counting actual leading zeros.
Prepend the symmetric rank record to the reverse row aggregate. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoSingletonMaskRank
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | source | width | out deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | start | scan (seen:Bool) | done | error deriving DecidableEq,Fintype
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .start=>.push .out (fun _=>true) (go (.scan false))
  | .scan seen=>.pop .width (fun _ x=>x) (.branch Option.isSome
    (.pop .source (fun _ x=>x)
      (.branch (fun x=>x=some true)
        (if seen then go .error else .push .out (fun _=>true) (go (.scan true)))
        (.branch (fun x=>x=some false)
          (if seen then go (.scan true) else .push .out (fun _=>false) (go (.scan false)))
          (go .error))))
    (if seen then go .done else go .error))
  | .done | .error=>.halt
def owners (src width out:List Bool):Bank→List Bool | .source=>src | .width=>width | .out=>out
def cfg (p:Phase) (v:Reg) (src width out:List Bool):Cfg:=⟨some p,v,owners src width out⟩
def oneHot (j n:ℕ):List Bool:=List.replicate j false++true::List.replicate (n-j-1) false
def input (j n:ℕ) (tail out:List Bool):Cfg:=cfg .start none (oneHot j n++tail) (List.replicate n false) out
def output (j:ℕ) (tail out:List Bool):Cfg:=⟨none,none,owners tail [] (Recount.addrWire j++out)⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by cases p <;> first | decide | (rename_i b;cases b <;> decide)

set_option linter.unusedSimpArgs false in
theorem zero_step (seen:Bool) (src rem out:List Bool) (v:Reg):
    TM2.step machine (cfg (.scan seen) v (false::src) (false::rem) out)=
      some (cfg (.scan seen) (some false) src rem (if seen then out else false::out)):=by
  cases seen <;> simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
  all_goals funext j;cases j <;> rfl
set_option linter.unusedSimpArgs false in
theorem true_step (src rem out:List Bool) (v:Reg):
    TM2.step machine (cfg (.scan false) v (true::src) (false::rem) out)=
      some (cfg (.scan true) (some true) src rem (true::out)):=by
  simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
  funext j;cases j <;> rfl

theorem before_true (j n:ℕ) (src out:List Bool) (v:Reg):
    ∃ v',Ticks (TM2.step machine) j (cfg (.scan false) v (List.replicate j false++src) (List.replicate (j+n) false) out)
      (cfg (.scan false) v' src (List.replicate n false) (List.replicate j false++out)):=by
  induction j generalizing out v with
  | zero=>exact ⟨v,by simp;exact .nil _⟩
  | succ j ih=>
    obtain ⟨v',h⟩:=ih (false::out) (some false)
    have he:List.replicate j false++false::out=List.replicate (j+1) false++out:=by rw [List.replicate_succ',List.append_assoc];rfl
    rw [he] at h
    refine ⟨v',?_⟩
    have hstep:=ticks_one (zero_step false (List.replicate j false++src) (List.replicate (j+n) false) out v)
    have ht:=ticks_join hstep h
    have hn:j+1+n=(j+n)+1:=by omega
    rw [hn,List.replicate_succ,List.replicate_succ]
    simpa only [Nat.add_comm 1 j,List.cons_append,List.replicate_succ] using ht
theorem after_true (n:ℕ) (tail out:List Bool) (v:Reg):
    ∃ v',Ticks (TM2.step machine) n (cfg (.scan true) v (List.replicate n false++tail) (List.replicate n false) out)
      (cfg (.scan true) v' tail [] out):=by
  induction n generalizing v with
  | zero=>exact ⟨v,by simp;exact .nil _⟩
  | succ n ih=>
    obtain ⟨v',h⟩:=ih (some false)
    exact ⟨v',by
      simpa [List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using (ticks_join
        (ticks_one (zero_step true (List.replicate n false++tail) (List.replicate n false) out v)) h)⟩
theorem encoded (j n:ℕ) (h:j<n) (tail out:List Bool):
    Ticks (TM2.step machine) (n+3) (input j n tail out) (output j tail out):=by
  let z:=n-j-1
  have hn:n=j+(z+1):=by dsimp [z];omega
  have hstart:TM2.step machine (input j n tail out)=some (cfg (.scan false) none (oneHot j n++tail) (List.replicate n false) (true::out)):=by
    simp [input,machine,TM2.step,TM2.stepAux,cfg,owners,go]
    funext q;cases q <;> rfl
  obtain ⟨v,h1⟩:=before_true j (z+1) (true::List.replicate z false++tail) (true::out) none
  have h2:=ticks_one (true_step (List.replicate z false++tail) (List.replicate z false) (List.replicate j false++true::out) v)
  obtain ⟨v',h3⟩:=after_true z tail (true::List.replicate j false++true::out) (some true)
  have h4:TM2.step machine (cfg (.scan true) v' tail [] (true::List.replicate j false++true::out))=
      some (cfg .done none tail [] (true::List.replicate j false++true::out)):=by simp [machine,TM2.step,TM2.stepAux,cfg,owners,go]
  have h5:TM2.step machine (cfg .done none tail [] (true::List.replicate j false++true::out))=some (output j tail out):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,output,Recount.addrWire,List.append_assoc]
  have h1':Ticks (TM2.step machine) j (cfg (.scan false) none (oneHot j n++tail) (List.replicate n false) (true::out))
      (cfg (.scan false) v (true::List.replicate z false++tail) (List.replicate (z+1) false) (List.replicate j false++true::out)):=by
    have hsrc:oneHot j n++tail=List.replicate j false++(true::List.replicate z false++tail):=by simp only [oneHot,z,List.append_assoc,List.cons_append]
    rw [hsrc,hn]
    exact h1
  have H:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_one hstart) h1') (by simpa [List.replicate_succ] using h2)) h3) (ticks_one h4)) (ticks_one h5)
  convert H using 1
  omega
end SharpSparseBases.Algorithm.Binary.TwoSingletonMaskRank

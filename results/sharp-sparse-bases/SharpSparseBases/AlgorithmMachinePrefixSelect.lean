module
public import SharpSparseBases.AlgorithmMachinePrefixCommit

/-! Actual prefix choice followed by physical commit, on one shared
bank set. The argmax winner's real unary token owner is the append
input; original prefix is retained through the score computation.
After committing, all candidate-score scratch is empty again. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PrefixSelect
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
set_option synthInstance.maxSize 1000
abbrev Bank:=PrefixCommit.Bank
abbrev Alphabet:=PrefixCommit.Alphabet
abbrev Register:=Option Bool
inductive Phase | argmax (p:RawArgmax.Phase) | commit (p:PrefixCommit.Phase) | done | error
deriving DecidableEq, Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def rawLayout:Layout RawArgmax.Alphabet Alphabet:=
  ⟨⟨PrefixCommit.Bank.argmax,fun _ _ h=>PrefixCommit.Bank.argmax.inj h⟩,fun _=>Equiv.refl Bool⟩
def commitLayout:Layout PrefixCommit.Alphabet Alphabet:=⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def finish (r:Register):Phase:=match r with
  | some free=>.commit (.append free (.reverse .move))
  | none=>.error
def machine:Phase→Stmt
  | .argmax p=>relocate rawLayout Phase.argmax finish (RawArgmax.machine p)
  | .commit p=>relocate commitLayout Phase.commit (fun _=>.done) (PrefixCommit.machine p)
  | .done | .error=>.halt
def input (w:ℕ) (ds:List ℕ) (cs:List RawArgmax.Candidate) (pre:List ℕ):Cfg:=
  ⟨some (.argmax (.next false false)),none,PrefixCommit.owners (RawArgmax.input w ds cs).stk (PrefixRankAppend.wire pre) []⟩
def output (free:Bool) (w:ℕ) (ds:List ℕ) (pre:List ℕ):Cfg:=
  ⟨none,none,(PrefixCommit.output free w ds pre).stk⟩
def price (w:ℕ) (ds:List ℕ) (L:ℕ) (cs:List RawArgmax.Candidate) (pre:List ℕ) (j:ℕ):ℕ:=
  RawArgmax.price w ds L cs+2*(PrefixRankAppend.wire pre).length+j+2*w+13
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | argmax p=>rw [machine,relocate_calls];exact RawArgmax.stack_calls p
  | commit p=>rw [machine,relocate_calls];exact (PrefixCommit.stack_calls p).trans (by decide)
  | _=>decide
theorem encoded (w:ℕ) (ds:List ℕ) (L:ℕ) (cs:List RawArgmax.Candidate) (pre:List ℕ)
    (c:RawArgmax.Candidate) (j:ℕ)
    (hc:∀ a∈cs,a.valid w ds ∧ a.guard w ds ∧ a.token.length≤L)
    (hb:(RawArgmax.scan ds false none cs).2=some c)
    (ht:c.token=List.replicate j false):
    let free:=(RawArgmax.scan ds false none cs).1
    ∃ n≤price w ds L cs pre j,Ticks (TM2.step machine) n (input w ds cs pre)
      (output free w ds (pre++[j])) := by
  intro free
  obtain ⟨n,hn,hraw⟩:=RawArgmax.encoded w ds L cs hc
  rw [hb] at hraw
  have hr:Related rawLayout Phase.argmax finish (RawArgmax.input w ds cs) (input w ds cs pre):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change ((RawArgmax.input w ds cs).stk k).map id=_
    simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next rawLayout Phase.argmax finish
    RawArgmax.machine machine (fun _=>rfl) hraw hr
  have he:u=(PrefixCommit.input free w ds (c.pos ds) (c.neg ds) j pre).stk:=by
    funext k
    cases k with
    | argmax k=>
      have h:=congrFun hp k
      change (u (.argmax k)).map id=(RawArgmax.output free w ds (some c)).stk k at h
      simp only [List.map_id_fun,id_eq] at h
      rw [h]
      change RawArgmax.paired free (bits w 0) (MultiplierProduct.wire w ds) [] [] []
        (bits w (c.pos ds)) (bits w (c.neg ds)) [] c.token k=
        RawArgmax.paired free (bits w 0) (MultiplierProduct.wire w ds) [] [] []
        (bits w (c.pos ds)) (bits w (c.neg ds)) [] (List.replicate j false) k
      rw [ht]
    | pre=>exact hf _ (by intro k e;cases e)
    | temp=>exact hf _ (by intro k e;cases e)
  rw [he] at hu
  have hrel:Related commitLayout Phase.commit (fun _=>.done)
      (PrefixCommit.input free w ds (c.pos ds) (c.neg ds) j pre)
      ⟨some (.commit (.append free (.reverse .move))),some free,(PrefixCommit.input free w ds (c.pos ds) (c.neg ds) j pre).stk⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change ((PrefixCommit.input free w ds (c.pos ds) (c.neg ds) j pre).stk k).map id=_
    simp
  obtain ⟨v,hv,hp',_⟩:=halt_to_next commitLayout Phase.commit (fun _=>.done)
    PrefixCommit.machine machine (fun _=>rfl) (PrefixCommit.encoded free w ds (c.pos ds) (c.neg ds) j pre) hrel
  have he':v=(PrefixCommit.output free w ds (pre++[j])).stk:=by
    funext k
    have h:=congrFun hp' k
    change (v k).map id=_ at h
    simpa only [List.map_id_fun,id_eq,PrefixCommit.output] using h
  rw [he'] at hv
  have hh:TM2.step machine ⟨some .done,none,(PrefixCommit.output free w ds (pre++[j])).stk⟩=
    some (output free w ds (pre++[j])):=rfl
  exact ⟨_,by unfold price;omega,ticks_join (ticks_join hu hv) (ticks_one hh)⟩

end SharpSparseBases.Algorithm.Binary.PrefixSelect

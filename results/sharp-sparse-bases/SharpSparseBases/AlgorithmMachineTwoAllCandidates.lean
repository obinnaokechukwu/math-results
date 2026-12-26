module
public import SharpSparseBases.AlgorithmMachineTwoCandidateCycle
public import SharpSparseBases.AlgorithmMachineTwoWidthMajorant

/-! Actual exhaustive physical h=2 candidate rank loop. A descending
unary rank counter prepends each source-generated packet so the final
raw stream is in increasing rank order, with exact stable tie order. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoAllCandidates
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 0
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoCandidateCycle
abbrev Bank:=TwoCandidateCycle.Bank
abbrev Alphabet:=TwoCandidateCycle.Alphabet
abbrev Reg:=Option Bool
inductive Phase | initialize | cycle (p:TwoCandidateCycle.Phase) | next | done | error deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def layout:Layout Alphabet Alphabet:=⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
  | .initialize=>.pop .rank (fun _ x=>x) (.branch Option.isSome
      (.load (fun _=>none) (.goto fun _=>.cycle start)) (.goto fun _=>.done))
  | .cycle p=>relocate layout Phase.cycle (fun _=>.next) (TwoCandidateCycle.machine p)
  | .next=>.pop .rank (fun _ x=>x) (.branch Option.isSome
      (.load (fun _=>none) (.goto fun _=>.cycle start)) (.goto fun _=>.done))
  | .done | .error=>.halt

theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | cycle p=>rw [machine,relocate_calls];exact TwoCandidateCycle.stack_calls p
  | _=>decide

def state (p:Phase) (g:CBank→List Bool) (tmpl:TwoCandidateRearm.Scratch→List Bool) (n:ℕ) (out:List Bool):Cfg:=
  ⟨some p,none,owners g tmpl (List.replicate n false) [] [] [] out⟩

theorem pop_succ (p:Phase) (hp:p=.next ∨ p=.initialize) (g:CBank→List Bool)
    (tmpl:TwoCandidateRearm.Scratch→List Bool) (n:ℕ) (out:List Bool):
    TM2.step machine (state p g tmpl (n+1) out)=some (state (.cycle start) g tmpl n out):=by
  rcases hp with rfl|rfl <;>
    simp [machine,TM2.step,TM2.stepAux,state,owners,List.replicate_succ ]
  all_goals funext j;cases j <;> rfl

theorem pop_zero (p:Phase) (hp:p=.next ∨ p=.initialize) (g:CBank→List Bool)
    (tmpl:TwoCandidateRearm.Scratch→List Bool) (out:List Bool):
    TM2.step machine (state p g tmpl 0 out)=some (state .done g tmpl 0 out):=by
  rcases hp with rfl|rfl <;>
    simp [machine,TM2.step,TM2.stepAux,state,owners ]

variable {N R r p:ℕ} {Z:Fin 0→Type}
def candidates (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (n:ℕ) (hn:n≤N):List RawArgmax.Candidate:=
  List.ofFn fun i:Fin n=>candidate T k B l pre ⟨i.val,i.isLt.trans_le hn⟩ hR hr

theorem candidates_succ (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (n:ℕ) (hn:n+1≤N):
    candidates T k B l pre hR hr (n+1) hn=
      candidates T k B l pre hR hr n (by omega)++[candidate T k B l pre ⟨n,by omega⟩ hR hr]:=by
  unfold candidates
  rw [List.ofFn_succ']
  simp [List.concat_eq_append]

theorem cycle_run (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (i:Fin N)
    (hf:∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B) (g:CBank→List Bool) (out:List Bool)
    (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j):
    ∃ t,Ticks (TM2.step machine) t
      (state (.cycle start) g (template T k B l pre hR hr) i.val out)
      (state .next (TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk
        (template T k B l pre hR hr) i.val ((candidate T k B l pre i hR hr).wire++out)):=by
  obtain ⟨t,h⟩:=actual_cycle T k B l pre i hR hr hN hf g out hg
  have hb:Related layout Phase.cycle (fun _=>.next)
      (cfg start g (template T k B l pre hR hr) (List.replicate i.val false) [] [] [] out)
      (state (.cycle start) g (template T k B l pre hR hr) i.val out):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (_:List Bool).map id=_;rw [List.map_id];rfl
  obtain ⟨u,hu,hp,_⟩:=halt_to_next layout Phase.cycle (fun _=>.next) TwoCandidateCycle.machine machine
    (fun _=>rfl) h hb
  have he:u=owners (TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk
      (template T k B l pre hR hr) (List.replicate i.val false) [] [] [] ((candidate T k B l pre i hR hr).wire++out):=by
    funext j;have h:=congrFun hp j;change (u j).map id=_ at h;rw [List.map_id] at h;exact h
  subst u;exact ⟨t,hu⟩

theorem actual_loop (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B)
    (n:ℕ) (hn:n≤N) (g:CBank→List Bool) (out:List Bool)
    (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j):
    ∃ t g',Ticks (TM2.step machine) t (state .next g (template T k B l pre hR hr) n out)
      ⟨none,none,owners g' (template T k B l pre hR hr) [] [] [] []
        ((candidates T k B l pre hR hr n hn).flatMap RawArgmax.Candidate.wire++out)⟩ ∧
      (∀ j,TwoCandidateRearm.kept j=true→g' j=(TwoTableCandidate.input T k B l pre hR hr).stk j):=by
  induction n generalizing g out with
  | zero =>
    refine ⟨2,g,?_,hg⟩
    have h:=ticks_join (ticks_one (pop_zero .next (.inl rfl) g (template T k B l pre hR hr) out)) (ticks_one (show TM2.step machine (state .done g (template T k B l pre hR hr) 0 out)=some ⟨none,none,owners g (template T k B l pre hR hr) [] [] [] [] out⟩ from rfl))
    simpa [candidates] using h
  | succ n ih=>
    let i:Fin N:=⟨n,by omega⟩
    let g':= (TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk
    let out':=(candidate T k B l pre i hR hr).wire++out
    have h1:=ticks_one (pop_succ .next (.inl rfl) g (template T k B l pre hR hr) n out)
    obtain ⟨t,h2⟩:=cycle_run T k B l pre hR hr hN i (hf i) g out hg
    obtain ⟨u,g'',h3,hg'⟩:=ih (by omega) g' out' (preserved T k B l pre i hR hr)
    refine ⟨1+t+u,g'',?_,hg'⟩
    rw [candidates_succ T k B l pre hR hr n hn,List.flatMap_append]
    simpa [out',i,List.append_assoc,g'] using ticks_join (ticks_join h1 h2) h3

theorem actual_all (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B)
    (g:CBank→List Bool) (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j):
    ∃ t g',Ticks (TM2.step machine) t (state .next g (template T k B l pre hR hr) N [false])
      ⟨none,none,owners g' (template T k B l pre hR hr) [] [] [] []
       (RawArgmax.wire (candidates T k B l pre hR hr N le_rfl))⟩ ∧
      (∀ j,TwoCandidateRearm.kept j=true→g' j=(TwoTableCandidate.input T k B l pre hR hr).stk j):=
  actual_loop T k B l pre hR hr hN hf N le_rfl g [false] hg
end SharpSparseBases.Algorithm.Binary.TwoAllCandidates

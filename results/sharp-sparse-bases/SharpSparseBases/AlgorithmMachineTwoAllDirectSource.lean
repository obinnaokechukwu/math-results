module
public import SharpSparseBases.AlgorithmMachineTwoAllTrialsTape

/-! Actual complete direct parameter enumeration linked to repeated
source trials, from original unary row/label dimensions and literal
table/marks. The enumerated descriptor queue has a single physical
owner; it is not a supplied list of parameter choices. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoAllDirectSource
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option linter.unusedTactic false
abbrev EBank:=TwoThresholdTriples.Bank
abbrev AABank:=TwoAllTrials.Bank
abbrev Bank:=EBank⊕(AABank⊕Unit)
local instance eEq : DecidableEq EBank:=inferInstance
local instance cEq : DecidableEq TwoAllTrials.Child:=inferInstance
local instance rEq : DecidableEq TwoTrialRetire.Bank:=inferInstance
local instance aEq : DecidableEq AABank:=inferInstance
local instance bEq : DecidableEq Bank:=inferInstance
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | seed (p:TwoTemplateBits.Phase) | enumerate (p:TwoThresholdTriples.Phase)
  | all (p:TwoAllTrials.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def rOwner:AABank:=TwoAllTrials.childSlot (.inr (.inl (TwoLibraryOps.base .zeroC)))
def seedSlot:TwoTemplateBits.Bank→Bank
  | .source=>.inr (.inl rOwner) | .saved=>.inr (.inr ()) | .out=>.inl .lRem
def seedLayout:Layout TwoTemplateBits.Alphabet Alphabet:=
  ⟨⟨seedSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def enumSlot:EBank→Bank
  | .out=>.inr (.inl TwoAllTrials.streamOwner)
  | j=>.inl j
def enumLayout:Layout TwoThresholdTriples.Alphabet Alphabet:=
  ⟨⟨enumSlot,by intro a b h;cases a <;> cases b <;> first | rfl | (cases h <;> rfl)⟩,fun _=>Equiv.refl Bool⟩
def allLayout:Layout TwoAllTrials.Alphabet Alphabet:=
  ⟨⟨fun j=>.inr (.inl j),fun _ _ h=>Sum.inl.inj (Sum.inr.inj h)⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
  | .seed p=>relocate seedLayout Phase.seed (fun _=>.enumerate .lNext) (TwoTemplateBits.machine .ones p)
  | .enumerate p=>relocate enumLayout Phase.enumerate (fun _=>.all .next) (TwoThresholdTriples.machine p)
  | .all p=>relocate allLayout Phase.all (fun _=>.done) (TwoAllTrials.machine p)
  | .done=>.halt
def owners (enum:EBank→List Bool) (all:AABank→List Bool):Bank→List Bool
  | .inl .out=>[] | .inl j=>enum j | .inr (.inl j)=>all j | _=>[]
def cfg (q:Option Phase) (enum:EBank→List Bool) (all:AABank→List Bool):Cfg:=⟨q,none,owners enum all⟩
variable {N R r:ℕ}
def initial (T:TwoTable R r N):Cfg:=
  cfg (some (.seed .init)) (TwoThresholdTriples.owners 0 0 0 1 2 1 0 0 [] [])
    (TwoAllTrials.owners (TwoAllTrials.ready T [false]) [false] [] [])
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | seed p=>rw [machine,relocate_calls];exact (TwoTemplateBits.stack_calls _ p).trans (by decide)
  | enumerate p=>rw [machine,relocate_calls];exact (TwoThresholdTriples.stack_calls p).trans (by decide)
  | all p=>rw [machine,relocate_calls];exact TwoAllTrials.calls p
  | done=>decide
theorem r_exact (T:TwoTable R r N):
    TwoAllTrials.ready T [false] (.inr (.inl (TwoLibraryOps.base .zeroC)))=List.replicate r false:=rfl
theorem seed_stage (T:TwoTable R r N):
    Ticks (TM2.step machine) (2*r+5) (initial T)
      (cfg (some (.enumerate .lNext)) (TwoThresholdTriples.owners r 0 0 1 2 1 0 0 [] [])
        (TwoAllTrials.owners (TwoAllTrials.ready T [false]) [false] [] [])):=by
  have h:=TwoTemplateBits.repeat_run .ones (Or.inr rfl) (List.replicate r false) [] none
  simp only [List.length_replicate,List.append_nil] at h
  have hr:Related seedLayout Phase.seed (fun _=>.enumerate .lNext)
      (TwoTemplateBits.cfg (some .init) none (List.replicate r false) [] []) (initial T):=by
    refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,seedLayout,seedSlot,initial,cfg,owners,rOwner,
      TwoAllTrials.childSlot,TwoAllTrials.owners,TwoThresholdTriples.owners,TwoThresholdTriples.tok,TwoTemplateBits.cfg,
      TwoTemplateBits.owners,r_exact]
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next seedLayout Phase.seed (fun _=>.enumerate .lNext)
      (TwoTemplateBits.machine .ones) machine (fun _=>rfl) h hr
  have e:z=owners (TwoThresholdTriples.owners r 0 0 1 2 1 0 0 [] [])
        (TwoAllTrials.owners (TwoAllTrials.ready T [false]) [false] [] []):=by
    funext j
    cases j with
    | inl j=>
      by_cases hj:j=.lRem
      · subst j
        have h:=congrFun hp .out
        change (z (.inl .lRem)).map id=List.replicate r true at h
        simpa [owners,TwoThresholdTriples.owners,TwoThresholdTriples.tok] using h
      · rw [hf (.inl j) (by intro k;cases k <;> simp [seedLayout,seedSlot,hj])]
        cases j <;> first | exact (hj rfl).elim | rfl
    | inr j=>cases j with
      | inr j=>have h:=congrFun hp .saved;change (z (.inr (.inr ()))).map id=[] at h;cases j;simpa [owners] using h
      | inl j=>
        by_cases h:j=rOwner
        · subst j;have h:=congrFun hp .source;change (z (.inr (.inl rOwner))).map id=List.replicate r false at h
          simpa [owners,rOwner,TwoAllTrials.childSlot,TwoAllTrials.owners,r_exact] using h
        · exact hf _ (by intro k;cases k <;> simp [seedLayout,seedSlot,h])
  subst z;exact hz

theorem enum_stage (T:TwoTable R r N):
    ∃ n≤r*TwoThresholdTriples.lClock (r+1) 0+2,Ticks (TM2.step machine) n
      (cfg (some (.enumerate .lNext)) (TwoThresholdTriples.owners r 0 0 1 2 1 0 0 [] [])
        (TwoAllTrials.owners (TwoAllTrials.ready T [false]) [false] [] []))
      (cfg (some (.all .next)) (TwoThresholdTriples.owners 0 0 0 (r+1) 2 1 0 0 [] [])
        (TwoAllTrials.input T).stk):=by
  obtain ⟨n,hn,h⟩:=TwoThresholdTriples.encoded_source_attempts r
  have hr:Related enumLayout Phase.enumerate (fun _=>.all .next)
      (TwoThresholdTriples.cfg (some .lNext) none r 0 0 1 2 1 0 0 [] [false])
      (cfg (some (.enumerate .lNext)) (TwoThresholdTriples.owners r 0 0 1 2 1 0 0 [] [])
        (TwoAllTrials.owners (TwoAllTrials.ready T [false]) [false] [] [])):=by
    refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> first | rfl | simp [project,enumLayout,enumSlot,cfg,owners,TwoThresholdTriples.cfg,TwoThresholdTriples.owners]
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next enumLayout Phase.enumerate (fun _=>.all .next)
      TwoThresholdTriples.machine machine (fun _=>rfl) h hr
  have e:z=owners (TwoThresholdTriples.owners 0 0 0 (r+1) 2 1 0 0 [] []) (TwoAllTrials.input T).stk:=by
    funext j;cases j with
    | inl j=>
      by_cases hj:j=.out
      · subst j;exact hf _ (by intro j;cases j <;> simp [enumLayout,enumSlot])
      · have h:=congrFun hp j
        change (z (enumSlot j)).map id=TwoThresholdTriples.owners 0 0 0 (r+1) 2 1 0 0 [] ((TwoThresholdTriples.directAttempts r).reverse.flatMap TwoThresholdTriples.tripleRecord++[false]) j at h
        have hs:enumSlot j=.inl j:=by cases j <;> first | rfl | exact (hj rfl).elim
        rw [hs,List.map_id] at h
        rw [h]
        cases j <;> first | rfl | exact (hj rfl).elim
    | inr j=>cases j with
      | inr j=>exact hf _ (by intro j;cases j <;> simp [enumLayout,enumSlot])
      | inl j=>by_cases hj:j=TwoAllTrials.streamOwner
               · subst j;have h:=congrFun hp .out
                 simpa [project,enumLayout,enumSlot,owners,TwoThresholdTriples.owners,TwoAllTrials.input,TwoAllTrials.cfg,TwoAllTrials.owners,TwoAllTrials.streamOwner] using h
               · have h:=hf (.inr (.inl j)) (by intro k;cases k <;> simp [enumLayout,enumSlot,hj])
                 rw [h];cases j with
                 | inl j=>cases j <;> rfl
                 | inr b=>cases b <;> first | exact (hj rfl).elim | rfl
  subst z;exact ⟨n,hn,hz⟩
def clock (X r:ℕ):ℕ:=2*r+5+(r*TwoThresholdTriples.lClock (r+1) 0+2)+TwoAllTrials.allClock X+1
theorem actual (X:ℕ) (T:TwoTable R r N) (hR:0<R) (hr:0<r) (hN:0<N)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X):
    ∃ n≤clock X r,Ticks (TM2.step machine) n (initial T)
      (cfg none (TwoThresholdTriples.owners 0 0 0 (r+1) 2 1 0 0 [] []) (TwoAllTrials.output T).stk):=by
  have h1:=seed_stage T
  obtain ⟨n,hn,h2⟩:=enum_stage T
  obtain ⟨m,hm,h⟩:=TwoAllTrials.actual_all_direct X T hR hr hN hNX hRX hrX
  have hr':Related allLayout Phase.all (fun _=>.done) (TwoAllTrials.input T)
      (cfg (some (.all .next)) (TwoThresholdTriples.owners 0 0 0 (r+1) 2 1 0 0 [] []) (TwoAllTrials.input T).stk):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change ((TwoAllTrials.input T).stk j).map id=_;simp
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next allLayout Phase.all (fun _=>.done) TwoAllTrials.machine machine (fun _=>rfl) h hr'
  have e:z=owners (TwoThresholdTriples.owners 0 0 0 (r+1) 2 1 0 0 [] []) (TwoAllTrials.output T).stk:=by
    funext j;cases j with
    | inl j=>rw [hf (.inl j) (by intro k e;change Sum.inl j=Sum.inr (Sum.inl k) at e;cases e)];cases j <;> rfl
    | inr j=>cases j with
      | inr j=>exact hf (.inr (.inr j)) (by intro k e;change Sum.inr (Sum.inr j)=Sum.inr (Sum.inl k) at e;cases e)
      | inl j=>have h:=congrFun hp j;change (z (.inr (.inl j))).map id=_ at h;simpa [owners,TwoAllTrials.output,TwoAllTrials.cfg] using h
  subst z
  refine ⟨2*r+5+n+m+1,by unfold clock;omega,ticks_join (ticks_join (ticks_join h1 h2) hz) (ticks_one rfl)⟩
end SharpSparseBases.Algorithm.Binary.TwoAllDirectSource

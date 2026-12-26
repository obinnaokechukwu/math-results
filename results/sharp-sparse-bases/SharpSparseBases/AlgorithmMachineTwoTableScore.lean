module
public import SharpSparseBases.AlgorithmMachineTwoTableLoopOrder

/-! Original explicit table and selected prefix to one complete
physical first/pair conditional-score contribution. The actual generated
job stream owner is statically aliased to the raw coefficient evaluator.
No row descriptor list, job list, or coefficient oracle is supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTableScore
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 0
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoTableLoopSource
abbrev Bank:=TwoTableLoop.Bank⊕RawScoreLoop.Bank
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | generate (p:TwoTableLoop.Phase) | score (p:RawScoreLoop.Phase) | finish | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def producerOut:TwoTableLoop.Bank:=.job TwoFrameRearm.outBank
def producerLayout:Layout TwoTableLoop.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def scoreSlot (j:RawScoreLoop.Bank):Bank:=if j=RawScoreLoop.stream then .inl producerOut else .inr j
def scoreLayout:Layout RawScoreLoop.Alphabet Alphabet:=⟨⟨scoreSlot,by
  intro a b h
  by_cases ha:a=RawScoreLoop.stream <;> by_cases hb:b=RawScoreLoop.stream
  · exact ha.trans hb.symm
  · simp [scoreSlot,ha,hb] at h
  · simp [scoreSlot,ha,hb] at h
  · simpa [scoreSlot,ha,hb] using h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (pair a:Bool):Phase→Stmt
  | .generate p=>relocate producerLayout Phase.generate (fun _=>.score .next) (TwoTableLoop.machine pair a p)
  | .score p=>relocate scoreLayout Phase.score (fun _=>.finish) (RawScoreLoop.machine p)
  | .finish=>.load (fun _=>none) (.goto fun _=>.done)
  | .done=>.halt
def owners (g:TwoTableLoop.Bank→List Bool) (s:RawScoreLoop.Bank→List Bool):Bank→List Bool
  | .inl j=>g j | .inr j=>s j
def ready (v pos neg:ℕ):RawScoreLoop.Bank→List Bool:=
  Function.update (RawScoreLoop.input v pos neg [1] []).stk RawScoreLoop.stream []
variable {N R r p:ℕ} {Z:Fin 0→Type}
def generateIn (pair:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):TwoTableLoop.Bank→List Bool:=
  TwoTableLoop.owners (initialJob T pre [false]) (template pair B V l k weight T pre hR hr)
    (LocalOdometer.initialState (rad pair R r))
def generateOut (pair a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):TwoTableLoop.Bank→List Bool:=
  TwoTableLoop.owners (actualJobs pair a B V l k weight T pre hR hr [false] (count pair R r))
    (template pair B V l k weight T pre hR hr) (state pair R r (count pair R r))
def input (pair:Bool) (B V l k weight pos neg:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):Cfg :=
  ⟨some (.generate TwoTableLoop.start),none,owners (generateIn pair B V l k weight T pre hR hr) (ready V pos neg)⟩
def output (pair a:Bool) (B V l k weight pos neg:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):Cfg :=
  ⟨none,none,owners (Function.update (generateOut pair a B V l k weight T pre hR hr) producerOut [])
    (RawScoreLoop.output V pos neg [1]).stk⟩
theorem stack_calls (pair a:Bool) (p:Phase):stackCalls (machine pair a p)≤5:=by
  cases p with
  | generate p=>rw [machine,relocate_calls];exact TwoTableLoop.stack_calls pair a p
  | score p=>rw [machine,relocate_calls];have h:=RawScoreLoop.stack_calls p;omega
  | _=>simp [machine,stackCalls]

theorem encoded (pair a:Bool) (B V l k weight pos neg:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hf:∀ j,occurrenceCount pre j+l≤B)
    (hk:k≤B+1) (hV:TwoCountJobs.width N B≤V) (hw:weight<2^V)
    (hp:pos+RawScoreLoop.sumPos [1] (generatedJobs pair a B V l k weight T pre hR hr)<2^V)
    (hn:neg+RawScoreLoop.sumNeg [1] (generatedJobs pair a B V l k weight T pre hR hr)<2^V):
    ∃ t,Ticks (TM2.step (machine pair a)) t
      (input pair B V l k weight pos neg T pre hR hr)
      (output pair a B V l k weight
        (pos+RawScoreLoop.sumPos [1] (generatedJobs pair a B V l k weight T pre hR hr))
        (neg+RawScoreLoop.sumNeg [1] (generatedJobs pair a B V l k weight T pre hR hr)) T pre hR hr):=by
  let js:=generatedJobs pair a B V l k weight T pre hR hr
  let gI:=generateIn pair B V l k weight T pre hR hr
  let gO:=generateOut pair a B V l k weight T pre hR hr
  let sI:=ready V pos neg
  let sO:=(RawScoreLoop.output V (pos+RawScoreLoop.sumPos [1] js) (neg+RawScoreLoop.sumNeg [1] js) [1]).stk
  obtain ⟨t,h⟩:=actual_loop pair a B V l k weight T pre hR hr [false] hN hf
  have hR':Related producerLayout Phase.generate (fun _=>.score .next)
      ⟨some TwoTableLoop.start,none,gI⟩ (input pair B V l k weight pos neg T pre hR hr):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (gI j).map id=_;simp
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next producerLayout Phase.generate (fun _=>.score .next)
    (TwoTableLoop.machine pair a) (machine pair a) (fun _=>rfl) h hR'
  have he:u=owners gO sI:=by
    funext q;cases q with
    | inl q=>have h:=congrFun huv q;change (u (.inl q)).map id=_ at h;rw [List.map_id] at h;exact h
    | inr q=>exact huf _ (by intro k e;cases e)
  subst u
  have hstream:gO producerOut=js.flatMap RawScoreLoop.Job.wire++[false]:=
    generated_stream pair a B V l k weight T pre hR hr [false]
  have hj:∀ j∈js,j.Valid [1] ∧ j.accWidth=V:=by
    intro j hj
    refine ⟨generated_valid pair a B V l k weight T pre hR hr hN hf hk hV hw j hj,?_⟩
    change j∈generatedJobs pair a B V l k weight T pre hR hr at hj
    rw [generatedJobs,List.mem_reverse,List.mem_ofFn] at hj
    obtain ⟨n,rfl⟩:=hj
    exact TwoCountJobs.accWidth B V l k weight a (occurrenceCount pre) (kindAt pair T hR hr n.val) hV
  obtain ⟨n,hn',hS⟩:=RawScoreLoop.encoded V pos neg [1] js hj hp hn
  have hRS:Related scoreLayout Phase.score (fun _=>.finish)
      (RawScoreLoop.input V pos neg [1] js) ⟨some (.score .next),none,owners gO sI⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext q
    change ((owners gO sI (scoreSlot q))).map id=_
    rw [List.map_id]
    by_cases hq:q=RawScoreLoop.stream
    · subst q;rw [scoreSlot,ite_eq_left rfl,owners,hstream];rfl
    · rw [scoreSlot,ite_eq_right hq,owners]
      change Function.update (RawScoreLoop.input V pos neg [1] []).stk RawScoreLoop.stream [] q=_
      rw [Function.update_of_ne hq]
      cases q with
      | inl q=>cases q <;> rfl
      | inr q=>cases q <;> rename_i j <;> cases j <;> first | rfl | contradiction
  obtain ⟨z,hz,hzv,hzf⟩:=halt_to_next scoreLayout Phase.score (fun _=>.finish)
    RawScoreLoop.machine (machine pair a) (fun _=>rfl) hS hRS
  have hget (q:RawScoreLoop.Bank):z (scoreSlot q)=sO q:=by
    have h:=congrFun hzv q;change (z (scoreSlot q)).map id=_ at h;rw [List.map_id] at h;exact h
  have he:z=owners (Function.update gO producerOut []) sO:=by
    funext q;cases q with
    | inl q=>
      by_cases hq:q=producerOut
      · subst q;have h:=hget RawScoreLoop.stream;rw [scoreSlot,ite_eq_left rfl] at h
        rw [owners,Function.update_self];exact h
      · have h:=hzf (.inl q) (by
          intro k;change Sum.inl q≠scoreSlot k
          by_cases hk:k=RawScoreLoop.stream
          · rw [scoreSlot,ite_eq_left hk];intro e;exact hq (Sum.inl.inj e)
          · rw [scoreSlot,ite_eq_right hk];intro e;cases e)
        rw [h];simp [owners,Function.update_of_ne hq]
    | inr q=>
      by_cases hq:q=RawScoreLoop.stream
      · subst q
        have h:=hzf (.inr RawScoreLoop.stream) (by
          intro k;change Sum.inr RawScoreLoop.stream≠scoreSlot k
          by_cases hk:k=RawScoreLoop.stream
          · rw [scoreSlot,ite_eq_left hk];intro e;cases e
          · rw [scoreSlot,ite_eq_right hk];intro e;exact hk (Sum.inr.inj e).symm)
        rw [h];rfl
      · have h:=hget q;rw [scoreSlot,ite_eq_right hq] at h;exact h
  subst z
  have hF:TM2.step (machine pair a) ⟨some .finish,some false,owners (Function.update gO producerOut []) sO⟩=
      some ⟨some .done,none,owners (Function.update gO producerOut []) sO⟩:=rfl
  exact ⟨_,ticks_join (ticks_join (ticks_join hu hz) (ticks_one hF)) (ticks_one rfl)⟩
end SharpSparseBases.Algorithm.Binary.TwoTableScore

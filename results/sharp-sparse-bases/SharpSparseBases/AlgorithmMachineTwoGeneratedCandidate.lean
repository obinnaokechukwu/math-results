module
public import SharpSparseBases.AlgorithmMachineTwoWeightedSource

/-! Full actual h2 candidate score from literal raw source descriptors,
with physical shared scale words. Numerators are copied from the two
retained weights; both subsequent generated raw streams are statically
aliased to their actual consumers. No supplied per-job weights, factor
lists, coefficient values, or score oracle. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoGeneratedCandidate
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 0
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoCountJobs TwoScoreSource TwoJobSourceStream TwoWeightedSource
abbrev Bank := TwoWeightInject.Bank ⊕ (TwoJobStream.Bank ⊕ RawScoreLoop.Bank)
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | inject (p : TwoWeightInject.Phase) | resetProducer
  | produce (p : TwoJobStream.Phase) | resetScore | score (p : RawScoreLoop.Phase)
  | finish | done deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def producerRaw : TwoJobStream.Bank:=.inr ()
def producerOut : TwoJobStream.Bank:=.inl (.writer none)
def injectLayout : Layout TwoWeightInject.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def producerSlot (k : TwoJobStream.Bank):Bank:=if k=producerRaw then .inl .out else .inr (.inl k)
def producerLayout : Layout TwoJobStream.Alphabet Alphabet:=
  ⟨⟨producerSlot,by
    intro a b h
    by_cases ha:a=producerRaw <;> by_cases hb:b=producerRaw
    · exact ha.trans hb.symm
    · simp [producerSlot,ha,hb] at h
    · simp [producerSlot,ha,hb] at h
    · simpa [producerSlot,ha,hb] using h⟩,fun _=>Equiv.refl Bool⟩
def scoreSlot (k : RawScoreLoop.Bank):Bank:=if k=RawScoreLoop.stream then .inr (.inl producerOut) else .inr (.inr k)
def scoreLayout : Layout RawScoreLoop.Alphabet Alphabet:=
  ⟨⟨scoreSlot,by
    intro a b h
    by_cases ha:a=RawScoreLoop.stream <;> by_cases hb:b=RawScoreLoop.stream
    · exact ha.trans hb.symm
    · simp [scoreSlot,ha,hb] at h
    · simp [scoreSlot,ha,hb] at h
    · simpa [scoreSlot,ha,hb] using h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .inject p=>relocate injectLayout Phase.inject (fun _=>.resetProducer) (TwoWeightInject.machine p)
  | .resetProducer=>.load (fun _=>none) (.goto fun _=>.produce .next)
  | .produce p=>relocate producerLayout Phase.produce (fun _=>.resetScore) (TwoJobStream.machine p)
  | .resetScore=>.load (fun _=>none) (.goto fun _=>.score .next)
  | .score p=>relocate scoreLayout Phase.score (fun _=>.finish) (RawScoreLoop.machine p)
  | .finish=>.load (fun _=>none) (.goto fun _=>.done)
  | .done=>.halt
def owners (inject : TwoWeightInject.Bank→List Bool) (prod : TwoJobStream.Bank→List Bool)
    (score : RawScoreLoop.Bank→List Bool) : Bank→List Bool
  | .inl q=>inject q | .inr (.inl q)=>prod q | .inr (.inr q)=>score q
def prodIn (w l : ℕ) := (TwoJobStream.input w l [] [false]).stk
def scoreIn (v : ℕ) : RawScoreLoop.Bank→List Bool :=
  Function.update (RawScoreLoop.input v 0 0 [1] []).stk RawScoreLoop.stream []
variable {N R r : ℕ} {Z : Fin 0→Type}
def input (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l : ℕ) (f : Fin N→ℕ) : Cfg :=
  ⟨some (.inject .next),none,owners
    (TwoWeightInject.input (weights T k B) (TwoWeightInject.rawStream (candidatePackets T k B l f)) [false]).stk
    (prodIn (width N B) l) (scoreIn (scaleWidth N B R r))⟩
def positive (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l : ℕ) (f : Fin N→ℕ):ℕ:=
  2*initialTwoKCount T k B*twoJCount (actualTwoRows T) l k f
def negative (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l : ℕ) (f : Fin N→ℕ):ℕ:=
  initialTwoJCount T k B*twoKCount (actualTwoPairs T) l k f
def output (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l : ℕ) (f : Fin N→ℕ):Cfg :=
  ⟨none,none,owners
    (TwoWeightInject.output (weights T k B) [] []).stk
    (TwoJobStream.output (width N B) l [] []).stk
    (RawScoreLoop.output (scaleWidth N B R r) (positive T k B l f) (negative T k B l f) [1]).stk⟩
theorem stack_calls (p : Phase):stackCalls (machine p)≤4 := by
  cases p with
  | inject p=>rw [machine,relocate_calls];exact TwoWeightInject.stack_calls p
  | produce p=>rw [machine,relocate_calls];exact TwoJobStream.stack_calls p
  | score p=>rw [machine,relocate_calls];exact RawScoreLoop.stack_calls p
  | _=>simp [machine,stackCalls]

private theorem producer_frame (w l : ℕ) (raw : List Bool) (q : TwoJobStream.Bank) (hq : q≠producerRaw) :
    prodIn w l q=(TwoJobStream.input w l raw [false]).stk q := by
  cases q with
  | inr q=>cases q;exact False.elim (hq rfl)
  | inl q=>rfl
private theorem score_frame (v : ℕ) (js : List RawScoreLoop.Job) (q : RawScoreLoop.Bank) (hq : q≠RawScoreLoop.stream) :
    scoreIn v q=(RawScoreLoop.input v 0 0 [1] js).stk q := by
  unfold scoreIn
  rw [Function.update_of_ne hq]
  cases q with
  | inl q=>rfl
  | inr q=>cases q with
    | inl q=>cases q <;> rfl
    | inr q=>cases q <;> first | rfl | exact False.elim (hq rfl)

theorem encoded_candidate (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l : ℕ) (f : Fin N→ℕ)
    (hN : 0<N) (hk : k≤B+1) (hf : ∀ j,f j+l≤B) (hJ : 0 < initialTwoJCount T k B) :
    let w:=width N B
    ∃ t ≤ TwoWeightInject.streamPrice (weights T k B) (candidatePackets T k B l f)+
        TwoJobStream.streamPrice w l (candidateSpecs T k B l f).reverse+
        RawScoreLoop.price [1] (candidateJobs T k B l f)+4,
      Ticks (TM2.step machine) t (input T k B l f) (output T k B l f) ∧
      ((positive T k B l f:ℕ):ℤ)-(negative T k B l f:ℤ)=
        twoIntegerScore (actualTwoRows T) (actualTwoPairs T) (initialTwoWeightFraction T k B hJ) l k f := by
  dsimp
  let w:=width N B
  let v:=scaleWidth N B R r
  let ws:=weights T k B
  let raw:=TwoWeightInject.rawStream (candidatePackets T k B l f)
  let emitted:=TwoJobStream.sourceStream w (candidateSpecs T k B l f).reverse
  let js:=candidateJobs T k B l f
  let jobs:=js.flatMap RawScoreLoop.Job.wire++[false]
  let injectOut:=(TwoWeightInject.output ws [] emitted).stk
  let prodOut:=(TwoJobStream.output w l [] jobs).stk
  have h:=inject_candidate T k B l f
  have hr : Related injectLayout Phase.inject (fun _=>.resetProducer)
      (TwoWeightInject.input ws raw [false]) (input T k B l f) := by
    refine ⟨rfl,rfl,?_⟩;funext q;change ((TwoWeightInject.input ws raw [false]).stk q).map id=_;simp
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next injectLayout Phase.inject (fun _=>.resetProducer)
    TwoWeightInject.machine machine (fun _=>rfl) h hr
  have he : u=owners injectOut (prodIn w l) (scoreIn v) := by
    funext q;cases q with
    | inl q=>have h:=congrFun huv q;change (u (.inl q)).map id=injectOut q at h;simpa [owners] using h
    | inr q=>cases q <;> exact huf _ (by intro j h;cases h)
  subst u
  have hreset : TM2.step machine ⟨some .resetProducer,some false,owners injectOut (prodIn w l) (scoreIn v)⟩=
      some ⟨some (.produce .next),none,owners injectOut (prodIn w l) (scoreIn v)⟩:=rfl
  obtain ⟨s,hs,hp⟩:=candidate_stream T k B l f hN hf
  have hr' : Related producerLayout Phase.produce (fun _=>.resetScore)
      (TwoJobStream.input w l emitted [false])
      ⟨some (.produce .next),none,owners injectOut (prodIn w l) (scoreIn v)⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext q
    change ((owners injectOut (prodIn w l) (scoreIn v) (producerSlot q))).map id=_
    rw [List.map_id]
    by_cases h:q=producerRaw
    · subst q;rfl
    · rw [producerSlot,ite_eq_right h];exact producer_frame w l emitted q h
  obtain ⟨z,hz,hzv,hzf⟩:=halt_to_next producerLayout Phase.produce (fun _=>.resetScore)
    TwoJobStream.machine machine (fun _=>rfl) hp hr'
  let injFinal:=(TwoWeightInject.output ws [] []).stk
  have hget (q : TwoJobStream.Bank) : z (producerSlot q)=prodOut q := by
    have h:=congrFun hzv q;change (z (producerSlot q)).map id=prodOut q at h;simpa using h
  have he' : z=owners injFinal prodOut (scoreIn v) := by
    funext q
    cases q with
    | inl q=>
      cases q with
      | out=>exact hget producerRaw
      | _=>apply hzf;intro j;change _≠producerSlot j;unfold producerSlot;split <;> intro h <;> cases h
    | inr q=>cases q with
      | inr q=>apply hzf;intro j;change _≠producerSlot j;unfold producerSlot;split <;> intro h <;> cases h
      | inl q=>
        by_cases h:q=producerRaw
        · subst q
          exact hzf _ (by
            intro j
            change Sum.inr (Sum.inl producerRaw)≠producerSlot j
            unfold producerSlot
            split
            · intro h;cases h
            · intro h;have e:=Sum.inl.inj (Sum.inr.inj h);subst j;contradiction)
        · have h':=hget q;rw [producerSlot,ite_eq_right h] at h';exact h'
  subst z
  have hreset' : TM2.step machine ⟨some .resetScore,some false,owners injFinal prodOut (scoreIn v)⟩=
      some ⟨some (.score .next),none,owners injFinal prodOut (scoreIn v)⟩:=rfl
  obtain ⟨t,ht,hscore,hval⟩:=candidate_score T k B l f hN hk hf hJ
  have hr'' : Related scoreLayout Phase.score (fun _=>.finish)
      (RawScoreLoop.input v 0 0 [1] js)
      ⟨some (.score .next),none,owners injFinal prodOut (scoreIn v)⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext q
    change ((owners injFinal prodOut (scoreIn v) (scoreSlot q))).map id=_
    rw [List.map_id]
    by_cases h:q=RawScoreLoop.stream
    · subst q;rfl
    · rw [scoreSlot,ite_eq_right h];exact score_frame v js q h
  obtain ⟨y,hy,hyv,hyf⟩:=halt_to_next scoreLayout Phase.score (fun _=>.finish)
    RawScoreLoop.machine machine (fun _=>rfl) hscore hr''
  have hget' (q : RawScoreLoop.Bank) : y (scoreSlot q)=(RawScoreLoop.output v (positive T k B l f) (negative T k B l f) [1]).stk q := by
    have h:=congrFun hyv q;change (y (scoreSlot q)).map id=_ at h;simpa [RawScoreLoop.output,RawScoreLoop.cfg,positive,negative,v] using h
  have hfin : y=(output T k B l f).stk := by
    funext q
    cases q with
    | inl q=>exact hyf _ (by intro j;change Sum.inl q≠scoreSlot j;unfold scoreSlot;split <;> intro h <;> cases h)
    | inr q=>cases q with
      | inr q=>
        by_cases h:q=RawScoreLoop.stream
        · subst q
          exact hyf _ (by
            intro j
            change Sum.inr (Sum.inr RawScoreLoop.stream)≠scoreSlot j
            unfold scoreSlot
            split
            · intro h;cases h
            · intro h;have e:=Sum.inr.inj (Sum.inr.inj h);subst j;contradiction)
        · have h':=hget' q;rw [scoreSlot,ite_eq_right h] at h';exact h'
      | inl q=>
        by_cases h:q=producerOut
        · subst q;exact hget' RawScoreLoop.stream
        · have h':=hyf (.inr (.inl q)) (by
            intro j
            change Sum.inr (Sum.inl q)≠scoreSlot j
            unfold scoreSlot
            split
            · intro e;exact h (Sum.inl.inj (Sum.inr.inj e))
            · intro e;cases e)
          rw [h']
          cases q with
          | inr q=>rfl
          | inl q=>cases q with
            | core q=>rfl
            | writer q=>cases q <;> first | rfl | exact False.elim (h rfl)
  rw [hfin] at hy
  have hfinish : TM2.step machine ⟨some .finish,some false,(output T k B l f).stk⟩=
      some ⟨some .done,none,(output T k B l f).stk⟩:=rfl
  have hlast : TM2.step machine ⟨some .done,none,(output T k B l f).stk⟩=
      some (output T k B l f):=rfl
  have hfull:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hu (ticks_one hreset)) hz)
      (ticks_one hreset')) hy) (ticks_one hfinish)) (ticks_one hlast)
  exact ⟨_,by omega,hfull,hval⟩

end SharpSparseBases.Algorithm.Binary.TwoGeneratedCandidate

module
public import SharpSparseBases.AlgorithmMachineSignedMagnitudeTape
public import SharpSparseBases.AlgorithmMachineRawScoreLoopSource
public import SharpSparseBases.AlgorithmWeightedIntegerScore

/-! Actual complete cleared-score positive/negative accumulators become
the two physical signed-magnitude input banks. Charged register reset
and literal arithmetic produce one numerator magnitude plus sign;
the common denominator table is retained. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ScoreMagnitude
open Turing Turing.TM2to1 ConditionalTM2 CountedStackCompiler StackLinker
open CountedTapeShuttle (TapeCfg)
set_option synthInstance.maxSize 1000
inductive Bank | score (k : RawScoreLoop.Bank) | mag (k : SignedMagnitude.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | score (p : RawScoreLoop.Phase) | reset | mag (p : SignedMagnitude.Phase) | done
deriving DecidableEq, Repr
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def scoreLayout : Layout RawScoreLoop.Alphabet Alphabet:=⟨⟨Bank.score,fun _ _ h=>Bank.score.inj h⟩,fun _=>Equiv.refl Bool⟩
def magSlot : SignedMagnitude.Bank→Bank
 | .pos=>.score (RawScoreLoop.accBank true)
 | .neg=>.score (RawScoreLoop.accBank false)
 | k=>.mag k
def magLayout : Layout SignedMagnitude.Alphabet Alphabet:=
  ⟨⟨magSlot,by intro k l h;cases k <;> cases l <;> simp_all [magSlot,RawScoreLoop.accBank]⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
 | .score p=>relocate scoreLayout Phase.score (fun _=>.reset) (RawScoreLoop.machine p)
 | .reset=>.load (fun _=>none) (.goto fun _=>.mag (.left false false))
 | .mag p=>relocate magLayout Phase.mag (fun _=>.done) (SignedMagnitude.machine p)
 | .done=>.halt
def owners (score : RawScoreLoop.Bank→List Bool) (mag : SignedMagnitude.Bank→List Bool) : Bank→List Bool
 | .score k=>score k
 | .mag k=>mag k
def clearedScore (v : ℕ) (ds : List ℕ) : RawScoreLoop.Bank→List Bool:=RawScoreLoop.owners [] [] (MultiplierProduct.wire v ds) []
def input (v : ℕ) (ds : List ℕ) (js : List RawScoreLoop.Job) : Cfg :=
  ⟨some (.score .next),none,owners (RawScoreLoop.input v 0 0 ds js).stk (fun _=>[])⟩
def output (v p n : ℕ) (ds : List ℕ) : Cfg:=
  ⟨none,some (decide (n≤p)),owners (clearedScore v ds) (SignedMagnitude.output v p n).stk⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | score p=>rw [machine,relocate_calls];exact RawScoreLoop.stack_calls p
  | mag p=>rw [machine,relocate_calls];have h:=SignedMagnitude.stack_calls p;omega
  | reset | done=>decide

theorem encoded (v : ℕ) (ds : List ℕ) (js : List RawScoreLoop.Job)
    (hj : ∀ j∈js,j.Valid ds∧j.accWidth=v)
    (hp : RawScoreLoop.sumPos ds js<2^v) (hn : RawScoreLoop.sumNeg ds js<2^v) :
    ∃ n≤RawScoreLoop.price ds js+5*v+7,
      Ticks (TM2.step machine) n (input v ds js)
        (output v (RawScoreLoop.sumPos ds js) (RawScoreLoop.sumNeg ds js) ds) := by
  let p:=RawScoreLoop.sumPos ds js
  let q:=RawScoreLoop.sumNeg ds js
  obtain ⟨n,hn',h⟩:=RawScoreLoop.encoded v 0 0 ds js hj (by simpa using hp) (by simpa using hn)
  have hr : Related scoreLayout Phase.score (fun _=>.reset)
     (RawScoreLoop.input v 0 0 ds js) (input v ds js) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((RawScoreLoop.input v 0 0 ds js).stk k).map id=_;rw [List.map_id]
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next scoreLayout Phase.score (fun _=>.reset)
    RawScoreLoop.machine machine (fun _=>rfl) h hr
  simp only [Nat.zero_add] at hs hsv
  have he:s=owners (RawScoreLoop.output v p q ds).stk (fun _=>[]) := by
    funext k;cases k with
    | score k=>have hh:=congrFun hsv k;change (s (.score k)).map id=_ at hh;simpa [p,q,owners,RawScoreLoop.output,RawScoreLoop.cfg] using hh
    | mag k=>apply hsf;intro j h;cases h
  subst s
  have hreset : TM2.step machine ⟨some .reset,some false,owners (RawScoreLoop.output v p q ds).stk (fun _=>[])⟩=
      some ⟨some (.mag (.left false false)),none,owners (RawScoreLoop.output v p q ds).stk (fun _=>[])⟩:=rfl
  have hm:=SignedMagnitude.encoded_magnitude v p q hp hn
  have hrm : Related magLayout Phase.mag (fun _=>.done) (SignedMagnitude.input v p q)
      ⟨some (.mag (.left false false)),none,owners (RawScoreLoop.output v p q ds).stk (fun _=>[])⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,magLayout,magSlot,owners,RawScoreLoop.output,RawScoreLoop.cfg,RawScoreLoop.owners,RawScoreLoop.accBank,SignedMagnitude.input,SignedMagnitude.cfg,SignedMagnitude.owners]
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next magLayout Phase.mag (fun _=>.done)
    SignedMagnitude.machine machine (fun _=>rfl) hm hrm
  have hget (k : SignedMagnitude.Bank) : t (magSlot k)=(SignedMagnitude.output v p q).stk k := by
    have hh:=congrFun htv k;change (t (magSlot k)).map id=_ at hh;simpa [SignedMagnitude.output] using hh
  have he':t=(output v p q ds).stk:=by
    funext k
    cases k with
    | score k=>
      by_cases hk:k=RawScoreLoop.accBank true
      · subst k;exact hget .pos
      · by_cases hk':k=RawScoreLoop.accBank false
        · subst k;exact hget .neg
        · have hh:t (.score k)=(owners (RawScoreLoop.output v p q ds).stk (fun _=>[])) (.score k) := by
            apply htf;intro j;cases j <;> simp [magLayout,magSlot,hk,hk']
          rw [hh]
          cases k with
          | inl k=>rfl
          | inr k=>cases k with
            | inl k=>cases k <;> contradiction
            | inr k=>cases k <;> rfl
    | mag k=>
      cases k with
      | pos | neg=>apply htf;intro j;cases j <;> decide
      | forward=>exact hget .forward
      | backward=>exact hget .backward
      | work=>exact hget .work
      | out=>exact hget .out
  subst t
  have hEnd : TM2.step machine ⟨some .done,(output v p q ds).var,(output v p q ds).stk⟩=
      some (output v p q ds):=rfl
  refine ⟨n+1+(5*v+5)+1,by omega,?_⟩
  exact ticks_join (ticks_join (ticks_join hs (ticks_one hreset)) ht) (ticks_one hEnd)

theorem source_magnitude (b T W M V : ℕ) {α : Type} (pre : List α) (ss : List (List α))
    (ts : List (CoefficientTerm α))
    (hj : ∀ j∈RawScoreLoop.sourceJobs b T W M V pre ss ts,j.Valid (SelectedMultiplier.denominators ts)∧j.accWidth=V)
    (hp : (scoreParts (clearedTerms ts) pre ss).1<2^V) (hn : (scoreParts (clearedTerms ts) pre ss).2<2^V) :
    let ds:=SelectedMultiplier.denominators ts
    let js:=RawScoreLoop.sourceJobs b T W M V pre ss ts
    let p:=(scoreParts (clearedTerms ts) pre ss).1
    let q:=(scoreParts (clearedTerms ts) pre ss).2
    ∃ n≤RawScoreLoop.price ds js+5*V+7,
      Ticks (TM2.step machine) n (input V ds js) (output V p q ds) ∧
      (output V p q ds).var=some (decide (0≤numeratorSum (clearedTerms ts) pre ss)) ∧
      (output V p q ds).stk (.mag .out)=(bits V (numeratorSum (clearedTerms ts) pre ss).natAbs).reverse := by
  dsimp
  have hP:=RawScoreLoop.sourceJobs_pos b T W M V pre ss ts
  have hN:=RawScoreLoop.sourceJobs_neg b T W M V pre ss ts
  obtain ⟨n,hn',h⟩:=encoded V _ _ hj (by rwa [hP]) (by rwa [hN])
  rw [hP,hN] at h
  have hsign:=scoreParts_exact (clearedTerms ts) pre ss
  refine ⟨n,hn',h,?_,?_⟩
  · simp [output,←hsign]
  · simp [output,owners,SignedMagnitude.output,SignedMagnitude.owners,←hsign]
end SharpSparseBases.Algorithm.Binary.ScoreMagnitude

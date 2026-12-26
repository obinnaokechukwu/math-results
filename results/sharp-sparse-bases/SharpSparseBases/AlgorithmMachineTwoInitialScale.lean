module
public import SharpSparseBases.AlgorithmMachineRawScoreLoop
public import SharpSparseBases.AlgorithmMachineAddPair

/-! Actual initial integer weights: run both raw positive job streams,
retain J, physically copy K into the second adder input, and add to
produce 2K. No precomputed coefficient sums or rational numerator. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoInitialScale
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 0
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev Bank:= (Bool×RawScoreLoop.Bank) ⊕ (AddPair.Bank ⊕ Unit)
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | score (side : Bool) (p : RawScoreLoop.Phase) | resetK
  | copy (p : CompactCopy.Phase) | add (p : AddPair.Phase) | finish | done deriving DecidableEq,Repr
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def posBank (side : Bool):Bank:=.inl (side,RawScoreLoop.accBank true)
def scoreSlot (side : Bool) (j : RawScoreLoop.Bank):Bank:=.inl (side,j)
def scoreLayout (side : Bool):Layout RawScoreLoop.Alphabet Alphabet:=
  ⟨⟨scoreSlot side,fun _ _ h=>congrArg Prod.snd (Sum.inl.inj h)⟩,fun _=>Equiv.refl Bool⟩
def scoreNext (side : Bool):Phase:=if side then .copy .take else .resetK
def copySlot : CompactCopy.Bank→Bank
  | .source=>posBank true | .work=>.inr (.inr ()) | .out=>.inr (.inl .y)
def copyLayout : Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def addSlot : AddPair.Bank→Bank
  | .x=>posBank true | k=>.inr (.inl k)
def addLayout : Layout AddPair.Alphabet Alphabet:=
  ⟨⟨addSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .score side p=>relocate (scoreLayout side) (Phase.score side) (fun _=>scoreNext side) (RawScoreLoop.machine p)
  | .resetK=>.load (fun _=>none) (.goto fun _=>.score true .next)
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.add (.pack .first)) (CompactCopy.machine p)
  | .add p=>relocate addLayout Phase.add (fun _=>.finish) (AddPair.machine p)
  | .finish=>.load (fun _=>none) (.goto fun _=>.done)
  | .done=>.halt
def owners (j k : RawScoreLoop.Bank→List Bool) (add : AddPair.Bank→List Bool) : Bank→List Bool
  | .inl (false,b)=>j b | .inl (true,b)=>k b | .inr (.inl b)=>add b | .inr (.inr _) =>[]
def input (v : ℕ) (js ks : List RawScoreLoop.Job):Cfg :=
  ⟨some (.score false .next),none,owners (RawScoreLoop.input v 0 0 [1] js).stk
    (RawScoreLoop.input v 0 0 [1] ks).stk (fun _=>[])⟩
def output (v J K : ℕ):Cfg :=
  ⟨none,none,owners (RawScoreLoop.output v J 0 [1]).stk
    (Function.update (RawScoreLoop.output v K 0 [1]).stk (RawScoreLoop.accBank true) [])
    (AddPair.output v (K+K) none).stk⟩
theorem stack_calls (p : Phase):stackCalls (machine p)≤4 := by
  cases p with
  | score side p=>rw [machine,relocate_calls];exact RawScoreLoop.stack_calls p
  | copy p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | add p=>rw [machine,relocate_calls];exact (AddPair.stack_calls p).trans (by decide)
  | resetK=>decide
  | finish=>decide
  | done=>decide

private theorem score_run (side : Bool) (v : ℕ) (js : List RawScoreLoop.Job)
    (other : RawScoreLoop.Bank→List Bool) (hj : ∀ j∈js,j.Valid [1] ∧ j.accWidth=v)
    (hp : RawScoreLoop.sumPos [1] js<2^v) (hn : RawScoreLoop.sumNeg [1] js=0) :
    ∃ t ≤ RawScoreLoop.price [1] js,Ticks (TM2.step machine) t
      ⟨some (.score side .next),none,owners
        (if side then other else (RawScoreLoop.input v 0 0 [1] js).stk)
        (if side then (RawScoreLoop.input v 0 0 [1] js).stk else other) (fun _=>[])⟩
      ⟨some (scoreNext side),some false,owners
        (if side then other else (RawScoreLoop.output v (RawScoreLoop.sumPos [1] js) 0 [1]).stk)
        (if side then (RawScoreLoop.output v (RawScoreLoop.sumPos [1] js) 0 [1]).stk else other) (fun _=>[])⟩ := by
  obtain ⟨t,ht,h⟩:=RawScoreLoop.encoded v 0 0 [1] js hj (by simpa using hp) (by simp [hn])
  simp only [zero_add,hn] at h
  have hr : Related (scoreLayout side) (Phase.score side) (fun _=>scoreNext side)
      (RawScoreLoop.input v 0 0 [1] js)
      ⟨some (.score side .next),none,owners
        (if side then other else (RawScoreLoop.input v 0 0 [1] js).stk)
        (if side then (RawScoreLoop.input v 0 0 [1] js).stk else other) (fun _=>[])⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext j
    cases side <;> change ((RawScoreLoop.input v 0 0 [1] js).stk j).map id=_ <;> simp
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next (scoreLayout side) (Phase.score side) (fun _=>scoreNext side)
    RawScoreLoop.machine machine (fun _=>rfl) h hr
  have he : u=owners
        (if side then other else (RawScoreLoop.output v (RawScoreLoop.sumPos [1] js) 0 [1]).stk)
        (if side then (RawScoreLoop.output v (RawScoreLoop.sumPos [1] js) 0 [1]).stk else other) (fun _=>[]) := by
    funext q
    cases q with
    | inr q=>
      rw [huf _ (by intro j;change Sum.inr q≠Sum.inl (side,j);intro h;cases h)]
      cases q <;> rfl
    | inl q=>
      rcases q with ⟨b,j⟩
      by_cases h:b=side
      · subst b
        have h:=congrFun huv j
        change (u (.inl (side,j))).map id=(RawScoreLoop.output v (RawScoreLoop.sumPos [1] js) 0 [1]).stk j at h
        rw [List.map_id] at h
        cases side <;> exact h
      · have H:=huf (.inl (b,j)) (by intro k;change Sum.inl (b,j)≠Sum.inl (side,k);intro h';exact h (congrArg Prod.fst (Sum.inl.inj h')))
        rw [H]
        cases b <;> cases side <;> first | rfl | contradiction
  subst u
  exact ⟨t,ht,hu⟩

theorem encoded_scale (v : ℕ) (js ks : List RawScoreLoop.Job)
    (hj : ∀ j∈js,j.Valid [1] ∧ j.accWidth=v)
    (hk : ∀ j∈ks,j.Valid [1] ∧ j.accWidth=v)
    (hJ : RawScoreLoop.sumPos [1] js<2^v) (hK : RawScoreLoop.sumPos [1] ks+RawScoreLoop.sumPos [1] ks<2^v)
    (hjn : RawScoreLoop.sumNeg [1] js=0) (hkn : RawScoreLoop.sumNeg [1] ks=0) :
    ∃ t ≤ RawScoreLoop.price [1] js+RawScoreLoop.price [1] ks+11*v+13,
      Ticks (TM2.step machine) t (input v js ks)
        (output v (RawScoreLoop.sumPos [1] js) (RawScoreLoop.sumPos [1] ks)) := by
  let J:=RawScoreLoop.sumPos [1] js
  let K:=RawScoreLoop.sumPos [1] ks
  let jOut:=(RawScoreLoop.output v J 0 [1]).stk
  let kIn:=(RawScoreLoop.input v 0 0 [1] ks).stk
  let kOut:=(RawScoreLoop.output v K 0 [1]).stk
  obtain ⟨t,ht,h1⟩:=score_run false v js kIn hj hJ hjn
  have hreset : TM2.step machine ⟨some .resetK,some false,owners jOut kIn (fun _=>[])⟩=
      some ⟨some (.score true .next),none,owners jOut kIn (fun _=>[])⟩:=rfl
  obtain ⟨s,hs,h2⟩:=score_run true v ks jOut hk (by omega) hkn
  have hc:=CompactCopy.encoded_copy (bits v K) [] (some false)
  have hr : Related copyLayout Phase.copy (fun _=>.add (.pack .first))
      (CompactCopy.cfg .take (some false) (bits v K) [] [])
      ⟨some (.copy .take),some false,owners jOut kOut (fun _=>[])⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext q
    change ((owners jOut kOut (fun _=>[])) (copySlot q)).map id=_
    rw [List.map_id];cases q <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.add (.pack .first))
    CompactCopy.machine machine (fun _=>rfl) hc hr
  let addIn:=AddPair.owners [] (bits v K) [] [] [] []
  have he : u=owners jOut kOut addIn := by
    funext q
    have hget (j : CompactCopy.Bank) : u (copySlot j)=owners jOut kOut addIn (copySlot j) := by
      have h:=congrFun huv j;change (u (copySlot j)).map id=_ at h
      rw [List.map_id] at h;cases j <;> simpa [owners,addIn,CompactCopy.owners,copySlot,posBank,kOut,RawScoreLoop.accBank,RawScoreLoop.output,RawScoreLoop.cfg,RawScoreLoop.owners,AddPair.owners] using h
    by_cases hq:∃ j,q=copySlot j
    · obtain ⟨j,rfl⟩:=hq;exact hget j
    · have hf:=huf q (fun j e=>hq ⟨j,e⟩)
      rw [hf]
      cases q with
      | inl q=>rcases q with ⟨b,j⟩;cases b <;> rfl
      | inr q=>cases q with
        | inr q=>rfl
        | inl q=>cases q <;> first | rfl | exact False.elim (hq ⟨.out,rfl⟩)
  subst u
  obtain ⟨m,hm,r,hadd⟩:=AddPair.encoded v K K hK none
  have hr' : Related addLayout Phase.add (fun _=>.finish) (AddPair.input v K K none)
      ⟨some (.add (.pack .first)),none,owners jOut kOut addIn⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext q
    change ((owners jOut kOut addIn) (addSlot q)).map id=_
    rw [List.map_id];cases q <;> rfl
  obtain ⟨z,hz,hzv,hzf⟩:=halt_to_next addLayout Phase.add (fun _=>.finish)
    AddPair.machine machine (fun _=>rfl) hadd hr'
  have hget (j : AddPair.Bank) : z (addSlot j)=owners jOut
      (Function.update kOut (RawScoreLoop.accBank true) []) (AddPair.output v (K+K) none).stk (addSlot j) := by
    have h:=congrFun hzv j;change (z (addSlot j)).map id=_ at h
    rw [List.map_id] at h;cases j <;> exact h
  have hz' : z=(output v J K).stk := by
    funext q
    by_cases hq:∃ j,q=addSlot j
    · obtain ⟨j,rfl⟩:=hq;exact hget j
    · have hf:=hzf q (fun j e=>hq ⟨j,e⟩)
      rw [hf]
      cases q with
      | inl q=>
        rcases q with ⟨b,j⟩
        cases b
        · rfl
        · have hj:j≠RawScoreLoop.accBank true:=fun h=>hq ⟨.x,by rw [h];rfl⟩
          simp [owners,output,kOut,J,K,Function.update_of_ne hj]
      | inr q=>cases q with
        | inr q=>rfl
        | inl q=>cases q <;> first | rfl | exact False.elim (hq ⟨.y,rfl⟩) | exact False.elim (hq ⟨.out,rfl⟩)
  rw [hz'] at hz
  have hfinish : TM2.step machine ⟨some .finish,r,(output v J K).stk⟩=
      some ⟨some .done,none,(output v J K).stk⟩:=rfl
  have hlast : TM2.step machine ⟨some .done,none,(output v J K).stk⟩=
      some (output v J K):=rfl
  have hfull:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 (ticks_one hreset)) h2) hu) hz)
      (ticks_one hfinish)) (ticks_one hlast)
  refine ⟨_,?_,hfull⟩
  simp [bits_length]
  omega

end SharpSparseBases.Algorithm.Binary.TwoInitialScale

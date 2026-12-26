module
public import SharpSparseBases.AlgorithmMachineTwoJobSourceStream

/-! Actual initial h2 scale from raw source descriptor streams rather
than supplied DP factor packets or sums. The two generated job streams
are statically aliased into the score evaluator's actual stream owners;
after both evaluations J is retained and K is physically doubled. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoGeneratedScale
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 0
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoCountJobs TwoScoreSource TwoJobSourceStream
abbrev Bank:=(Bool×TwoJobStream.Bank)⊕TwoInitialScale.Bank
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | produce (side : Bool) (p : TwoJobStream.Phase) | resetK | resetScale
  | scale (p : TwoInitialScale.Phase) | done deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def producerOut : TwoJobStream.Bank:=.inl (.writer none)
def streamOwner (side : Bool):TwoInitialScale.Bank:=.inl (side,RawScoreLoop.stream)
def sideOf (k : TwoInitialScale.Bank):Option Bool :=
  if k=streamOwner false then some false else if k=streamOwner true then some true else none
theorem sideOf_exact (b : Bool):sideOf (streamOwner b)=some b := by cases b <;> simp [sideOf,streamOwner]
theorem sideOf_inj {k : TwoInitialScale.Bank} {b : Bool} (h : sideOf k=some b):k=streamOwner b := by
  unfold sideOf at h
  split at h
  · have hb : b=false:=(Option.some.inj h).symm;subst b;assumption
  · split at h
    · have hb : b=true:=(Option.some.inj h).symm;subst b;assumption
    · contradiction
def scaleSlot (k : TwoInitialScale.Bank) : Bank :=
  match sideOf k with | some b=>.inl (b,producerOut) | none=>.inr k
def scaleLayout : Layout TwoInitialScale.Alphabet Alphabet :=
  ⟨⟨scaleSlot,by
    intro a b h
    unfold scaleSlot at h
    cases ha:sideOf a <;> cases hb:sideOf b <;> rw [ha,hb] at h
    · exact Sum.inr.inj h
    · cases h
    · cases h
    · have h':=congrArg Prod.fst (Sum.inl.inj h)
      exact (sideOf_inj ha).trans ((congrArg streamOwner h').trans (sideOf_inj hb).symm)⟩,fun _=>Equiv.refl Bool⟩
def prodSlot (side : Bool) (k : TwoJobStream.Bank):Bank:=.inl (side,k)
def prodLayout (side : Bool):Layout TwoJobStream.Alphabet Alphabet :=
  ⟨⟨prodSlot side,fun _ _ h=>congrArg Prod.snd (Sum.inl.inj h)⟩,fun _=>Equiv.refl Bool⟩
def next (side : Bool):Phase:=if side then .resetScale else .resetK
def machine : Phase→Stmt
  | .produce side p=>relocate (prodLayout side) (Phase.produce side) (fun _=>next side) (TwoJobStream.machine p)
  | .resetK=>.load (fun _=>none) (.goto fun _=>.produce true .next)
  | .resetScale=>.load (fun _=>none) (.goto fun _=>.scale (.score false .next))
  | .scale p=>relocate scaleLayout Phase.scale (fun _=>.done) (TwoInitialScale.machine p)
  | .done=>.halt
def readyScale (v : ℕ) : TwoInitialScale.Bank→List Bool :=
  fun k=>if (sideOf k).isSome then [] else (TwoInitialScale.input v [] []).stk k
def owners (j k : TwoJobStream.Bank→List Bool) (scale : TwoInitialScale.Bank→List Bool) : Bank→List Bool
  | .inl (false,b)=>j b | .inl (true,b)=>k b | .inr b=>scale b
variable {N R r : ℕ} {Z : Fin 0→Type}
def input (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B : ℕ) : Cfg :=
  let w:=width N B
  let v:=scaleWidth N B R r
  ⟨some (.produce false .next),none,
    owners (TwoJobStream.input w B (TwoJobStream.sourceStream w (initialJSpecs T k B).reverse) [false]).stk
      (TwoJobStream.input w B (TwoJobStream.sourceStream w (initialKSpecs T k B).reverse) [false]).stk (readyScale v)⟩
def output (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B : ℕ) : Cfg :=
  let w:=width N B
  let v:=scaleWidth N B R r
  ⟨none,none,owners (TwoJobStream.output w B [] []).stk (TwoJobStream.output w B [] []).stk
    (fun j=>if (sideOf j).isSome then [] else (TwoInitialScale.output v (initialTwoJCount T k B) (initialTwoKCount T k B)).stk j)⟩
theorem stack_calls (p : Phase):stackCalls (machine p)≤4 := by
  cases p with
  | produce s p=>rw [machine,relocate_calls];exact TwoJobStream.stack_calls p
  | scale p=>rw [machine,relocate_calls];exact TwoInitialScale.stack_calls p
  | _=>simp [machine,stackCalls]

private theorem produce_run (side : Bool) (w l v : ℕ) (raw actual : List Bool)
    (other : TwoJobStream.Bank→List Bool) (t : ℕ)
    (h : Ticks (TM2.step TwoJobStream.machine) t (TwoJobStream.input w l raw [false])
      (TwoJobStream.output w l [] actual)) :
    Ticks (TM2.step machine) t
      ⟨some (.produce side .next),none,
        owners (if side then other else (TwoJobStream.input w l raw [false]).stk)
          (if side then (TwoJobStream.input w l raw [false]).stk else other) (readyScale v)⟩
      ⟨some (next side),some false,
        owners (if side then other else (TwoJobStream.output w l [] actual).stk)
          (if side then (TwoJobStream.output w l [] actual).stk else other) (readyScale v)⟩ := by
  have hr : Related (prodLayout side) (Phase.produce side) (fun _=>next side)
      (TwoJobStream.input w l raw [false])
      ⟨some (.produce side .next),none,
        owners (if side then other else (TwoJobStream.input w l raw [false]).stk)
          (if side then (TwoJobStream.input w l raw [false]).stk else other) (readyScale v)⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext j
    cases side <;> change ((TwoJobStream.input w l raw [false]).stk j).map id=_ <;> simp
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next (prodLayout side) (Phase.produce side) (fun _=>next side)
    TwoJobStream.machine machine (fun _=>rfl) h hr
  have he : u=owners (if side then other else (TwoJobStream.output w l [] actual).stk)
          (if side then (TwoJobStream.output w l [] actual).stk else other) (readyScale v) := by
    funext q
    cases q with
    | inr q=>exact huf _ (by intro j;change Sum.inr q≠Sum.inl (side,j);intro h;cases h)
    | inl q=>
      rcases q with ⟨b,j⟩
      by_cases hb:b=side
      · subst b
        have h:=congrFun huv j
        change (u (.inl (side,j))).map id=(TwoJobStream.output w l [] actual).stk j at h
        rw [List.map_id] at h;cases side <;> exact h
      · have H:=huf (.inl (b,j)) (by intro k;change Sum.inl (b,j)≠Sum.inl (side,k);intro h';exact hb (congrArg Prod.fst (Sum.inl.inj h')))
        rw [H];cases b <;> cases side <;> first | rfl | contradiction
  subst u
  exact hu

private theorem nonstream_input (v : ℕ) (js ks : List RawScoreLoop.Job) (q : TwoInitialScale.Bank) (h : sideOf q=none) :
    readyScale v q=(TwoInitialScale.input v js ks).stk q := by
  simp only [readyScale,h,Option.isSome_none,Bool.false_eq_true,ite_false]
  cases q with
  | inr q=>cases q <;> rfl
  | inl q=>
    rcases q with ⟨b,j⟩
    have hj:j≠RawScoreLoop.stream:=by
      intro e;subst j
      have h':sideOf (streamOwner b)=none:=h
      rw [sideOf_exact] at h';contradiction
    cases b <;> cases j with
    | inl j=>rfl
    | inr j=>cases j with
      | inl j=>cases j <;> rfl
      | inr j=>cases j <;> first | rfl | exact False.elim (hj rfl)

theorem encoded_initial (T : SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B : ℕ) (hN : 0<N) (hk : k≤B+1) :
    let w:=width N B
    let v:=scaleWidth N B R r
    ∃ t ≤ TwoJobStream.streamPrice w B (initialJSpecs T k B).reverse+
      TwoJobStream.streamPrice w B (initialKSpecs T k B).reverse+
      RawScoreLoop.price [1] (initialJJobs T k B)+RawScoreLoop.price [1] (initialKJobs T k B)+11*v+16,
      Ticks (TM2.step machine) t (input T k B) (output T k B) := by
  dsimp
  let w:=width N B
  let v:=scaleWidth N B R r
  let js:=initialJJobs T k B
  let ks:=initialKJobs T k B
  let jIn:=(TwoJobStream.input w B (TwoJobStream.sourceStream w (initialJSpecs T k B).reverse) [false]).stk
  let kIn:=(TwoJobStream.input w B (TwoJobStream.sourceStream w (initialKSpecs T k B).reverse) [false]).stk
  let jOut:=(TwoJobStream.output w B [] (js.flatMap RawScoreLoop.Job.wire++[false])).stk
  let kOut:=(TwoJobStream.output w B [] (ks.flatMap RawScoreLoop.Job.wire++[false])).stk
  obtain ⟨t,ht,hj⟩:=initialJ_stream T k B hN
  obtain ⟨s,hs,hk'⟩:=initialK_stream T k B hN
  have h1:=produce_run false w B v _ _ kIn t hj
  have h2:=produce_run true w B v _ _ jOut s hk'
  have r1 : TM2.step machine ⟨some .resetK,some false,owners jOut kIn (readyScale v)⟩=
      some ⟨some (.produce true .next),none,owners jOut kIn (readyScale v)⟩:=rfl
  have r2 : TM2.step machine ⟨some .resetScale,some false,owners jOut kOut (readyScale v)⟩=
      some ⟨some (.scale (.score false .next)),none,owners jOut kOut (readyScale v)⟩:=rfl
  obtain ⟨m,hm,hS⟩:=initial_scale T k B hN hk
  have hr : Related scaleLayout Phase.scale (fun _=>.done)
      (TwoInitialScale.input v js ks)
      ⟨some (.scale (.score false .next)),none,owners jOut kOut (readyScale v)⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext q
    change ((owners jOut kOut (readyScale v) (scaleSlot q))).map id=_
    rw [List.map_id]
    cases h:sideOf q with
    | none=>rw [scaleSlot,h];exact nonstream_input v js ks q h
    | some b=>
      rw [show q=streamOwner b from sideOf_inj h,scaleSlot,sideOf_exact]
      cases b <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next scaleLayout Phase.scale (fun _=>.done)
    TwoInitialScale.machine machine (fun _=>rfl) hS hr
  have hget (q : TwoInitialScale.Bank) : u (scaleSlot q)=
        (TwoInitialScale.output v (initialTwoJCount T k B) (initialTwoKCount T k B)).stk q := by
    have h:=congrFun huv q;change (u (scaleSlot q)).map id=_ at h;simpa [TwoInitialScale.output] using h
  have he : u=(output T k B).stk := by
    funext q
    cases q with
    | inr q=>cases h:sideOf q with
      | none=>have h':=hget q;rw [scaleSlot,h] at h'
              simpa [output,owners,h,v] using h'
      | some b=>
        have h':=huf (.inr q) (by intro j;change Sum.inr q≠scaleSlot j;unfold scaleSlot;cases h':sideOf j <;>
          first | (intro e;have he:=Sum.inr.inj e;subst j;rw [h] at h';contradiction) | (intro e;cases e))
        simpa [output,owners,readyScale,h] using h'
    | inl q=>
      rcases q with ⟨b,j⟩
      by_cases h:j=producerOut
      · subst j
        have h':=hget (streamOwner b)
        rw [scaleSlot,sideOf_exact] at h'
        cases b <;> exact h'
      · have H:=huf (.inl (b,j)) (by
          intro q
          change Sum.inl (b,j)≠scaleSlot q
          unfold scaleSlot
          cases e:sideOf q with
          | none=>intro h;cases h
          | some c=>intro H;exact h (congrArg Prod.snd (Sum.inl.inj H)))
        rw [H]
        cases b <;> cases j with
        | inr j=>rfl
        | inl j=>cases j with
          | core j=>rfl
          | writer j=>cases j <;> first | rfl | exact False.elim (h rfl)
  subst u
  have hlast : TM2.step machine ⟨some .done,none,(output T k B).stk⟩=some (output T k B):=rfl
  have hfull:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 (ticks_one r1)) h2) (ticks_one r2)) hu) (ticks_one hlast)
  exact ⟨_,by omega,hfull⟩

end SharpSparseBases.Algorithm.Binary.TwoGeneratedScale

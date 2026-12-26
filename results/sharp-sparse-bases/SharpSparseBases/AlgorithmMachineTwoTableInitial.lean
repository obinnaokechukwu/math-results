module
public import SharpSparseBases.AlgorithmMachineTwoTableBoth
public import SharpSparseBases.AlgorithmMachineTwoInitialScale

/-! Actual initialization of h=2 integer score weights from the
original table, with no initial count, descriptor or job oracle.
The shared source cursor generates both exact streams, then the actual
score evaluator sums J and K and physically doubles K. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTableInitial
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 0
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoTableLoopSource TwoCountJobs TwoScoreSource RawScoreLoop
abbrev Bank:=TwoTableBoth.Bank⊕TwoInitialScale.Bank
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | generate (p:TwoTableBoth.Phase) | scale (p:TwoInitialScale.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def streamOwner (b:Bool):TwoInitialScale.Bank:=.inl (b,RawScoreLoop.stream)
def sideOf (j:TwoInitialScale.Bank):Option Bool :=
  if j=streamOwner false then some false else if j=streamOwner true then some true else none
theorem side_exact (b:Bool):sideOf (streamOwner b)=some b:=by cases b <;> simp [sideOf,streamOwner]
theorem side_inj {j:TwoInitialScale.Bank} {b:Bool} (h:sideOf j=some b):j=streamOwner b:=by
  unfold sideOf at h
  split at h
  · have hb:b=false:=(Option.some.inj h).symm;subst b;assumption
  · split at h
    · have hb:b=true:=(Option.some.inj h).symm;subst b;assumption
    · contradiction
def genLayout:Layout TwoTableBoth.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def scaleSlot (j:TwoInitialScale.Bank):Bank :=
  match sideOf j with
  | some b=>.inl (b,TwoTableBoth.outputBank)
  | none=>.inr j
def scaleLayout:Layout TwoInitialScale.Alphabet Alphabet:=⟨⟨scaleSlot,by
  intro a b h
  unfold scaleSlot at h
  cases ha:sideOf a <;> cases hb:sideOf b <;> rw [ha,hb] at h
  · exact Sum.inr.inj h
  · cases h
  · cases h
  · have e:=congrArg Prod.fst (Sum.inl.inj h)
    exact (side_inj ha).trans ((congrArg streamOwner e).trans (side_inj hb).symm)⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
  | .generate p=>relocate genLayout Phase.generate (fun _=>.scale (.score false .next)) (TwoTableBoth.machine false true true p)
  | .scale p=>relocate scaleLayout Phase.scale (fun _=>.done) (TwoInitialScale.machine p)
  | .done=>.halt
def owners (g:TwoTableBoth.Bank→List Bool) (s:TwoInitialScale.Bank→List Bool):Bank→List Bool
  | .inl j=>g j | .inr j=>s j
def ready (v:ℕ):TwoInitialScale.Bank→List Bool:=
  fun j=>if (sideOf j).isSome then [] else (TwoInitialScale.input v [] []).stk j
def retired (g:TwoTableBoth.Bank→List Bool):TwoTableBoth.Bank→List Bool:=
  fun j=>if j.2=TwoTableBoth.outputBank then [] else g j
variable {N R r:ℕ} {Z:Fin 0→Type}
def input (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r):Cfg:=
  let v:=scaleWidth N B R r
  ⟨some (.generate (.generate true TwoTableLoop.start)),none,owners
    (TwoTableBoth.input false B v B k 1 1 T emptyPrefix hR hr).stk (ready v)⟩
def output (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r):Cfg :=
  let v:=scaleWidth N B R r
  ⟨none,none,owners
    (retired (TwoTableBoth.output false true true B v B k 1 1 T emptyPrefix hR hr).stk)
    (TwoInitialScale.output v (initialTwoJCount T k B) (initialTwoKCount T k B)).stk⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | generate p=>rw [machine,relocate_calls];exact TwoTableBoth.stack_calls _ _ _ _
  | scale p=>rw [machine,relocate_calls];exact (TwoInitialScale.stack_calls p).trans (by decide)
  | done=>decide
theorem ready_exact (v:ℕ) (js ks:List RawScoreLoop.Job) (j:TwoInitialScale.Bank) (h:sideOf j=none):
    ready v j=(TwoInitialScale.input v js ks).stk j:=by
  simp only [ready,h,Option.isSome_none,Bool.false_eq_true,ite_false]
  cases j with
  | inr j=>cases j <;> rfl
  | inl j=>
    rcases j with ⟨b,j⟩
    have hj:j≠RawScoreLoop.stream:=by
      intro e;subst j
      have h':sideOf (streamOwner b)=none:=h
      rw [side_exact] at h';contradiction
    cases b <;> cases j with
    | inl j=>cases j <;> rfl
    | inr j=>cases j <;> rename_i k <;> cases k <;> first | rfl | contradiction

theorem actual_initial (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hk:k≤B+1):
    ∃ t,Ticks (TM2.step machine) t (input T k B hR hr) (output T k B hR hr):=by
  let v:=scaleWidth N B R r
  let gI:=(TwoTableBoth.input false B v B k 1 1 T emptyPrefix hR hr).stk
  let gO:=(TwoTableBoth.output false true true B v B k 1 1 T emptyPrefix hR hr).stk
  let js:=initialJGenerated T k B hR hr
  let ks:=initialKGenerated T k B hR hr
  have hf:∀ j,occurrenceCount (emptyPrefix (N:=N)) j+B≤B:=by simp [empty_count]
  obtain ⟨t,h⟩:=TwoTableBoth.actual_both false true true B v B k 1 1 T emptyPrefix hR hr hN hf
  have hR':Related genLayout Phase.generate (fun _=>.scale (.score false .next))
      (TwoTableBoth.input false B v B k 1 1 T emptyPrefix hR hr) (input T k B hR hr):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (gI j).map id=_;rw [List.map_id]
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next genLayout Phase.generate (fun _=>.scale (.score false .next))
    (TwoTableBoth.machine false true true) machine (fun _=>rfl) h hR'
  have he:u=owners gO (ready v):=by
    funext j;cases j with
    | inl j=>have h:=congrFun huv j;change (u (.inl j)).map id=_ at h;rw [List.map_id] at h;exact h
    | inr j=>exact huf _ (by intro q e;cases e)
  subst u
  have hJ:=initialJ_generated T k B hR hr
  have hK:=initialK_generated T k B hR hr
  have hV:width N B≤v:=scaleWidth_le N B R r
  have h1:1<2^v:=by
    have hp:=pow_two_ge_succ v
    unfold v scaleWidth at *;omega
  have hvalid (b:Bool):∀ j∈generatedJobs b true B v B k 1 T emptyPrefix hR hr,j.Valid [1] ∧ j.accWidth=v:=by
    intro j hj
    refine ⟨generated_valid b true B v B k 1 T emptyPrefix hR hr hN hf hk hV h1 j hj,?_⟩
    rw [generatedJobs,List.mem_reverse,List.mem_ofFn] at hj
    obtain ⟨n,rfl⟩:=hj
    exact accWidth B v B k 1 true _ _ hV
  have H:=actualTwoCounts_bound T B k B (fun _=>0) (by simp)
  change initialTwoJCount T k B≤_ ∧ initialTwoKCount T k B≤_ at H
  have hp:2^(htwoAggregateWidth N B R r+1)<2^v:=by
    apply Nat.pow_lt_pow_right (by decide)
    unfold v scaleWidth htwoCompareWidth htwoWeightWidth;omega
  have hp2:2^(htwoAggregateWidth N B R r+1)=2*2^(htwoAggregateWidth N B R r):=by rw [pow_succ];omega
  have hpos:sumPos [1] js<2^v:=by change sumPos [1] (initialJGenerated T k B hR hr)<_;rw [hJ.1];omega
  have hpair:sumPos [1] ks+sumPos [1] ks<2^v:=by
    change sumPos [1] (initialKGenerated T k B hR hr)+sumPos [1] (initialKGenerated T k B hR hr)<_;rw [hK.1];omega
  obtain ⟨n,hn,hS⟩:=TwoInitialScale.encoded_scale v js ks (hvalid false) (hvalid true) hpos hpair hJ.2 hK.2
  have hstream (b:Bool):gO (b,TwoTableBoth.outputBank)=
      (if b then ks else js).flatMap RawScoreLoop.Job.wire++[false]:=by
    cases b
    · exact TwoTableBoth.separate_first_stream true true B v B k 1 1 T emptyPrefix hR hr
    · exact TwoTableBoth.separate_pair_stream true true B v B k 1 1 T emptyPrefix hR hr
  have hRS:Related scaleLayout Phase.scale (fun _=>.done) (TwoInitialScale.input v js ks)
      ⟨some (.scale (.score false .next)),none,owners gO (ready v)⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext q
    change ((owners gO (ready v) (scaleSlot q))).map id=_
    rw [List.map_id]
    cases hq:sideOf q with
    | none=>simpa [scaleSlot,owners,hq] using ready_exact v js ks q hq
    | some b=>
      have h:=side_inj hq;subst q
      rw [scaleSlot,side_exact,owners,hstream]
      cases b <;> rfl
  have hSJ:sumPos [1] js=initialTwoJCount T k B:=hJ.1
  have hSK:sumPos [1] ks=initialTwoKCount T k B:=hK.1
  rw [hSJ,hSK] at hS
  obtain ⟨z,hz,hzv,hzf⟩:=halt_to_next scaleLayout Phase.scale (fun _=>.done)
    TwoInitialScale.machine machine (fun _=>rfl) hS hRS
  let sO:=(TwoInitialScale.output v (initialTwoJCount T k B) (initialTwoKCount T k B)).stk
  have hget(q:TwoInitialScale.Bank):z (scaleSlot q)=sO q:=by
    have h:=congrFun hzv q;change (z (scaleSlot q)).map id=_ at h;rw [List.map_id] at h;exact h
  have he:z=owners (retired gO) sO:=by
    funext q
    cases q with
    | inl q=>
      rcases q with ⟨b,j⟩
      by_cases hj:j=TwoTableBoth.outputBank
      · subst j;have h:=hget (streamOwner b);rw [scaleSlot,side_exact] at h
        rw [owners,retired,ite_eq_left rfl]
        cases b <;> exact h
      · have h:=hzf (.inl (b,j)) (by
          intro k e;change Sum.inl (b,j)=scaleSlot k at e
          unfold scaleSlot at e;cases h:sideOf k <;> rw [h] at e
          · cases e
          · exact hj (congrArg Prod.snd (Sum.inl.inj e)))
        rw [h];simp [owners,retired,hj]
    | inr q=>
      cases hq:sideOf q with
      | none=>have h:=hget q;rw [scaleSlot,hq] at h;exact h
      | some b=>
        have h:=hzf (.inr q) (by
          intro k e;change Sum.inr q=scaleSlot k at e
          unfold scaleSlot at e;cases h:sideOf k <;> rw [h] at e
          · have e':q=k:=Sum.inr.inj e;subst k;rw [hq] at h;contradiction
          · cases e)
        rw [h]
        have h:=side_inj hq;subst q
        cases b <;> rfl
  subst z
  exact ⟨_,ticks_join (ticks_join hu hz) (ticks_one rfl)⟩
end SharpSparseBases.Algorithm.Binary.TwoTableInitial

module
public import SharpSparseBases.AlgorithmMachineTwoPrefixStep

/-! Reusable H2 prefix step for actual retained scratch from an earlier
round. Full exact terminal bank map; source table and scale words stay
owned, source template itself is updated only by physical PrefixCommit. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoPrefixReuse
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 0
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoPrefixStep TwoAllCandidates TwoCandidateCycle TwoCandidateStatic TwoArgmaxMeaning
variable {N R r p:ℕ} {Z:Fin 0→Type}

def input (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (g:CBank→List Bool):TwoPrefixStep.Cfg:=
  ⟨some (.generate .next),none,TwoPrefixStep.owners
    (TwoCandidateCycle.owners g (template T k B l pre hR hr) (List.replicate N false) [] [] [] [false])
    (TwoPrefixStep.ready (TwoScoreSource.scaleWidth N B R r))⟩

theorem gen_any (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B)
    (g:CBank→List Bool) (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j):
    let V:=TwoScoreSource.scaleWidth N B R r
    let cs:=candidates T k B l pre hR hr N le_rfl
    ∃ t g',
      Ticks (TM2.step TwoPrefixStep.machine) t (input T k B l pre hR hr g)
        ⟨some (.select (.argmax (.next false false))),none,
          TwoPrefixStep.owners (TwoCandidateCycle.owners g' (template T k B l pre hR hr) [] [] [] [] (RawArgmax.wire cs)) (ready V)⟩ ∧
      (∀ j,TwoCandidateRearm.kept j=true→g' j=(TwoTableCandidate.input T k B l pre hR hr).stk j):=by
  intro V cs
  obtain ⟨t,g',h,hKeep⟩:=actual_all T k B l pre hR hr hN hf g hg
  let a:=state .next g (template T k B l pre hR hr) N [false]
  have hrel:Related TwoPrefixStep.genLayout TwoPrefixStep.Phase.generate (fun _=>.select (.argmax (.next false false)))
      a (input T k B l pre hR hr g):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (a.stk j).map id=_;rw [List.map_id]
  obtain ⟨u,hu,hp,hf'⟩:=halt_to_next TwoPrefixStep.genLayout TwoPrefixStep.Phase.generate (fun _=>.select (.argmax (.next false false)))
    TwoAllCandidates.machine TwoPrefixStep.machine (fun _=>rfl) h hrel
  have he:u=TwoPrefixStep.owners (TwoCandidateCycle.owners g' (template T k B l pre hR hr) [] [] [] [] (RawArgmax.wire cs)) (ready V):=by
    funext j;cases j with
    | inl j=>have h:=congrFun hp j;change (u (.inl j)).map id=_ at h;rw [List.map_id] at h;exact h
    | inr j=>exact hf' _ (by intro k e;cases e)
  subst u;exact ⟨t,g',hu,hKeep⟩

theorem parked_clean (free:Bool) (V:ℕ) (pre:List ℕ):
    parked (PrefixSelect.output free V [1] pre).stk=ready V:=by
  funext j
  cases free <;> cases j with
  | pre=>rfl
  | temp=>rfl
  | argmax j=>
    cases j with
    | raw j=>cases j with
      | inl j=>rfl
      | inr j=>cases j <;> rename_i b <;> cases b <;> rfl
    | cmp j=>cases j with
      | arg o=>cases o <;> rfl
      | _=>rfl
    | token b=>cases b <;> rfl
    | _=>rfl

theorem transfer_exact (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (g:CBank→List Bool) (cs:List RawArgmax.Candidate) (free:Bool) (i:Fin N):
    let V:=TwoScoreSource.scaleWidth N B R r
    let sO:=(PrefixSelect.output free V [1] (TwoColumnSource.ranks pre++[i.val])).stk
    transfer (TwoCandidateCycle.owners g (template T k B l pre hR hr) [] [] [] [] (RawArgmax.wire cs)) sO=
      TwoCandidateCycle.owners g (template T k B l (Fin.snoc pre i) hR hr) [] [] [] [] []:=by
  intro V sO
  funext j
  by_cases hp:j=prefixTemplate
  · subst j;rw [transfer,Function.update_self]
    change PrefixRankAppend.wire (TwoColumnSource.ranks pre++[i.val])=_
    rw [←ranks_snoc]
    exact (input_prefix T k B l (Fin.snoc pre i) hR hr).symm
  · by_cases hs:j=TwoCandidateCycle.Bank.out
    · subst j;rw [transfer,Function.update_of_ne hp,Function.update_self]
      cases free <;> rfl
    · rw [transfer,Function.update_of_ne hp,Function.update_of_ne hs]
      cases j with
      | core j=>cases j with
        | template j=>
          have hj:j.val≠prefixBank:=by
            intro e;apply hp
            have he:j=(⟨prefixBank,by decide⟩:TwoCandidateRearm.Scratch):=Subtype.ext e
            rw [he];rfl
          exact input_static T k B l pre (Fin.snoc pre i) hR hr j.val hj
        | _=>rfl
      | out=>exact (hs rfl).elim
      | _=>rfl

theorem actual_step_any (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hpl:p+1+l≤B) (hk:k≤B+1) (hJ:0 < initialTwoJCount T k B)
    (g:CBank→List Bool) (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j):
    let V:=TwoScoreSource.scaleWidth N B R r
    ∃ i:Fin N,chooseCountStep (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) l k (occurrenceCount pre)=some i ∧
      ∃ t g',Ticks (TM2.step TwoPrefixStep.machine) t (input T k B l pre hR hr g)
        ⟨none,none,TwoPrefixStep.owners (TwoCandidateCycle.owners g' (template T k B l (Fin.snoc pre i) hR hr) [] [] [] [] []) (ready V)⟩ ∧
      (∀ j,TwoCandidateRearm.kept j=true→g' j=(TwoTableCandidate.input T k B l pre hR hr).stk j):=by
  intro V
  have hf:∀ i:Fin N,∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B:=by intro i j;have h:=occurrenceCount_le_prefix (Fin.snoc pre i) j;omega
  let cs:=candidates T k B l pre hR hr N le_rfl
  obtain ⟨i,hi,_⟩:=chooseCountStep_preserves hN (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) l k (occurrenceCount pre)
  have hc:=candidates_valid T k B l pre hR hr hN hf hk
  have hb:(RawArgmax.scan [1] false none cs).2=some (candidate T k B l pre i hR hr):=by
    rw [show cs=candidates T k B l pre hR hr N le_rfl from rfl,chosen_source T k B l pre hR hr hN hJ,hi];rfl
  obtain ⟨t,g',h1,hKeep⟩:=gen_any T k B l pre hR hr hN hf g hg
  let G:=TwoCandidateCycle.owners g' (template T k B l pre hR hr) [] [] [] [] (RawArgmax.wire cs)
  have hpre:G prefixTemplate=PrefixRankAppend.wire (TwoColumnSource.ranks pre):=input_prefix T k B l pre hR hr
  obtain ⟨u,hu,h2⟩:=select_run V cs (TwoColumnSource.ranks pre) G (candidate T k B l pre i hR hr) i.val N hpre rfl hc hb rfl
  rw [transfer_exact T k B l pre hR hr g' cs _ i,parked_clean] at h2
  exact ⟨i,hi,t+u,g',ticks_join h1 h2,hKeep⟩
end SharpSparseBases.Algorithm.Binary.TwoPrefixReuse

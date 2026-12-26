module
public import SharpSparseBases.AlgorithmMachineTwoFixedRowTrials

/-! Full original compact table→fixed row→actual singleton queue and
immediate finish column mask. The lookup's physical rank and row
owners alias the two-trial controller, not mathematical resets. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFixedRowHost
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
abbrev A:=TwoFixedRow.Bank
abbrev B:=TwoFixedRowTrials.Bank
abbrev Bank:=A⊕B
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | row (p:TwoFixedRow.Phase) | trials (p:TwoFixedRowTrials.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def route:A→Option B
  | .zero=>some (.single .zero)
  | .read (.packet .first)=>some (.single .stream)
  | .set .mask=>some (.single (.emit .row))
  | _=>none
set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
theorem route_cases {j:A} {k:B} (h:route j=some k):
    (j=.zero ∧ k=.single .zero) ∨
    (j=.read (.packet .first) ∧ k=.single .stream) ∨
    (j=.set .mask ∧ k=.single (.emit .row)):=by
  cases j with
  | read j=>cases j with
    | packet j=>cases j <;> simp [route] at h ⊢ <;> exact h.symm
    | index=>simp [route] at h
  | set j=>cases j <;> simp [route] at h ⊢ <;> exact h.symm
  | zero=>simp [route] at h ⊢;exact h.symm
  | _=>simp [route] at h
theorem route_inj {i j:A} {k:B} (hi:route i=some k) (hj:route j=some k):i=j:=by
  rcases route_cases hi with ⟨rfl,hi⟩|⟨rfl,hi⟩|⟨rfl,hi⟩ <;>
    rcases route_cases hj with ⟨rfl,hj⟩|⟨rfl,hj⟩|⟨rfl,hj⟩ <;>
    first | rfl | (subst k; simp_all)
def rowSlot (j:A):Bank:=match route j with | none=>.inl j | some k=>.inr k
def rowLayout:Layout TwoFixedRow.Alphabet Alphabet:=
  ⟨⟨rowSlot,by
    intro i j h
    cases ei:route i <;> cases ej:route j <;> simp [rowSlot,ei,ej] at h
    · exact h
    · subst_vars;exact route_inj ei ej⟩,fun _=>Equiv.refl Bool⟩
def trialsLayout:Layout TwoFixedRowTrials.Alphabet Alphabet:=
  ⟨⟨Sum.inr,fun _ _ h=>Sum.inr.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .row p=>relocate rowLayout Phase.row (fun _=>.trials (.copy true .take)) (TwoFixedRow.machine p)
  | .trials p=>relocate trialsLayout Phase.trials (fun _=>.done) (TwoFixedRowTrials.machine p)
  | .done=>.halt
def owners (a:A→List Bool) (b:B→List Bool):Bank→List Bool
  | .inl j=>if (route j).isSome then [] else a j
  | .inr k=>b k
def cfg (q:Option Phase) (r:Register) (a:A→List Bool) (b:B→List Bool):Cfg:=
  ⟨q,r,owners a b⟩
theorem calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | row p=>rw [machine,relocate_calls];exact TwoFixedRow.calls p
  | trials p=>rw [machine,relocate_calls];exact TwoFixedRowTrials.calls p
  | _=>decide
variable {N r:ℕ}
def rowWords (T:TwoTable N r N) (x:Fin N) (after:Bool):A→List Bool:=
  TwoFixedRow.owners (List.replicate x.val false) (List.replicate N false) [] (TwoFixedRow.table T)
    (if after then TwoFixedRow.ranks T x else []) [] (if after then Bitmap.mask {x} else [])
def trialWords (T:TwoTable N r N) (x:Fin N) (after:Bool):B→List Bool:=
  TwoFixedRowTrials.owners (if after then TwoFixedRow.ranks T x else []) (List.replicate N false)
    (if after then Bitmap.mask {x} else []) [false] [] []
def input (T:TwoTable N r N) (x:Fin N):Cfg:=
  cfg (some (.row (.copy 0 .take))) none (rowWords T x false) (trialWords T x false)
def middle (T:TwoTable N r N) (x:Fin N):Cfg:=
  cfg (some (.trials (.copy true .take))) none (rowWords T x true) (trialWords T x true)
def output (T:TwoTable N r N) (x:Fin N):Cfg:=
  cfg none (some false) (rowWords T x true)
    (TwoFixedRowTrials.owners [] (List.replicate N false) (Bitmap.mask {x}) (TwoFixedRowTrials.singletonQueue T x) []
      (Bitmap.mask (TwoFixedRowTrials.rowRanks T x).toFinset))
set_option linter.unusedSimpArgs false
theorem route_values (T:TwoTable N r N) (x:Fin N) (after:Bool) (j:A) (k:B) (h:route j=some k):
    rowWords T x after j=trialWords T x after k:=by
  rcases route_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    cases after <;> rfl
theorem row_projection (T:TwoTable N r N) (x:Fin N) (after:Bool):
    project rowLayout (owners (rowWords T x after) (trialWords T x after))=rowWords T x after:=by
  funext j
  change (owners _ _ (rowSlot j)).map id=_
  rw [List.map_id]
  cases h:route j with
  | none=>simp [rowSlot,h,owners]
  | some k=>simp [rowSlot,h,owners,route_values T x after j k h]
theorem row_stage (T:TwoTable N r N) (x:Fin N):
    ∃ n≤TwoFixedRow.price N (TwoFixedRow.table T).length,Ticks (TM2.step machine) n (input T x) (middle T x):=by
  obtain ⟨n,hn,h⟩:=TwoFixedRow.actual T x
  have hr:Related rowLayout Phase.row (fun _=>.trials (.copy true .take))
      (TwoFixedRow.cfg (some (.copy 0 .take)) (List.replicate x.val false) (List.replicate N false) [] (TwoFixedRow.table T) [] [] [])
      (input T x):=⟨rfl,rfl,row_projection T x false⟩
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next rowLayout Phase.row (fun _=>.trials (.copy true .take)) TwoFixedRow.machine machine (fun _=>rfl) h hr
  have e:u=(middle T x).stk:=by
    funext j
    by_cases hj:∃ k,j=rowSlot k
    · obtain ⟨k,rfl⟩:=hj
      have hh:=congrFun hp k
      have h2:=congrFun (row_projection T x true) k
      change (u (rowSlot k)).map id=rowWords T x true k at hh
      change ((middle T x).stk (rowSlot k)).map id=rowWords T x true k at h2
      simp only [List.map_id] at hh h2
      exact hh.trans h2.symm
    · rw [hf j (fun k h=>hj ⟨k,h⟩)]
      cases j with
      | inl j=>
        cases h:route j with
        | none=>exact (hj ⟨j,by simp [rowSlot,h]⟩).elim
        | some k=>simp [middle,input,cfg,owners,h]
      | inr j=>
        cases j with
        | single j=>
          cases j with
          | stream=>exact (hj ⟨TwoFixedRow.ranksOwner,rfl⟩).elim
          | emit j=>cases j with
            | row=>exact (hj ⟨TwoFixedRow.rowOwner,rfl⟩).elim
            | _=>rfl
          | _=>rfl
        | _=>rfl
  subst u
  exact ⟨n,hn,hu⟩
theorem actual (T:TwoTable N r N) (x:Fin N):
    ∃ n≤TwoFixedRow.price N (TwoFixedRow.table T).length+
      TwoFixedRowTrials.price N N r (TwoFixedRow.ranks T x).length+1,
      Ticks (TM2.step machine) n (input T x) (output T x):=by
  obtain ⟨n,hn,h1⟩:=row_stage T x
  obtain ⟨v,hv,h2⟩:=TwoFixedRowTrials.actual T x
  have hr:Related trialsLayout Phase.trials (fun _=>.done)
      (TwoFixedRowTrials.cfg (some (.copy true .take)) none (TwoFixedRow.ranks T x) (List.replicate N false) (Bitmap.mask {x}) [false] [] [])
      (middle T x):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change (trialWords T x true j).map id=_
    rw [List.map_id];rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next trialsLayout Phase.trials (fun _=>.done) TwoFixedRowTrials.machine machine (fun _=>rfl) h2 hr
  have e:u=(output T x).stk:=by
    funext j;cases j with
    | inl j=>exact hf _ (by intro k e;cases e)
    | inr j=>have hh:=congrFun hp j
             change (u (.inr j)).map id=(output T x).stk (.inr j) at hh
             simpa using hh
  subst u
  have h3:Ticks (TM2.step machine) 1 ⟨some .done,(some false),(output T x).stk⟩ (output T x):=ticks_one rfl
  exact ⟨n+v+1,by omega,ticks_join (ticks_join h1 hu) h3⟩
end SharpSparseBases.Algorithm.Binary.TwoFixedRowHost

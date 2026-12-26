module
public import SharpSparseBases.AlgorithmMachineTwoTableLoopOrder
public import SharpSparseBases.AlgorithmMachineTwoTableScoreMeaning

/-! Actual two-branch h2 job generator. The original table and selected
prefix are shared physical owners between the ordered-pair and first
moment branches. The job output is either kept separately (initial J/K)
or statically shared (candidate signed sum). -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTableBoth
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoTableLoopSource
abbrev Bank:=Bool×TwoTableLoop.Bank
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | generate (side:Bool) (p:TwoTableLoop.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def tableBank : TwoTableLoop.Bank:=.job .table
def prefixBank : TwoTableLoop.Bank:=.job .prefix
def outputBank : TwoTableLoop.Bank:=.job TwoFrameRearm.outBank
def shared (join:Bool) (j:TwoTableLoop.Bank):Bool:=
  decide (j=tableBank ∨ j=prefixBank ∨ (join=true ∧ j=outputBank))
def slot (join side:Bool) (j:TwoTableLoop.Bank):Bank:=(if shared join j then true else side,j)
def layout (join side:Bool):Layout TwoTableLoop.Alphabet Alphabet:=
  ⟨⟨slot join side,fun _ _ h=>congrArg Prod.snd h⟩,fun _=>Equiv.refl Bool⟩
def next (side:Bool):Phase:=if side then .generate false TwoTableLoop.start else .done
noncomputable def machine (join pairSign firstSign:Bool):Phase→Stmt
  | .generate side p=>relocate (layout join side) (Phase.generate side) (fun _=>next side)
      (TwoTableLoop.machine side (if side then pairSign else firstSign) p)
  | .done=>.halt
def owners (first pair:TwoTableLoop.Bank→List Bool):Bank→List Bool
  | (false,j)=>first j | (true,j)=>pair j
def park (join:Bool) (first:TwoTableLoop.Bank→List Bool):TwoTableLoop.Bank→List Bool:=
  fun j=>if shared join j then [] else first j
def afterPair (join:Bool) (first pair:TwoTableLoop.Bank→List Bool):TwoTableLoop.Bank→List Bool:=
  fun j=>if shared join j then pair j else first j
def afterFirst (join:Bool) (first pair:TwoTableLoop.Bank→List Bool):TwoTableLoop.Bank→List Bool:=
  fun j=>if shared join j then first j else pair j

theorem stack_calls (join pairSign firstSign:Bool) (p:Phase):stackCalls (machine join pairSign firstSign p)≤5:=by
  cases p with
  | generate side p=>rw [machine,relocate_calls];exact TwoTableLoop.stack_calls _ _ _
  | done=>decide +revert

theorem pair_run (join pairSign firstSign:Bool) (left j j':TwoTableLoop.Bank→List Bool) (t:ℕ)
    (h:Ticks (TM2.step (TwoTableLoop.machine true pairSign)) t
      ⟨some TwoTableLoop.start,none,j⟩ ⟨none,none,j'⟩):
    Ticks (TM2.step (machine join pairSign firstSign)) t
      ⟨some (.generate true TwoTableLoop.start),none,owners (park join left) j⟩
      ⟨some (.generate false TwoTableLoop.start),none,owners (park join left) j'⟩:=by
  have hr:Related (layout join true) (Phase.generate true) (fun (_:Reg)=>next true)
      ⟨some TwoTableLoop.start,none,j⟩
      ⟨some (.generate true TwoTableLoop.start),none,owners (park join left) j⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext q
    change ((owners (park join left) j (slot join true q))).map id=_
    simp [slot,owners]
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next (layout join true) (Phase.generate true) (fun _=>next true)
    (TwoTableLoop.machine true pairSign) (machine join pairSign firstSign) (fun _=>rfl) h hr
  have he:u=owners (park join left) j':=by
    funext q;rcases q with ⟨b,k⟩;cases b
    · exact huf _ (by
        intro a;change (false,k)≠slot join true a
        simp [slot])
    · have h:=congrFun huv k
      change (u (slot join true k)).map id=_ at h
      have hs:slot join true k=(true,k):=by simp [slot]
      rw [hs,List.map_id] at h
      exact h
  subst u;exact hu

theorem first_run (join pairSign firstSign:Bool) (left right final:TwoTableLoop.Bank→List Bool) (t:ℕ)
    (h:Ticks (TM2.step (TwoTableLoop.machine false firstSign)) t
      ⟨some TwoTableLoop.start,none,afterPair join left right⟩ ⟨none,none,final⟩):
    Ticks (TM2.step (machine join pairSign firstSign)) (t+1)
      ⟨some (.generate false TwoTableLoop.start),none,owners (park join left) right⟩
      ⟨none,none,owners (park join final) (afterFirst join final right)⟩:=by
  have hr:Related (layout join false) (Phase.generate false) (fun (_:Reg)=>next false)
      ⟨some TwoTableLoop.start,none,afterPair join left right⟩
      ⟨some (.generate false TwoTableLoop.start),none,owners (park join left) right⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change ((owners (park join left) right (slot join false k))).map id=_
    cases hk:shared join k <;> simp [slot,owners,park,afterPair,hk]
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next (layout join false) (Phase.generate false) (fun _=>next false)
    (TwoTableLoop.machine false firstSign) (machine join pairSign firstSign) (fun _=>rfl) h hr
  have he:u=owners (park join final) (afterFirst join final right):=by
    funext q;rcases q with ⟨b,k⟩
    have hget:u (slot join false k)=final k:=by
      have h:=congrFun huv k;change (u (slot join false k)).map id=_ at h
      rw [List.map_id] at h;exact h
    cases b <;> cases hk:shared join k
    · have hs:slot join false k=(false,k):=by simp [slot,hk]
      rw [hs] at hget
      simpa [owners,park,hk] using hget
    · have h:=huf (false,k) (by
        intro a e
        change (false,k)=slot join false a at e
        have e':k=a:=congrArg Prod.snd e;subst a
        simp [slot,hk] at e)
      simpa [owners,park,hk] using h
    · have h:=huf (true,k) (by
        intro a e
        change (true,k)=slot join false a at e
        have e':k=a:=congrArg Prod.snd e;subst a
        simp [slot,hk] at e)
      simpa [owners,afterFirst,hk] using h
    · have hs:slot join false k=(true,k):=by simp [slot,hk]
      rw [hs] at hget
      simpa [owners,afterFirst,hk] using hget
  subst u
  exact ticks_join hu (ticks_one rfl)

variable {N R r p:ℕ} {Z:Fin 0→Type}
def branchIn (pair:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (out:List Bool):TwoTableLoop.Bank→List Bool :=
  TwoTableLoop.owners (initialJob T pre out) (template pair B V l k weight T pre hR hr)
    (LocalOdometer.initialState (rad pair R r))
def branchOut (pair sign:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (out:List Bool):TwoTableLoop.Bank→List Bool :=
  TwoTableLoop.owners (actualJobs pair sign B V l k weight T pre hR hr out (count pair R r))
    (template pair B V l k weight T pre hR hr) (state pair R r (count pair R r))
def pairWire (a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):List Bool :=
  (generatedJobs true a B V l k weight T pre hR hr).flatMap RawScoreLoop.Job.wire++[false]
def input (join:Bool) (B V l k firstWeight pairWeight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):Cfg :=
  ⟨some (.generate true TwoTableLoop.start),none,owners
    (park join (branchIn false B V l k firstWeight T pre hR hr [false]))
    (branchIn true B V l k pairWeight T pre hR hr [false])⟩
def output (join pairSign firstSign:Bool) (B V l k firstWeight pairWeight:ℕ)
    (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N) (hR:0<R) (hr:0<r):Cfg :=
  let q:=branchOut true pairSign B V l k pairWeight T pre hR hr [false]
  let z:=branchOut false firstSign B V l k firstWeight T pre hR hr
      (if join then pairWire pairSign B V l k pairWeight T pre hR hr else [false])
  ⟨none,none,owners (park join z) (afterFirst join z q)⟩

theorem actual_both (join pairSign firstSign:Bool) (B V l k firstWeight pairWeight:ℕ)
    (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N) (hR:0<R) (hr:0<r)
    (hN:0<N) (hf:∀ j,occurrenceCount pre j+l≤B):
    ∃ t,Ticks (TM2.step (machine join pairSign firstSign)) t
      (input join B V l k firstWeight pairWeight T pre hR hr)
      (output join pairSign firstSign B V l k firstWeight pairWeight T pre hR hr):=by
  let left:=branchIn false B V l k firstWeight T pre hR hr [false]
  let right:=branchIn true B V l k pairWeight T pre hR hr [false]
  let q:=branchOut true pairSign B V l k pairWeight T pre hR hr [false]
  let tail:=if join then pairWire pairSign B V l k pairWeight T pre hR hr else [false]
  let nextIn:=branchIn false B V l k firstWeight T pre hR hr tail
  let final:=branchOut false firstSign B V l k firstWeight T pre hR hr tail
  obtain ⟨t,h⟩:=actual_loop true pairSign B V l k pairWeight T pre hR hr [false] hN hf
  have ht:=pair_run join pairSign firstSign left right q t h
  obtain ⟨u,hu⟩:=actual_loop false firstSign B V l k firstWeight T pre hR hr tail hN hf
  have he:afterPair join left q=nextIn:=by
    funext j
    by_cases hj:shared join j=true
    · have H:j=tableBank ∨ j=prefixBank ∨ (join=true ∧ j=outputBank):=by simpa [shared] using hj
      rw [afterPair,ite_eq_left hj]
      rcases H with rfl|rfl|⟨rfl,rfl⟩
      · exact jobs_table true pairSign B V l k pairWeight T pre hR hr [false] _
      · exact jobs_prefix true pairSign B V l k pairWeight T pre hR hr [false] _
      · exact generated_stream true pairSign B V l k pairWeight T pre hR hr [false]
    · simp [afterPair,hj]
      have ho:join=true→j≠outputBank:=by intro h e;apply hj;simp [shared,h,e]
      cases j with
      | job j=>
        by_cases h:j=TwoFrameRearm.outBank
        · subst j;cases join <;> first | rfl | exact False.elim (ho rfl rfl)
        · cases j with
          | job j=>
            change initialJob T pre [false] (.job j)=initialJob T pre tail (.job j)
            simp [initialJob,h]
          | table | «prefix» | index _ | saved | other | work=>rfl
      | template j=>rfl
      | od j=>rfl
      | work=>rfl
  change Ticks (TM2.step (TwoTableLoop.machine false firstSign)) u ⟨some TwoTableLoop.start,none,nextIn⟩ ⟨none,none,final⟩ at hu
  rw [←he] at hu
  exact ⟨_,ticks_join ht (first_run join pairSign firstSign left q final u hu)⟩


theorem separate_first_stream (pairSign firstSign:Bool) (B V l k firstWeight pairWeight:ℕ)
    (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N) (hR:0<R) (hr:0<r):
    (output false pairSign firstSign B V l k firstWeight pairWeight T pre hR hr).stk (false,outputBank)=
      (generatedJobs false firstSign B V l k firstWeight T pre hR hr).flatMap RawScoreLoop.Job.wire++[false]:=by
  exact generated_stream false firstSign B V l k firstWeight T pre hR hr [false]
theorem separate_pair_stream (pairSign firstSign:Bool) (B V l k firstWeight pairWeight:ℕ)
    (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N) (hR:0<R) (hr:0<r):
    (output false pairSign firstSign B V l k firstWeight pairWeight T pre hR hr).stk (true,outputBank)=
      (generatedJobs true pairSign B V l k pairWeight T pre hR hr).flatMap RawScoreLoop.Job.wire++[false]:=by
  exact generated_stream true pairSign B V l k pairWeight T pre hR hr [false]
theorem joined_stream (pairSign firstSign:Bool) (B V l k firstWeight pairWeight:ℕ)
    (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N) (hR:0<R) (hr:0<r):
    (output true pairSign firstSign B V l k firstWeight pairWeight T pre hR hr).stk (true,outputBank)=
      ((generatedJobs false firstSign B V l k firstWeight T pre hR hr++
        generatedJobs true pairSign B V l k pairWeight T pre hR hr).flatMap RawScoreLoop.Job.wire)++[false]:=by
  have h:=generated_stream false firstSign B V l k firstWeight T pre hR hr
    (pairWire pairSign B V l k pairWeight T pre hR hr)
  change actualJobs false firstSign B V l k firstWeight T pre hR hr
    (pairWire pairSign B V l k pairWeight T pre hR hr) (count false R r) TwoFrameRearm.outBank=_
  simpa [pairWire,List.flatMap_append,List.append_assoc] using h
theorem output_table (join pairSign firstSign:Bool) (B V l k firstWeight pairWeight:ℕ)
    (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N) (hR:0<R) (hr:0<r):
    (output join pairSign firstSign B V l k firstWeight pairWeight T pre hR hr).stk (true,tableBank)=
      TwoTableRead.tableWire (TwoTableRead.sourceRows T):=by
  cases join <;> exact jobs_table false firstSign B V l k firstWeight T pre hR hr _ _
theorem output_prefix (join pairSign firstSign:Bool) (B V l k firstWeight pairWeight:ℕ)
    (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N) (hR:0<R) (hr:0<r):
    (output join pairSign firstSign B V l k firstWeight pairWeight T pre hR hr).stk (true,prefixBank)=
      TwoTableJob.prefixWire pre:=by
  cases join <;> exact jobs_prefix false firstSign B V l k firstWeight T pre hR hr _ _
end SharpSparseBases.Algorithm.Binary.TwoTableBoth

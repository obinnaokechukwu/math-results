module
public import SharpSparseBases.AlgorithmMachineTwoPrefixRepeatTape
public import SharpSparseBases.AlgorithmMachineTwoInitialClock

/-! Source-derived initial integer weights physically shared with the
actual complete H2 conditional-expectation prefix controller. The
original table, J and 2K have a single retained physical owner each;
no host recomputation or injected score results. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoInitializedPrefix
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoCountJobs
open TwoCandidateCycle (CBank)
open TwoTableLoopSource (emptyPrefix empty_count)
set_option synthInstance.maxSize 10000
set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 0
abbrev Bank:=TwoTableInitial.Bank⊕TwoPrefixRepeat.Bank
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | initial (p:TwoTableInitial.Phase) | sample (p:TwoPrefixRepeat.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def sourceTable:TwoTableInitial.Bank:=.inl (true,TwoTableBoth.tableBank)
def sourceJ:TwoTableInitial.Bank:=.inr (TwoInitialScale.posBank false)
def sourceK:TwoTableInitial.Bank:=.inr (.inr (.inl .out))
def sampleOwner (j:CBank):TwoPrefixRepeat.Bank:=.step (.inl (.core (.job j)))
def sampleTable:TwoPrefixRepeat.Bank:=sampleOwner TwoCandidateStatic.tableBank
def sampleJ:TwoPrefixRepeat.Bank:=sampleOwner (.weight true)
def sampleK:TwoPrefixRepeat.Bank:=sampleOwner (.weight false)
def routeAlias (j:TwoPrefixRepeat.Bank):Option TwoTableInitial.Bank:=
  if j=sampleTable then some sourceTable else if j=sampleJ then some sourceJ else if j=sampleK then some sourceK else none
def slot (j:TwoPrefixRepeat.Bank):Bank:=
  match routeAlias j with | some i=>.inl i | none=>.inr j
theorem alias_injective {a b:TwoPrefixRepeat.Bank} {i:TwoTableInitial.Bank}
    (ha:routeAlias a=some i) (hb:routeAlias b=some i):a=b:=by
  have h (j:TwoPrefixRepeat.Bank) (h:routeAlias j=some i):
      (j=sampleTable ∧ i=sourceTable) ∨ (j=sampleJ ∧ i=sourceJ) ∨ (j=sampleK ∧ i=sourceK):=by
    unfold routeAlias at h
    split at h
    · exact Or.inl ⟨by assumption,(Option.some.inj h).symm⟩
    · split at h
      · exact Or.inr (Or.inl ⟨by assumption,(Option.some.inj h).symm⟩)
      · split at h
        · exact Or.inr (Or.inr ⟨by assumption,(Option.some.inj h).symm⟩)
        · cases h
  rcases h a ha with ⟨rfl,ha'⟩|⟨rfl,ha'⟩|⟨rfl,ha'⟩ <;>
    rcases h b hb with ⟨rfl,hb'⟩|⟨rfl,hb'⟩|⟨rfl,hb'⟩ <;>
      first | rfl | (exfalso; rw [ha'] at hb'; cases hb')
def initialLayout:Layout TwoTableInitial.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def sampleLayout:Layout TwoPrefixRepeat.Alphabet Alphabet:=⟨⟨slot,by
    intro a b h
    unfold slot at h
    cases ha:routeAlias a <;> cases hb:routeAlias b <;> rw [ha,hb] at h
    · exact Sum.inr.inj h
    · cases h
    · cases h
    · have e:=Sum.inl.inj h
      rw [e] at ha
      exact alias_injective ha hb⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
  | .initial p=>relocate initialLayout Phase.initial (fun _=>.sample .next) (TwoTableInitial.machine p)
  | .sample p=>relocate sampleLayout Phase.sample (fun _=>.done) (TwoPrefixRepeat.machine p)
  | .done=>.halt
def owners (a:TwoTableInitial.Bank→List Bool) (b:TwoPrefixRepeat.Bank→List Bool):Bank→List Bool
  | .inl j=>a j | .inr j=>if (routeAlias j).isSome then [] else b j
def restore (a:TwoTableInitial.Bank→List Bool) (b:TwoPrefixRepeat.Bank→List Bool):TwoPrefixRepeat.Bank→List Bool:=
  fun j=>match routeAlias j with | some i=>a i | none=>b j
theorem sample_project (a:TwoTableInitial.Bank→List Bool) (b:TwoPrefixRepeat.Bank→List Bool):
    project sampleLayout (owners a b)=restore a b:=by
  funext j
  change ((owners a b (slot j)).map id)=restore a b j
  rw [List.map_id]
  cases h:routeAlias j <;> simp [slot,h,owners,restore]
theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | initial p=>rw [machine,relocate_calls];exact TwoTableInitial.stack_calls p
  | sample p=>rw [machine,relocate_calls];exact TwoPrefixRepeat.stack_calls p
  | done=>decide

variable {N R r:ℕ} {Z:Fin 0→Type}
def sourceG (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r):CBank→List Bool:=
  fun j=>if TwoCandidateRearm.kept j then (TwoTableCandidate.input T k B (B-1) emptyPrefix hR hr).stk j else []
def actualFrame (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r):TwoPrefixRepeat.Cfg:=
  TwoPrefixRepeat.start T k B B emptyPrefix hR hr (sourceG T k B hR hr)
def blankFrame (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r):TwoPrefixRepeat.Cfg:=
  TwoPrefixRepeat.start T k B B emptyPrefix hR hr (fun _=>[])
def input (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r):Cfg:=
  ⟨some (.initial (.generate (.generate true TwoTableLoop.start))),none,
    owners (TwoTableInitial.input T k B hR hr).stk (blankFrame T k B hR hr).stk⟩
theorem sourceG_kept (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r) (j:CBank)
    (hj:TwoCandidateRearm.kept j=true):
    sourceG T k B hR hr j=(TwoTableCandidate.input T k B (B-1) emptyPrefix hR hr).stk j:=by simp [sourceG,hj]
theorem initial_table (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r):
    (TwoTableInitial.output T k B hR hr).stk sourceTable=
      TwoTableRead.tableWire (TwoTableRead.sourceRows T):=by
  exact TwoTableBoth.output_table false true true B (TwoScoreSource.scaleWidth N B R r) B k 1 1 T emptyPrefix hR hr
theorem initial_J (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r):
    (TwoTableInitial.output T k B hR hr).stk sourceJ=
      bits (TwoScoreSource.scaleWidth N B R r) (initialTwoJCount T k B):=rfl
theorem initial_K (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r):
    (TwoTableInitial.output T k B hR hr).stk sourceK=
      bits (TwoScoreSource.scaleWidth N B R r) (2*initialTwoKCount T k B):=by
  change bits _ (_+_)=_
  rw [two_mul]
theorem restored_frame (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r):
    restore (TwoTableInitial.output T k B hR hr).stk (blankFrame T k B hR hr).stk=
      (actualFrame T k B hR hr).stk:=by
  funext j
  by_cases ht:j=sampleTable
  · subst j
    rw [restore,show routeAlias sampleTable=some sourceTable from by decide]
    change (TwoTableInitial.output T k B hR hr).stk sourceTable=_
    rw [initial_table]
    change _=sourceG T k B hR hr TwoCandidateStatic.tableBank
    rw [sourceG_kept T k B hR hr _ (by decide),TwoCandidateStatic.input_table]
  · by_cases hj:j=sampleJ
    · subst j
      rw [restore,show routeAlias sampleJ=some sourceJ from by decide]
      change (TwoTableInitial.output T k B hR hr).stk sourceJ=_
      rw [initial_J]
      change _=sourceG T k B hR hr (.weight true)
      rw [sourceG_kept T k B hR hr _ (by decide)]
      rfl
    · by_cases hk:j=sampleK
      · subst j
        rw [restore,show routeAlias sampleK=some sourceK from by decide]
        change (TwoTableInitial.output T k B hR hr).stk sourceK=_
        rw [initial_K]
        change _=sourceG T k B hR hr (.weight false)
        rw [sourceG_kept T k B hR hr _ (by decide)]
        rfl
      · rw [restore,show routeAlias j=none from by simp [routeAlias,ht,hj,hk]]
        cases j with
        | step j=>cases j with
          | inl j=>cases j with
            | core j=>cases j with
              | job j=>
                change []=sourceG T k B hR hr j
                have h:TwoCandidateRearm.kept j=false:=by
                  cases hc:TwoCandidateRearm.kept j
                  · rfl
                  · have h:j=TwoCandidateStatic.tableBank ∨ ∃ b,j=.weight b:=by simpa [TwoCandidateRearm.kept] using hc
                    rcases h with rfl|⟨b,rfl⟩
                    · exact (ht rfl).elim
                    · cases b
                      · exact (hk rfl).elim
                      · exact (hj rfl).elim
                simp [sourceG,h]
              | _=>rfl
            | _=>rfl
          | _=>rfl
        | _=>rfl

theorem initial_run (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r)
    {t:ℕ} (h:Ticks (TM2.step TwoTableInitial.machine) t (TwoTableInitial.input T k B hR hr) (TwoTableInitial.output T k B hR hr)):
    Ticks (TM2.step machine) t (input T k B hR hr)
      ⟨some (.sample .next),none,owners (TwoTableInitial.output T k B hR hr).stk (blankFrame T k B hR hr).stk⟩:=by
  have hrel:Related initialLayout Phase.initial (fun _=>.sample .next)
    (TwoTableInitial.input T k B hR hr) (input T k B hR hr):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change ((TwoTableInitial.input T k B hR hr).stk j).map id=_;rw [List.map_id]
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next initialLayout Phase.initial (fun _=>.sample .next)
    TwoTableInitial.machine machine (fun _=>rfl) h hrel
  have he:u=owners (TwoTableInitial.output T k B hR hr).stk (blankFrame T k B hR hr).stk:=by
    funext j;cases j with
    | inl j=>have hh:=congrFun hp j;change (u (.inl j)).map id=_ at hh;rw [List.map_id] at hh;exact hh
    | inr j=>exact huf _ (by intro k e;cases e)
  subst u;exact hu

theorem sample_run (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ) (hR:0<R) (hr:0<r)
    {t:ℕ} {z:TwoPrefixRepeat.Cfg} (h:Ticks (TM2.step TwoPrefixRepeat.machine) t (actualFrame T k B hR hr) z)
    (hz:z.l=none) (hv:z.var=none):
    ∃ u,Ticks (TM2.step machine) (t+1)
      ⟨some (.sample .next),none,owners (TwoTableInitial.output T k B hR hr).stk (blankFrame T k B hR hr).stk⟩
      ⟨none,none,u⟩ ∧ project sampleLayout u=z.stk:=by
  have hrel:Related sampleLayout Phase.sample (fun _=>.done) (actualFrame T k B hR hr)
    ⟨some (.sample .next),none,owners (TwoTableInitial.output T k B hR hr).stk (blankFrame T k B hR hr).stk⟩:=by
    refine ⟨rfl,rfl,?_⟩
    rw [sample_project,restored_frame]
  have he:z=⟨none,none,z.stk⟩:=by cases z; simp_all
  rw [he] at h
  obtain ⟨u,hu,hp,_⟩:=halt_to_next sampleLayout Phase.sample (fun _=>.done)
    TwoPrefixRepeat.machine machine (fun _=>rfl) h hrel
  exact ⟨u,ticks_join hu (ticks_one rfl),hp⟩

theorem actual_sample (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B:ℕ)
    (hR:0<R) (hr:0<r) (hN:0<N) (hk:0<k) (hkb:k≤B) (hbr:B≤r):
    ∃ w:Fin B→Fin N,selectedTwoSample T (twoInitialWeight T k B) k B=some w ∧
      ∃ t u,Ticks (TM2.step machine) t (input T k B hR hr) ⟨none,none,u⟩ ∧
      u (slot (.step (.inl TwoPrefixStep.prefixTemplate)))=PrefixRankAppend.wire (TwoColumnSource.ranks w):=by
  have hJ:=initialTwoJCount_pos hN hR k B hk hkb (hkb.trans hbr) T
  obtain ⟨t,ht⟩:=TwoTableInitial.actual_initial T k B hR hr hN (by omega)
  obtain ⟨w,hw,n,z,hz,hl,hv,hpre,hKeep⟩:=TwoPrefixRepeat.actual_repeat T k B hR hr hN (by omega) hJ B emptyPrefix (by simp)
    (sourceG T k B hR hr) (sourceG_kept T k B hR hr)
  have hsel:selectedTwoSample T (twoInitialWeight T k B) k B=some w:=by
    have he:occurrenceCount (emptyPrefix (N:=N))=fun _=>0:=by funext i;simp [occurrenceCount,emptyPrefix]
    simpa [selectedTwoSample,he] using hw
  obtain ⟨u,hu,hp⟩:=sample_run T k B hR hr hz hl hv
  refine ⟨w,hsel,t+(n+1),u,ticks_join (initial_run T k B hR hr ht) hu,?_⟩
  have h:=congrFun hp (.step (.inl TwoPrefixStep.prefixTemplate))
  change (u (slot (.step (.inl TwoPrefixStep.prefixTemplate)))).map id=_ at h
  rw [List.map_id] at h
  rw [h,hpre]
  rfl
end SharpSparseBases.Algorithm.Binary.TwoInitializedPrefix

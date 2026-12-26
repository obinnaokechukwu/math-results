module
public import SharpSparseBases.AlgorithmMachineTwoAllDirectSource
public import SharpSparseBases.AlgorithmMachineTwoDenseRankPreserveFrame

/-! Actual raw dense source front: one paid row-count copy, then
genuine recovering of the literal row-major rank table from the
original singleton mark incidence. Shared N, r, marks and newly
computed table are the exact same physical owners used by the
complete direct-trial source. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectRankFront
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option linter.unusedSimpArgs false
abbrev RB:=TwoDenseRankPreserve.Bank
abbrev TB:=TwoAllDirectSource.Bank
abbrev Bank:=RB⊕(TB⊕Unit)
local instance rEq : DecidableEq RB:=inferInstance
local instance cEq : DecidableEq TwoAllTrials.Child:=inferInstance
local instance rrEq : DecidableEq TwoTrialRetire.Bank:=inferInstance
local instance aEq : DecidableEq TwoAllTrials.Bank:=inferInstance
local instance tEq : DecidableEq TB:=inferInstance
local instance bEq : DecidableEq Bank:=inferInstance
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | copy (p:CompactCopy.Phase) | rank (p:TwoDenseRankPreserve.Phase)
  | direct (p:TwoAllDirectSource.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def libBank (j:TwoFrameLibrary.Base):TB:=
  .inr (.inl (TwoAllTrials.childSlot (.inr (.inl (TwoLibraryOps.base j)))))
def routeAlias:RB→Option TB
  | .marks=>some (libBank (.dense true))
  | .child (.row .widthSeed)=>some (libBank .zeroN)
  | .child .cols=>some (libBank .zeroC)
  | .child .table=>some (libBank .table)
  | _=>none
theorem alias_inj {a b:RB} {j:TB} (ha:routeAlias a=some j) (hb:routeAlias b=some j):a=b:=by
  have h (x:RB) (hx:routeAlias x=some j):
      (x=.marks ∧ j=libBank (.dense true)) ∨
      (x=.child (.row .widthSeed) ∧ j=libBank .zeroN) ∨
      (x=.child .cols ∧ j=libBank .zeroC) ∨
      (x=.child .table ∧ j=libBank .table):=by
    cases x with
    | marks=>exact Or.inl ⟨rfl,(Option.some.inj hx).symm⟩
    | work=>cases hx
    | child x=>cases x with
      | row x=>cases x with
        | widthSeed=>exact Or.inr (Or.inl ⟨rfl,(Option.some.inj hx).symm⟩)
        | _=>cases hx
      | cols=>exact Or.inr (Or.inr (Or.inl ⟨rfl,(Option.some.inj hx).symm⟩))
      | table=>exact Or.inr (Or.inr (Or.inr ⟨rfl,(Option.some.inj hx).symm⟩))
      | _=>cases hx
  rcases h a ha with ⟨rfl,h1⟩|⟨rfl,h1⟩|⟨rfl,h1⟩|⟨rfl,h1⟩ <;>
    rcases h b hb with ⟨rfl,h2⟩|⟨rfl,h2⟩|⟨rfl,h2⟩|⟨rfl,h2⟩ <;> first | rfl | (rw [h1] at h2;cases h2)
def rankSlot (j:RB):Bank:=match routeAlias j with | none=>.inl j | some i=>.inr (.inl i)
def rankLayout:Layout TwoDenseRankPreserve.Alphabet Alphabet:=
  ⟨⟨rankSlot,by intro a b h;unfold rankSlot at h
                cases ha:routeAlias a <;> cases hb:routeAlias b <;> rw [ha,hb] at h
                · exact Sum.inl.inj h
                · cases h
                · cases h
                · have e:=Sum.inl.inj (Sum.inr.inj h)
                  rw [e] at ha
                  exact alias_inj ha hb⟩,fun _=>Equiv.refl Bool⟩
def copySlot:CompactCopy.Bank→Bank
  | .source=>.inr (.inl (libBank .zeroR)) | .out=>.inl (.child .rows) | .work=>.inr (.inr ())
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def directLayout:Layout TwoAllDirectSource.Alphabet Alphabet:=
  ⟨⟨fun j=>.inr (.inl j),fun _ _ h=>Sum.inl.inj (Sum.inr.inj h)⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.rank (.copy .take)) (CompactCopy.machine p)
  | .rank p=>relocate rankLayout Phase.rank (fun _=>.direct (.seed .init)) (TwoDenseRankPreserve.machine p)
  | .direct p=>relocate directLayout Phase.direct (fun _=>.done) (TwoAllDirectSource.machine p)
  | .done=>.halt
def owners (r:RB→List Bool) (t:TB→List Bool):Bank→List Bool
  | .inl j=>if (routeAlias j).isSome then [] else r j
  | .inr (.inl j)=>t j | _=>[]
def cfg (q:Option Phase) (r:RB→List Bool) (t:TB→List Bool):Cfg:=⟨q,none,owners r t⟩
variable {N R r:ℕ}
def blankDirect (T:TwoTable R r N):TB→List Bool:=
  Function.update (TwoAllDirectSource.initial T).stk (libBank .table) []
def rankReady (T:TwoTable R r N):RB→List Bool:=(TwoDenseRankPreserve.input T).stk
def initial (T:TwoTable R r N):Cfg:=cfg (some (.copy .take)) (fun _=>[]) (blankDirect T)
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | rank p=>rw [machine,relocate_calls];exact (TwoDenseRankPreserve.stack_calls p).trans (by decide)
  | direct p=>rw [machine,relocate_calls];exact TwoAllDirectSource.calls p
  | done=>decide
theorem copy_stage (T:TwoTable R r N):
    Ticks (TM2.step machine) (2*R+3) (initial T) (cfg (some (.rank (.copy .take))) (rankReady T) (blankDirect T)):=by
  have h:=CompactCopy.encoded_copy (List.replicate R false) [] none
  simp only [List.length_replicate,List.append_nil] at h
  have hr:Related copyLayout Phase.copy (fun _=>.rank (.copy .take))
    (CompactCopy.cfg .take none (List.replicate R false) [] []) (initial T):=by
      refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];cases j <;> rfl
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.rank (.copy .take))
      CompactCopy.machine machine (fun _=>rfl) h hr
  have e:z=owners (rankReady T) (blankDirect T):=by
    funext j
    cases j with
    | inl j=>
      by_cases hj:j=.child .rows
      · subst j;have hh:=congrFun hp .out
        change (z (.inl (.child .rows))).map id=List.replicate R false at hh
        change z (.inl (.child .rows))=List.replicate R false
        simpa using hh
      · rw [hf (.inl j) (by intro k;cases k with | out=>exact fun e=>hj (Sum.inl.inj e) | _=>intro e;cases e)]
        cases j with
        | marks | work=>rfl
        | child j=>cases j with
          | rows=>exact (hj rfl).elim
          | row j=>cases j with
            | rank j=>cases j <;> rfl
            | _=>rfl
          | record j=>cases j <;> rfl
          | _=>rfl
    | inr j=>cases j with
      | inl j=>by_cases hj:j=libBank .zeroR
               · subst j;have hh:=congrFun hp .source
                 change (z (.inr (.inl (libBank .zeroR)))).map id=List.replicate R false at hh
                 change z (.inr (.inl (libBank .zeroR)))=List.replicate R false
                 simpa using hh
               · exact hf _ (by intro k;cases k with | source=>exact fun e=>hj (Sum.inl.inj (Sum.inr.inj e)) | _=>intro e;cases e)
      | inr j=>cases j;have h:=congrFun hp .work;change (z (.inr (.inr ()))).map id=[] at h;simpa [owners] using h
  subst z;exact hz
theorem rank_stage (T:TwoTable R r N):
    Ticks (TM2.step machine)
      (2*(DenseRowRead.markedDense (available T) (marks T)).length+3+TwoDenseRankTable.price N r (TwoDenseRankTable.ranks T)+1)
      (cfg (some (.rank (.copy .take))) (rankReady T) (blankDirect T))
      (cfg (some (.direct (.seed .init))) (TwoDenseRankPreserve.finalWords T) (TwoAllDirectSource.initial T).stk):=by
  have h:=TwoDenseRankPreserve.encoded_frame T
  have hr:Related rankLayout Phase.rank (fun _=>.direct (.seed .init))
      (TwoDenseRankPreserve.input T) (cfg (some (.rank (.copy .take))) (rankReady T) (blankDirect T)):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change List.map id _=_
    rw [List.map_id]
    cases he:routeAlias j with
    | none=>simp [project,rankLayout,rankSlot,cfg,owners,he,rankReady]
    | some a=>
      have h:routeAlias j=some a:=he
      cases j with
      | marks=>cases h; rfl
      | work=>cases h
      | child j=>cases j with
        | row j=>cases j with
          | widthSeed=>cases h;rfl
          | _=>cases h
        | cols | table=>cases h;rfl
        | _=>cases h
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next rankLayout Phase.rank (fun _=>.direct (.seed .init))
      TwoDenseRankPreserve.machine machine (fun _=>rfl) h hr
  have e:z=owners (TwoDenseRankPreserve.finalWords T) (TwoAllDirectSource.initial T).stk:=by
    funext j
    cases j with
    | inl j=>cases he:routeAlias j with
      | none=>have h:=congrFun hp j
              change (z (rankSlot j)).map id=TwoDenseRankPreserve.finalWords T j at h
              change (z (rankSlot j)).map id=TwoDenseRankPreserve.finalWords T j at h
              rw [rankSlot,he,List.map_id] at h
              simpa [owners,he] using h
      | some a=>have h:=hf (.inl j) (by intro k;change Sum.inl j≠rankSlot k;unfold rankSlot;cases hk:routeAlias k <;> simp [hk];intro e;subst k;rw [he] at hk;cases hk)
                simpa [owners,he,cfg] using h
    | inr j=>cases j with
      | inr j=>exact hf _ (by intro k;change Sum.inr (Sum.inr j)≠rankSlot k;unfold rankSlot;cases hk:routeAlias k <;> simp [hk])
      | inl j=>
        by_cases hj:∃ k,routeAlias k=some j
        · obtain ⟨k,hk⟩:=hj
          have h:=congrFun hp k
          change (z (rankSlot k)).map id=TwoDenseRankPreserve.finalWords T k at h
          rw [show rankSlot k=.inr (.inl j) from by simp [rankSlot,hk],List.map_id] at h
          cases k with
          | marks=>cases hk;rw [h];rfl
          | work=>cases hk
          | child k=>cases k with
            | row k=>cases k <;> first | (cases hk;rw [h];rfl) | cases hk
            | cols | table=>cases hk;rw [h];rfl
            | _=>cases hk
        · have h:=hf (.inr (.inl j)) (by intro k;change Sum.inr (Sum.inl j)≠rankSlot k;unfold rankSlot;cases hk:routeAlias k <;> simp [hk];intro e;exact hj ⟨k,by simpa [e] using hk⟩)
          rw [h]
          change blankDirect T j=(TwoAllDirectSource.initial T).stk j
          have e:j≠libBank .table:=fun e=>hj ⟨.child .table,e.symm ▸ rfl⟩
          exact Function.update_of_ne e _ _
  subst z;exact hz

def clock (X N R r:ℕ):ℕ:=2*R+3+TwoDenseRankPreserve.clockBound N R r+TwoAllDirectSource.clock X r+1
theorem actual (X:ℕ) (T:TwoTable R r N) (hR:0<R) (hr:0<r) (hN:0<N)
    (hNX:N≤X) (hRX:R≤X) (hrX:r≤X):
    ∃ n≤clock X N R r,Ticks (TM2.step machine) n (initial T)
      (cfg none (TwoDenseRankPreserve.finalWords T)
        (TwoAllDirectSource.cfg none (TwoThresholdTriples.owners 0 0 0 (r+1) 2 1 0 0 [] [])
          (TwoAllTrials.output T).stk).stk):=by
  have h1:=copy_stage T
  have h2:=rank_stage T
  have hc:=TwoDenseRankPreserve.conversion_clock T
  obtain ⟨n,hn,h⟩:=TwoAllDirectSource.actual X T hR hr hN hNX hRX hrX
  have hr':Related directLayout Phase.direct (fun _=>.done) (TwoAllDirectSource.initial T)
      (cfg (some (.direct (.seed .init))) (TwoDenseRankPreserve.finalWords T) (TwoAllDirectSource.initial T).stk):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change ((TwoAllDirectSource.initial T).stk j).map id=_;simp
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next directLayout Phase.direct (fun _=>.done)
      TwoAllDirectSource.machine machine (fun _=>rfl) h hr'
  have e:z=owners (TwoDenseRankPreserve.finalWords T)
        (TwoAllDirectSource.cfg none (TwoThresholdTriples.owners 0 0 0 (r+1) 2 1 0 0 [] [])
          (TwoAllTrials.output T).stk).stk:=by
    funext j;cases j with
    | inl j=>exact hf _ (by intro k e;cases e)
    | inr j=>cases j with
      | inr j=>exact hf _ (by intro k e;cases e)
      | inl j=>have h:=congrFun hp j;change (z (.inr (.inl j))).map id=_ at h
               simpa [owners,TwoAllDirectSource.cfg] using h
  subst z
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join h1 h2) hz) (ticks_one rfl)⟩
  unfold clock;omega
end SharpSparseBases.Algorithm.Binary.TwoDirectRankFront

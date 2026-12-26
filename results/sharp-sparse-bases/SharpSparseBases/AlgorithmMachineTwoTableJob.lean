module
public import SharpSparseBases.AlgorithmMachineTwoTableSource
public import SharpSparseBases.AlgorithmMachineTwoSourceJob

/-! Actual source table and retained selected prefix to the h2 raw
score job. Row indices are physical unary words, both source rows are
read and restored, and the retained prefix is copied physically. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTableJob
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | job (j:TwoSourceJob.Bank) | table | prefix | index (side:Bool) | saved | other | work
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | copy (p:CompactCopy.Phase) | read (side:Bool) (p:TwoTableRead.Phase)
  | job (p:TwoSourceJob.Phase) | done deriving DecidableEq,Repr
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def jobRow (side:Bool):TwoSourceJob.Bank:=.inl (.inr (.inl (side,.rank .row)))
def jobPrefix : TwoSourceJob.Bank:=.inl (.inl .prefixWire)
def copySlot : CompactCopy.Bank→Bank | .source=>.prefix | .out=>.job jobPrefix | .work=>.work
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot,by intro x y h;cases x <;> cases y <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def readSlot (side:Bool):TwoTableRead.Bank→Bank
  | .index=>.index side | .packet .source=>.table | .packet .save=>.saved
  | .packet .first=>.job (jobRow side) | .packet .second=>.other
def readLayout (side:Bool):Layout TwoTableRead.Alphabet Alphabet:=⟨⟨readSlot side,by
  intro a b h;cases a <;> cases b <;> first | rfl | cases h |
    (rename_i a b;cases a <;> cases b <;> first | rfl | cases h) |
    (rename_i a;cases a <;> cases h)⟩,fun _=>Equiv.refl Bool⟩
def jobLayout:Layout TwoSourceJob.Alphabet Alphabet:=⟨⟨Bank.job,fun _ _ h=>Bank.job.inj h⟩,fun _=>Equiv.refl Bool⟩
def nextRead (pair side:Bool):Phase:=if pair && !side then .read true .next else .job (.source (.hist .next))
def machine (pair a:Bool):Phase→Stmt
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.read false .next) (CompactCopy.machine p)
  | .read side p=>relocate (readLayout side) (Phase.read side) (fun _=>nextRead pair side) (TwoTableRead.machine p)
  | .job p=>relocate jobLayout Phase.job (fun _=>.done) (TwoSourceJob.machine pair a p)
  | .done=>.halt
def owners (j:TwoSourceJob.Bank→List Bool) (table pre ix iy:List Bool):Bank→List Bool
  | .job k=>j k | .table=>table | .prefix=>pre | .index false=>ix | .index true=>iy | _=>[]
def rawIndex (x:ℕ):List Bool:=List.replicate x false
def emptyRows (j:TwoSourceJob.Bank→List Bool):TwoSourceJob.Bank→List Bool:=
  Function.update (Function.update j (jobRow false) []) (jobRow true) []
def rawJob (j:TwoSourceJob.Bank→List Bool):TwoSourceJob.Bank→List Bool:=
  Function.update (emptyRows j) jobPrefix []

theorem stack_calls (pair a:Bool) (p:Phase):stackCalls (machine pair a p)≤5:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | read s p=>rw [machine,relocate_calls];exact (TwoTableRead.stack_calls p).trans (by decide)
  | job p=>rw [machine,relocate_calls];exact TwoSourceJob.stack_calls pair a p
  | done=>decide +revert

theorem copy_run (pair a:Bool) (j:TwoSourceJob.Bank→List Bool) (table pre ix iy:List Bool)
    (h:j jobPrefix=[]):
    Ticks (TM2.step (machine pair a)) (2*pre.length+3)
      ⟨some (.copy .take),none,owners j table pre ix iy⟩
      ⟨some (.read false .next),none,owners (Function.update j jobPrefix pre) table pre ix iy⟩:=by
  have hr:Related copyLayout Phase.copy (fun _=>.read false .next) (CompactCopy.cfg .take none pre [] [])
      ⟨some (.copy .take),none,owners j table pre ix iy⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext q;cases q <;> simp [project,copyLayout,copySlot,owners,CompactCopy.cfg,CompactCopy.owners,h]
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.read false .next)
    CompactCopy.machine (machine pair a) (fun _=>rfl) (CompactCopy.encoded_copy pre [] none) hr
  have hget(q:CompactCopy.Bank):u (copySlot q)=CompactCopy.owners pre [] pre q:=by
    have h:=congrFun huv q;change (u (copySlot q)).map id=_ at h;rw [List.map_id,List.append_nil] at h;exact h
  have he:u=owners (Function.update j jobPrefix pre) table pre ix iy:=by
    funext q;cases q with
    | «prefix»=>exact hget .source
    | work=>exact hget .work
    | job q=>
      by_cases hq:q=jobPrefix
      · subst q;rw [owners,Function.update_self];exact hget .out
      · rw [huf _ (by intro k;cases k with
          | source=>intro e;cases e
          | work=>intro e;cases e
          | out=>intro e;exact hq (Bank.job.inj e))]
        simp [owners,Function.update_of_ne hq]
    | index b=>cases b <;> (apply huf;intro k;cases k <;> intro e <;> cases e)
    | _=>apply huf;intro k;cases k <;> intro e <;> cases e
  subst u;exact hu

theorem read_run (pair a side:Bool) (j:TwoSourceJob.Bank→List Bool) (pre:List Bool)
    (rows:List (List Bool)) (i:ℕ) (row:List Bool) (otherIndex:List Bool) (t:ℕ)
    (hzero:j (jobRow side)=[])
    (h:Ticks (TM2.step TwoTableRead.machine) t (TwoTableRead.input i rows) (TwoTableRead.output rows row)):
    Ticks (TM2.step (machine pair a)) t
      ⟨some (.read side .next),none,owners j (TwoTableRead.tableWire rows) pre
        (if side then otherIndex else rawIndex i) (if side then rawIndex i else otherIndex)⟩
      ⟨some (nextRead pair side),none,owners (Function.update j (jobRow side) row) (TwoTableRead.tableWire rows) pre
        (if side then otherIndex else []) (if side then [] else otherIndex)⟩:=by
  have hr:Related (readLayout side) (Phase.read side) (fun _=>nextRead pair side)
      (TwoTableRead.input i rows) ⟨some (.read side .next),none,owners j (TwoTableRead.tableWire rows) pre
        (if side then otherIndex else rawIndex i) (if side then rawIndex i else otherIndex)⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext q
    cases q with
    | index=>cases side <;> simp [project,readLayout,readSlot,owners,TwoTableRead.input,TwoTableRead.cfg,TwoTableRead.owners,rawIndex]
    | packet q=>cases q <;> simp [project,readLayout,readSlot,owners,TwoTableRead.input,TwoTableRead.cfg,TwoTableRead.owners,CompactRecord.owners,hzero]
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next (readLayout side) (Phase.read side) (fun _=>nextRead pair side)
    TwoTableRead.machine (machine pair a) (fun _=>rfl) h hr
  have hget(q:TwoTableRead.Bank):u (readSlot side q)=(TwoTableRead.output rows row).stk q:=by
    have h:=congrFun huv q;change (u (readSlot side q)).map id=_ at h;rw [List.map_id] at h;exact h
  have he:u=owners (Function.update j (jobRow side) row) (TwoTableRead.tableWire rows) pre
        (if side then otherIndex else []) (if side then [] else otherIndex):=by
    funext q;cases q with
    | table=>exact hget (.packet .source)
    | saved=>exact hget (.packet .save)
    | other=>exact hget (.packet .second)
    | «prefix»=>exact huf _ (by intro k;cases k <;> first | (rename_i k;cases k <;> intro e <;> cases e) | (intro e;cases e))
    | work=>exact huf _ (by intro k;cases k <;> first | (rename_i k;cases k <;> intro e <;> cases e) | (intro e;cases e))
    | index b=>
      by_cases hb:b=side
      · subst b;cases side <;> exact hget .index
      · have h:=huf (.index b) (by intro k;cases k with
          | index=>intro e;exact hb (Bank.index.inj e)
          | packet k=>cases k <;> intro e <;> cases e)
        rw [h];cases b <;> cases side <;> first | rfl | contradiction
    | job q=>
      by_cases hq:q=jobRow side
      · subst q;rw [owners,Function.update_self];exact hget (.packet .first)
      · rw [huf _ (by intro k;cases k with
          | index=>intro e;cases e
          | packet k=>cases k with
            | source=>intro e;cases e
            | save=>intro e;cases e
            | first=>intro e;exact hq (Bank.job.inj e)
            | second=>intro e;cases e)]
        simp [owners,Function.update_of_ne hq]
  subst u;exact hu

theorem job_run (pair a:Bool) (j j':TwoSourceJob.Cfg) (table pre:List Bool) (t:ℕ)
    (hj:j.l=some (.source (.hist .next))) (hr:j.var=none) (hj':j'.l=none) (hr':j'.var=none)
    (h:Ticks (TM2.step (TwoSourceJob.machine pair a)) t j j'):
    Ticks (TM2.step (machine pair a)) (t+1)
      ⟨some (.job (.source (.hist .next))),none,owners j.stk table pre [] []⟩
      ⟨none,none,owners j'.stk table pre [] []⟩:=by
  have hR:Related jobLayout Phase.job (fun _=>.done) j
      ⟨some (.job (.source (.hist .next))),none,owners j.stk table pre [] []⟩:=by
    refine ⟨by simp [Label,hj],by simp [hr],?_⟩
    funext q;change (j.stk q).map id=_;simp
  have h' : Ticks (TM2.step (TwoSourceJob.machine pair a)) t j ⟨none,none,j'.stk⟩:=by
    have he:j'=⟨none,none,j'.stk⟩:=by cases j';simp_all
    rw [←he];exact h
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next jobLayout Phase.job (fun _=>.done)
    (TwoSourceJob.machine pair a) (machine pair a) (fun _=>rfl) h' hR
  have he:u=owners j'.stk table pre [] []:=by
    funext q;cases q with
    | job q=>have h:=congrFun huv q;change (u (.job q)).map id=_ at h;rw [List.map_id] at h;exact h
    | index b=>cases b <;> (apply huf;intro k; simp [jobLayout])
    | _=>apply huf;intro k; simp [jobLayout]
  subst u
  exact ticks_join hu (ticks_one rfl)

variable {N R r p:ℕ} {Z:Fin 0→Type}
def row (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (x:Fin R):Fin r→Fin N :=
  fun a=>T.F x a emptyMiddle
def prefixWire (pre:Fin p→Fin N):List Bool:=PrefixRankAppend.wire (TwoColumnSource.ranks pre)
def rowWire (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (x:Fin R):List Bool:=
  PrefixRankAppend.wire (TwoColumnSource.ranks (row T x))
def source (pair:Bool) (w l:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (x y:Fin R) (c:Fin r) (fields:Fin 12→List Bool) (out:List Bool):Cfg :=
  ⟨some (.copy .take),none,owners
    (rawJob (TwoSourceJob.input pair w l pre (row T x) (row T y) c fields out).stk)
    (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) (prefixWire pre) (rawIndex x.val)
    (if pair then rawIndex y.val else [])⟩
def target (pair a:Bool) (w l:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (xs:List (TwoPlanList.Kind×ℕ)) (fields:Fin 12→List Bool) (out:List Bool):Cfg :=
  ⟨none,none,owners (TwoSourceJob.output pair a w l xs fields out).stk
    (TwoTableRead.tableWire (TwoTableRead.sourceRows T)) (prefixWire pre) [] []⟩

theorem raw_prefix (j:TwoSourceJob.Bank→List Bool):rawJob j jobPrefix=[]:=by simp [rawJob]
theorem raw_row (j:TwoSourceJob.Bank→List Bool) (side:Bool):rawJob j (jobRow side)=[]:=by
  cases side <;> simp [rawJob,emptyRows,jobRow,jobPrefix,Function.update]
theorem job_prefix_eq (pair:Bool) (w l:ℕ) (pre:Fin p→Fin N) (x y:Fin r→Fin N) (c:Fin r)
    (fields:Fin 12→List Bool) (out:List Bool):
    (TwoSourceJob.input pair w l pre x y c fields out).stk jobPrefix=prefixWire pre:=rfl
theorem job_row_eq (pair side:Bool) (w l:ℕ) (pre:Fin p→Fin N) (x y:Fin r→Fin N) (c:Fin r)
    (fields:Fin 12→List Bool) (out:List Bool):
    (TwoSourceJob.input pair w l pre x y c fields out).stk (jobRow side)=
      (if side then if pair then PrefixRankAppend.wire (TwoColumnSource.ranks y) else []
       else PrefixRankAppend.wire (TwoColumnSource.ranks x)):=by cases side <;> cases pair <;> rfl

theorem first_job (a:Bool) (w l B:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (x:Fin R) (c:Fin r) (fields:Fin 12→List Bool) (out:List Bool) (hw:B*B+2*B<w)
    (hf:∀ j,occurrenceCount pre j+l≤B):
    ∃ t,Ticks (TM2.step (machine false a)) t (source false w l T pre x x c fields out)
      (target false a w l T pre (TwoFactorRowsBounds.firstInputs (occurrenceCount pre) (columnKindOfRow (row T x) c)) fields out):=by
  let j:=TwoSourceJob.input false w l pre (row T x) (row T x) c fields out
  let rs:=TwoTableRead.sourceRows T
  let table:=TwoTableRead.tableWire rs
  let i:=rawIndex x.val
  let pw:=prefixWire pre
  let j0:=rawJob j.stk
  let j1:=Function.update j0 jobPrefix pw
  have h₁:=copy_run false a j0 table pw i [] (raw_prefix j.stk)
  obtain ⟨t,ht⟩:=TwoTableRead.encoded_source T x
  have h0:j1 (jobRow false)=[]:=by
    rw [show j1=Function.update j0 jobPrefix pw from rfl,Function.update_of_ne (by decide)]
    exact raw_row j.stk _
  have h₂:=read_run false a false j1 pw rs x.val (rowWire T x) [] t h0 ht
  have he:Function.update j1 (jobRow false) (rowWire T x)=j.stk:=by
    funext q
    have hp:j.stk jobPrefix=pw:=rfl
    have hX:j.stk (jobRow false)=rowWire T x:=rfl
    have hY:j.stk (jobRow true)=[]:=rfl
    unfold j1 j0 rawJob emptyRows
    by_cases h:q=jobPrefix
    · subst q;simp [Function.update,jobPrefix,jobRow];exact hp.symm
    · by_cases h':q=jobRow false
      · subst q;simp [Function.update,jobRow];exact hX.symm
      · by_cases h'':q=jobRow true
        · subst q;simp [Function.update,jobRow];exact hY.symm
        · simp [Function.update_of_ne,h,h',h'']
  rw [he] at h₂
  obtain ⟨n,hj⟩:=TwoSourceJob.first_job a w l B pre (row T x) c fields out hw hf
  have h₃:=job_run false a j _ table pw n rfl rfl rfl rfl hj
  exact ⟨_,ticks_join (ticks_join h₁ h₂) h₃⟩

theorem pair_job (a:Bool) (w l B:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (x y:Fin R) (c:Fin r) (fields:Fin 12→List Bool) (out:List Bool) (hw:B*B+2*B<w)
    (hf:∀ j,occurrenceCount pre j+l≤B):
    ∃ t,Ticks (TM2.step (machine true a)) t (source true w l T pre x y c fields out)
      (target true a w l T pre (TwoFactorRowsBounds.pairInputs (occurrenceCount pre) (columnKindOfRow (row T x) c) (columnKindOfRow (row T y) c)) fields out):=by
  let j:=TwoSourceJob.input true w l pre (row T x) (row T y) c fields out
  let rs:=TwoTableRead.sourceRows T
  let table:=TwoTableRead.tableWire rs
  let ix:=rawIndex x.val
  let iy:=rawIndex y.val
  let pw:=prefixWire pre
  let j0:=rawJob j.stk
  let j1:=Function.update j0 jobPrefix pw
  let j2:=Function.update j1 (jobRow false) (rowWire T x)
  have h₁:=copy_run true a j0 table pw ix iy (raw_prefix j.stk)
  obtain ⟨tx,htx⟩:=TwoTableRead.encoded_source T x
  have h0:j1 (jobRow false)=[]:=by
    rw [show j1=Function.update j0 jobPrefix pw from rfl,Function.update_of_ne (by decide)]
    exact raw_row j.stk _
  have h₂:=read_run true a false j1 pw rs x.val (rowWire T x) iy tx h0 htx
  obtain ⟨ty,hty⟩:=TwoTableRead.encoded_source T y
  have h0':j2 (jobRow true)=[]:=by
    rw [show j2=Function.update j1 (jobRow false) (rowWire T x) from rfl,Function.update_of_ne (by decide),
      show j1=Function.update j0 jobPrefix pw from rfl,Function.update_of_ne (by decide)]
    exact raw_row j.stk _
  have h₃:=read_run true a true j2 pw rs y.val (rowWire T y) [] ty h0' hty
  have he:Function.update j2 (jobRow true) (rowWire T y)=j.stk:=by
    funext q
    have hp:j.stk jobPrefix=pw:=rfl
    have hX:j.stk (jobRow false)=rowWire T x:=rfl
    have hY:j.stk (jobRow true)=rowWire T y:=rfl
    unfold j2 j1 j0 rawJob emptyRows
    by_cases h:q=jobPrefix
    · subst q;simp [Function.update,jobPrefix,jobRow];exact hp.symm
    · by_cases h':q=jobRow false
      · subst q;simp [Function.update,jobRow];exact hX.symm
      · by_cases h'':q=jobRow true
        · subst q;simp [Function.update,jobRow];exact hY.symm
        · simp [Function.update_of_ne,h,h',h'']
  rw [he] at h₃
  obtain ⟨n,hj⟩:=TwoSourceJob.pair_job a w l B pre (row T x) (row T y) c fields out hw hf
  have h₄:=job_run true a j _ table pw n rfl rfl rfl rfl hj
  exact ⟨_,ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄⟩
end SharpSparseBases.Algorithm.Binary.TwoTableJob

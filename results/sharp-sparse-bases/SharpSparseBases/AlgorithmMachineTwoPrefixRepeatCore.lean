module
public import SharpSparseBases.AlgorithmMachineTwoPrefixReuse
public import SharpSparseBases.AlgorithmMachineTwoTemplateUpdate
public import SharpSparseBases.AlgorithmTwoLoop

/-! Actual repeated direct H2 prefix selection. The future count is
a physical unary countdown; a fixed original unary N word is copied
to regenerate candidate ranks, the output sentinel is written, all
source score jobs and stable choice are computed, and literal
future-count template words are physically decremented between rounds. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoPrefixRepeat
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option linter.constructorNameAsVariable false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option synthInstance.maxHeartbeats 0
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoCandidateCycle TwoPrefixReuse TwoCountJobs
inductive Bank | step (j:TwoPrefixStep.Bank) | rankSeed | remaining | copyWork | lowerSaved deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | next | copy (p:CompactCopy.Phase) | seed | step (p:TwoPrefixStep.Phase)
  | after | lower (p:TwoTemplateUpdate.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg

def copySlot:CompactCopy.Bank→Bank
  | .source=>.rankSeed | .work=>.copyWork | .out=>.step (.inl .rank)
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def stepLayout:Layout TwoPrefixStep.Alphabet Alphabet:=⟨⟨Bank.step,fun _ _ h=>Bank.step.inj h⟩,fun _=>Equiv.refl Bool⟩
def lowerSlot:TwoTemplateUpdate.Bank→Bank
  | .template j=>.step (.inl (.core (.template j))) | .saved=>.lowerSaved
def lowerLayout:Layout TwoTemplateUpdate.Alphabet Alphabet:=
  ⟨⟨lowerSlot,by intro a b h;cases a <;> cases b <;> simp_all [lowerSlot]⟩,fun _=>Equiv.refl Bool⟩

def go (p:Phase):Stmt:=.goto fun _=>p
noncomputable def machine:Phase→Stmt
  | .next=>.pop .remaining (fun _ x=>x) (.branch Option.isSome (.load (fun _=>none) (go (.copy .take))) (go .done))
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.seed) (CompactCopy.machine p)
  | .seed=>.push (.step (.inl .out)) (fun _=>false) (go (.step (.generate .next)))
  | .step p=>relocate stepLayout Phase.step (fun _=>.after) (TwoPrefixStep.machine p)
  | .after=>.peek .remaining (fun _ x=>x) (.branch Option.isSome (.load (fun _=>none) (go (.lower (.ell false)))) (go .done))
  | .lower p=>relocate lowerLayout Phase.lower (fun _=>.next) (TwoTemplateUpdate.machine p)
  | .done=>.halt

def owners (s:TwoPrefixStep.Bank→List Bool) (r rem:List Bool):Bank→List Bool
  | .step j=>s j | .rankSeed=>r | .remaining=>rem | _=>[]
def cfg (q:Phase) (s:TwoPrefixStep.Bank→List Bool) (r rem:List Bool):Cfg:=⟨some q,none,owners s r rem⟩
def source (g:CBank→List Bool) (tmpl:TwoCandidateRearm.Scratch→List Bool) (V:ℕ) (rank out:List Bool):TwoPrefixStep.Bank→List Bool:=
  TwoPrefixStep.owners (TwoCandidateCycle.owners g tmpl rank [] [] [] out) (TwoPrefixStep.ready V)

theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | step p=>rw [machine,relocate_calls];exact TwoPrefixStep.stack_calls p
  | copy p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | lower p=>rw [machine,relocate_calls];exact (TwoTemplateUpdate.stack_calls p).trans (by decide)
  | _=>decide

theorem exact_stage {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (next:Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Reg)
    (hcode:∀ q,machine (tag q)=relocate L tag (fun _=>next) (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ Reg} {s:K→List Bool}
    {b:Cfg} {o:Bank→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,none,s⟩)
    (hb:Related L tag (fun _=>next) a b)
    (ho:project L o=s)
    (hf:∀ j,(∀ k,j≠L.slot k) → o j=b.stk j):
    Ticks (TM2.step machine) n b ⟨some next,none,o⟩:=by
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next L tag (fun _=>next) child machine hcode h hb
  have he:u=o:=by
    funext j;by_cases hj:∃ k,j=L.slot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun ho k
      rw [←h2] at h1
      have hh:=congrArg (List.map (L.symbols k)) h1
      simpa [project,List.map_map,Function.comp_def] using hh
    · rw [huf j (fun k e=>hj ⟨k,e⟩),hf j (fun k e=>hj ⟨k,e⟩)]
  subst u;exact hu

set_option linter.unusedSimpArgs false in
theorem next_succ (g:CBank→List Bool) (tmpl:TwoCandidateRearm.Scratch→List Bool) (V N l:ℕ):
    TM2.step machine (cfg .next (source g tmpl V [] []) (List.replicate N false) (List.replicate (l+1) false))=
      some (cfg (.copy .take) (source g tmpl V [] []) (List.replicate N false) (List.replicate l false)):=by
  simp [machine,TM2.step,TM2.stepAux,cfg,owners,List.replicate_succ,Function.update,go]
  funext j;cases j <;> rfl

theorem copy_run (g:CBank→List Bool) (tmpl:TwoCandidateRearm.Scratch→List Bool) (V N l:ℕ):
    Ticks (TM2.step machine) (2*N+3)
      (cfg (.copy .take) (source g tmpl V [] []) (List.replicate N false) (List.replicate l false))
      (cfg .seed (source g tmpl V (List.replicate N false) []) (List.replicate N false) (List.replicate l false)):=by
  let rank:=List.replicate N false
  have h:=CompactCopy.encoded_copy rank [] none
  simp only [rank,List.length_replicate,List.append_nil] at h
  apply exact_stage copyLayout Phase.copy .seed CompactCopy.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,source,TwoPrefixStep.owners,TwoCandidateCycle.owners,CompactCopy.cfg,CompactCopy.owners,rank]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,source,TwoPrefixStep.owners,TwoCandidateCycle.owners,CompactCopy.owners,rank]
  · intro j hj;cases j with
    | step j=>cases j with
      | inl j=>cases j with
        | rank=>exact (hj .out rfl).elim
        | _=>rfl
      | _=>rfl
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem seed_run (g:CBank→List Bool) (tmpl:TwoCandidateRearm.Scratch→List Bool) (V N l:ℕ):
    TM2.step machine (cfg .seed (source g tmpl V (List.replicate N false) []) (List.replicate N false) (List.replicate l false))=
      some (cfg (.step (.generate .next)) (source g tmpl V (List.replicate N false) [false]) (List.replicate N false) (List.replicate l false)):=by
  simp [machine,TM2.step,TM2.stepAux,cfg,owners,source,TwoPrefixStep.owners,TwoCandidateCycle.owners,Function.update,go]
  funext j;cases j with
  | step j=>cases j with
    | inl j=>cases j <;> rfl
    | _=>rfl
  | _=>rfl

variable {N R r p:ℕ} {Z:Fin 0→Type}
theorem step_run (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hpl:p+1+l≤B) (hk:k≤B+1) (hJ:0 < initialTwoJCount T k B)
    (g:CBank→List Bool) (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j):
    let V:=TwoScoreSource.scaleWidth N B R r
    ∃ i:Fin N,chooseCountStep (actualTwoRows T) (actualTwoPairs T) (twoInitialWeight T k B) l k (occurrenceCount pre)=some i ∧
      ∃ t g',Ticks (TM2.step machine) t
        (cfg (.step (.generate .next)) (source g (template T k B l pre hR hr) V (List.replicate N false) [false]) (List.replicate N false) (List.replicate l false))
        (cfg .after (source g' (template T k B l (Fin.snoc pre i) hR hr) V [] []) (List.replicate N false) (List.replicate l false)) ∧
      (∀ j,TwoCandidateRearm.kept j=true→g' j=(TwoTableCandidate.input T k B l pre hR hr).stk j):=by
  intro V
  obtain ⟨i,hi,t,g',h,hKeep⟩:=actual_step_any T k B l pre hR hr hN hpl hk hJ g hg
  refine ⟨i,hi,t,g',?_,hKeep⟩
  apply exact_stage stepLayout Phase.step .after TwoPrefixStep.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change ((source g (template T k B l pre hR hr) V (List.replicate N false) [false]) j).map id=_;rw [List.map_id];rfl
  · funext j;change ((source g' (template T k B l (Fin.snoc pre i) hR hr) V [] []) j).map id=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | step j=>exact (hj j rfl).elim
    | _=>rfl

set_option linter.unusedSimpArgs false in
theorem after_succ (s:TwoPrefixStep.Bank→List Bool) (N l:ℕ):
    TM2.step machine (cfg .after s (List.replicate N false) (List.replicate (l+1) false))=
      some (cfg (.lower (.ell false)) s (List.replicate N false) (List.replicate (l+1) false)):=by
  simp [machine,TM2.step,TM2.stepAux,cfg,owners,List.replicate_succ,go]

theorem lower_generic (g:CBank→List Bool) (tmpl tmpl':TwoCandidateRearm.Scratch→List Bool) (V N rem t:ℕ)
    (h:Ticks (TM2.step TwoTemplateUpdate.machine) t (TwoTemplateUpdate.cfg (.ell false) tmpl)
      ⟨none,none,TwoTemplateUpdate.owners tmpl'⟩):
    Ticks (TM2.step machine) t
      (cfg (.lower (.ell false)) (source g tmpl V [] []) (List.replicate N false) (List.replicate rem false))
      (cfg .next (source g tmpl' V [] []) (List.replicate N false) (List.replicate rem false)):=by
  apply exact_stage lowerLayout Phase.lower .next TwoTemplateUpdate.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,lowerLayout,lowerSlot,cfg,owners,source,TwoPrefixStep.owners,TwoCandidateCycle.owners,TwoCandidateRearm.owners,TwoTemplateUpdate.cfg,TwoTemplateUpdate.owners]
  · funext j;cases j <;> simp [project,lowerLayout,lowerSlot,owners,source,TwoPrefixStep.owners,TwoCandidateCycle.owners,TwoCandidateRearm.owners,TwoTemplateUpdate.owners]
  · intro j hj;cases j with
    | step j=>cases j with
      | inl j=>cases j with
        | core j=>cases j with
          | template j=>exact (hj (.template j) rfl).elim
          | _=>rfl
        | _=>rfl
      | _=>rfl
    | _=>rfl

theorem lower_run (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hl:l+1≤B) (g:CBank→List Bool) (V:ℕ):
    ∃ t≤8*width N B+15,Ticks (TM2.step machine) t
      (cfg (.lower (.ell false)) (source g (template T k B (l+1) pre hR hr) V [] []) (List.replicate N false) (List.replicate (l+1) false))
      (cfg .next (source g (template T k B l pre hR hr) V [] []) (List.replicate N false) (List.replicate (l+1) false)):=by
  obtain ⟨t,ht,h⟩:=TwoTemplateUpdate.actual_lower T k B l pre hR hr hN hl
  exact ⟨t,ht,lower_generic g _ _ V N (l+1) t h⟩

set_option linter.unusedSimpArgs false in
theorem finish (p:Phase) (hp:p=.next ∨ p=.after) (s:TwoPrefixStep.Bank→List Bool) (N:ℕ):
    Ticks (TM2.step machine) 2 (cfg p s (List.replicate N false) [])
      ⟨none,none,owners s (List.replicate N false) []⟩:=by
  have h:TM2.step machine (cfg p s (List.replicate N false) [])=some (cfg .done s (List.replicate N false) []):=by
    rcases hp with rfl|rfl <;> simp [machine,TM2.step,TM2.stepAux,cfg,owners,go]
  exact ticks_join (ticks_one h) (ticks_one rfl)

theorem ranks_cons (i:Fin N) {q:ℕ} (w:Fin q→Fin N):
    TwoColumnSource.ranks (Fin.cons i w)=i.val::TwoColumnSource.ranks w:=by
  unfold TwoColumnSource.ranks
  rw [List.ofFn_succ]
  simp


theorem kept_equal_generic (g g':CBank→List Bool) (j:CBank) (h:TwoCandidateRearm.kept j=true)
    (ht:g TwoCandidateStatic.tableBank=g' TwoCandidateStatic.tableBank) (hw:∀ b,g (.weight b)=g' (.weight b)):
    g j=g' j:=by
  have h:j=TwoCandidateStatic.tableBank ∨ ∃ b,j=.weight b:=by simpa [TwoCandidateRearm.kept] using h
  rcases h with rfl|⟨b,rfl⟩
  · exact ht
  · exact hw b

theorem weight_input_exact (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ)
    (pre:Fin p→Fin N) (hR:0<R) (hr:0<r) (b:Bool):
    (TwoTableCandidate.input T k B l pre hR hr).stk (.weight b)=
      bits (TwoScoreSource.scaleWidth N B R r) (if b then initialTwoJCount T k B else 2*initialTwoKCount T k B):=by
  cases b <;> rfl

theorem kept_source_equal (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l l':ℕ)
    (pre:Fin p→Fin N) {p':ℕ} (pre':Fin p'→Fin N) (hR:0<R) (hr:0<r) (j:CBank)
    (hj:TwoCandidateRearm.kept j=true):
    (TwoTableCandidate.input T k B l pre hR hr).stk j=(TwoTableCandidate.input T k B l' pre' hR hr).stk j:=
  kept_equal_generic _ _ j hj
    ((TwoCandidateStatic.input_table T k B l pre hR hr).trans (TwoCandidateStatic.input_table T k B l' pre' hR hr).symm)
    (fun b=>(weight_input_exact T k B l pre hR hr b).trans (weight_input_exact T k B l' pre' hR hr b).symm)

end SharpSparseBases.Algorithm.Binary.TwoPrefixRepeat

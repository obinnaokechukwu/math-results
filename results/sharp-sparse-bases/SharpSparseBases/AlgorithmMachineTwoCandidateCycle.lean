module
public import SharpSparseBases.AlgorithmMachineTwoCandidateRearm

/-! One actual candidate cycle: charge the whole finite scratch rearm,
append the actual rank to the retained original prefix, generate all
source first/pair jobs, and prepend the literal candidate record.
The rank and original template are kept physical owners. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoCandidateCycle
set_option synthInstance.maxSize 10000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 0
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoCandidateStatic
abbrev RB:=TwoCandidateRearm.Bank
inductive Bank | core (j:RB) | rank | rankCopy | work | temp | out deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev CBank:=TwoTableCandidate.Bank
def cslot (j:CBank):Bank:=.core (.job j)
inductive Phase
  | rearm (p:TwoCandidateRearm.Phase)
  | copy (b:Bool) (p:CompactCopy.Phase)
  | append (p:PrefixRankAppend.Phase)
  | generate (p:TwoTableCandidate.Phase)
  | packet (p:TwoCandidatePacket.Phase)
  | done
deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def rearmLayout:Layout TwoCandidateRearm.Alphabet Alphabet:=
  ⟨⟨Bank.core,fun _ _ h=>Bank.core.inj h⟩,fun _=>Equiv.refl Bool⟩
def genLayout:Layout TwoTableCandidate.Alphabet Alphabet:=
  ⟨⟨cslot,fun _ _ h=>TwoCandidateRearm.Bank.job.inj (Bank.core.inj h)⟩,fun _=>Equiv.refl Bool⟩
def copySlot : CompactCopy.Bank→Bank
  | .source=>.rank | .work=>.work | .out=>.rankCopy
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def appendSlot:PrefixRankAppend.Bank→Bank
  | .pre=>cslot prefixBank | .rank=>.rankCopy | .temp=>.temp
def appendLayout:Layout PrefixRankAppend.Alphabet Alphabet:=
  ⟨⟨appendSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def packetSlot:TwoCandidatePacket.Bank→Bank
  | .jobs=>cslot packetBank | .rank=>.rankCopy | .work=>.work | .out=>.out
def packetLayout:Layout TwoCandidatePacket.Alphabet Alphabet:=
  ⟨⟨packetSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def start:Phase:=.rearm (.drain (LocalRouteDrain.first TwoCandidateRearm.D))
noncomputable def machine:Phase→Stmt
  | .rearm p=>relocate rearmLayout Phase.rearm (fun _=>.copy false .take) (TwoCandidateRearm.machine false p)
  | .copy b p=>relocate copyLayout (Phase.copy b) (fun _=>if b then .packet (.copy .take) else .append (.reverse .move)) (CompactCopy.machine p)
  | .append p=>relocate appendLayout Phase.append (fun _=>.generate (.copy false (.read true))) (PrefixRankAppend.machine p)
  | .generate p=>relocate genLayout Phase.generate (fun _=>.copy true .take) (TwoTableCandidate.machine p)
  | .packet p=>relocate packetLayout Phase.packet (fun _=>.done) (TwoCandidatePacket.machine p)
  | .done=>.halt

def owners (g:CBank→List Bool) (tmpl:TwoCandidateRearm.Scratch→List Bool) (rank copy tmp work out:List Bool):Bank→List Bool
  | .core j=>TwoCandidateRearm.owners g tmpl (fun _=>[]) j
  | .rank=>rank | .rankCopy=>copy | .temp=>tmp | .work=>work | .out=>out
def cfg (p:Phase) (g:CBank→List Bool) (tmpl:TwoCandidateRearm.Scratch→List Bool)
    (rank copy tmp work out:List Bool):Cfg:=⟨some p,none,owners g tmpl rank copy tmp work out⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | rearm p=>rw [machine,relocate_calls];exact (TwoCandidateRearm.stack_calls false p).trans (by decide)
  | copy b p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | append p=>rw [machine,relocate_calls];exact (PrefixRankAppend.stack_calls p).trans (by decide)
  | generate p=>rw [machine,relocate_calls];exact TwoTableCandidate.stack_calls p
  | packet p=>rw [machine,relocate_calls];exact (TwoCandidatePacket.stack_calls p).trans (by decide)
  | done=>decide

/-- A related exact output is enough to identify every destination
owner, including all owners outside the child embedding. -/
theorem exact_stage {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (next:Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Reg)
    (hcode:∀ p,machine (tag p)=relocate L tag (fun _=>next) (child p))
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

theorem rearm_run (g:CBank→List Bool) (tmpl:TwoCandidateRearm.Scratch→List Bool) (rank out:List Bool):
    Ticks (TM2.step machine) (TwoCandidateRearm.drainPrice g+TwoCandidateRearm.copyPrice false tmpl (fun _=>[])+1)
      (cfg start g tmpl rank [] [] [] out)
      (cfg (.copy false .take) (TwoCandidateRearm.refill false g tmpl (fun _=>[])) tmpl rank [] [] [] out):=by
  apply exact_stage rearmLayout Phase.rearm (.copy false .take) (TwoCandidateRearm.machine false) (fun _=>rfl)
    (TwoCandidateRearm.encoded_rearm false g tmpl (fun _=>[]))
  · refine ⟨rfl,rfl,?_⟩;funext j;change (TwoCandidateRearm.owners g tmpl (fun _=>[]) j).map id=_;simp
  · funext j;change (TwoCandidateRearm.owners (TwoCandidateRearm.refill false g tmpl (fun _=>[])) tmpl (fun _=>[]) j).map id=_;simp
  · intro j hj;cases j with
    | core j=>exact (hj j rfl).elim
    | _=>rfl

theorem copy_run (b:Bool) (g:CBank→List Bool) (tmpl:TwoCandidateRearm.Scratch→List Bool) (rank out:List Bool):
    Ticks (TM2.step machine) (2*rank.length+3)
      (cfg (.copy b .take) g tmpl rank [] [] [] out)
      (cfg (if b then .packet (.copy .take) else .append (.reverse .move)) g tmpl rank rank [] [] out):=by
  apply exact_stage copyLayout (Phase.copy b) (if b then .packet (.copy .take) else .append (.reverse .move)) CompactCopy.machine
    (fun _=>rfl) (CompactCopy.encoded_copy rank [] none)
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,CompactCopy.owners]
  · intro j hj;cases j with
    | rankCopy=>exact (hj .out rfl).elim
    | _=>rfl

theorem append_run (g:CBank→List Bool) (tmpl:TwoCandidateRearm.Scratch→List Bool) (pre:List ℕ) (i:ℕ) (out:List Bool)
    (hp:g prefixBank=PrefixRankAppend.wire pre):
    Ticks (TM2.step machine) (2*(PrefixRankAppend.wire pre).length+i+9)
      (cfg (.append (.reverse .move)) g tmpl (List.replicate i false) (List.replicate i false) [] [] out)
      (cfg (.generate (.copy false (.read true))) (Function.update g prefixBank (PrefixRankAppend.wire (pre++[i])))
        tmpl (List.replicate i false) [] [] [] out):=by
  apply exact_stage appendLayout Phase.append (.generate (.copy false (.read true))) PrefixRankAppend.machine
    (fun _=>rfl) (PrefixRankAppend.encoded pre i none)
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,appendLayout,appendSlot,cslot,cfg,owners,TwoCandidateRearm.owners,PrefixRankAppend.input,PrefixRankAppend.cfg,PrefixRankAppend.owners,hp]
  · funext j;cases j <;> simp [project,appendLayout,appendSlot,cslot,owners,TwoCandidateRearm.owners,PrefixRankAppend.owners]
  · intro j hj;cases j with
    | core j=>cases j with
      | job j=>
        have h:j≠prefixBank:=by intro e;subst j;exact hj .pre rfl
        simp [owners,TwoCandidateRearm.owners,cfg,Function.update_of_ne h]
      | _=>rfl
    | rankCopy=>exact (hj .rank rfl).elim
    | _=>rfl

variable {N R r p:ℕ} {Z:Fin 0→Type}
theorem generate_run (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hf:∀ j,occurrenceCount pre j+l≤B)
    (tmpl:TwoCandidateRearm.Scratch→List Bool) (rank out:List Bool):
    ∃ t,Ticks (TM2.step machine) t
      (cfg (.generate (.copy false (.read true))) (TwoTableCandidate.input T k B l pre hR hr).stk tmpl rank [] [] [] out)
      (cfg (.copy true .take) (TwoTableCandidate.output T k B l pre hR hr).stk tmpl rank [] [] [] out):=by
  obtain ⟨t,h⟩:=TwoTableCandidate.actual_generator T k B l pre hR hr hN hf
  refine ⟨t,?_⟩
  apply exact_stage genLayout Phase.generate (.copy true .take) TwoTableCandidate.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change ((TwoTableCandidate.input T k B l pre hR hr).stk j).map id=_;simp
  · funext j;change ((TwoTableCandidate.output T k B l pre hR hr).stk j).map id=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | core j=>cases j with
      | job j=>exact (hj j rfl).elim
      | _=>rfl
    | _=>rfl

theorem packet_run (g:CBank→List Bool) (tmpl:TwoCandidateRearm.Scratch→List Bool) (i:ℕ) (c:RawArgmax.Candidate)
    (hc:c.token=List.replicate i false) (hg:g packetBank=c.jobs.flatMap RawScoreLoop.Job.wire++[false]) (out:List Bool):
    Ticks (TM2.step machine) (2*(g packetBank).length+i+7)
      (cfg (.packet (.copy .take)) g tmpl (List.replicate i false) (List.replicate i false) [] [] out)
      (cfg .done g tmpl (List.replicate i false) [] [] [] (c.wire++out)):=by
  obtain h:=TwoCandidatePacket.encoded_candidate c i hc out
  rw [hg]
  apply exact_stage packetLayout Phase.packet .done TwoCandidatePacket.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,packetLayout,packetSlot,cslot,cfg,owners,TwoCandidateRearm.owners,TwoCandidatePacket.input,TwoCandidatePacket.cfg,TwoCandidatePacket.owners,TwoCandidatePacket.tokenWord,hg]
  · funext j;cases j <;> simp [project,packetLayout,packetSlot,cslot,owners,TwoCandidateRearm.owners,TwoCandidatePacket.owners,hg]
  · intro j hj;cases j with
    | rankCopy=>exact (hj .rank rfl).elim
    | out=>exact (hj .out rfl).elim
    | _=>rfl

def template (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N) (hR:0<R) (hr:0<r):
    TwoCandidateRearm.Scratch→List Bool:=fun j=>(TwoTableCandidate.input T k B l pre hR hr).stk j.val

theorem restored (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (g:CBank→List Bool)
    (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j):
    TwoCandidateRearm.refill false g (template T k B l pre hR hr) (fun _=>[])=
      (TwoTableCandidate.input T k B l pre hR hr).stk:=by
  funext j;cases hj:TwoCandidateRearm.kept j
  · simp [TwoCandidateRearm.refill,hj,TwoCandidateRearm.route,TwoCandidateRearm.sourceWords,template]
  · simp [TwoCandidateRearm.refill,hj,hg j hj]

def candidate (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N) (i:Fin N)
    (hR:0<R) (hr:0<r):RawArgmax.Candidate :=
  ⟨List.replicate i.val false,TwoTableLoopSource.candidateGenerated T k B l (Fin.snoc pre i) hR hr⟩

theorem preserved (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N) (i:Fin N)
    (hR:0<R) (hr:0<r):
    ∀ j,TwoCandidateRearm.kept j=true→
      (TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk j=
      (TwoTableCandidate.input T k B l pre hR hr).stk j:=by
  intro j hj
  have h:j=tableBank ∨ ∃ b,j=.weight b:=by simpa [TwoCandidateRearm.kept] using hj
  rcases h with rfl|⟨b,rfl⟩
  · rw [output_table,input_table]
  · cases b <;> rfl

theorem actual_cycle (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (k B l:ℕ) (pre:Fin p→Fin N) (i:Fin N)
    (hR:0<R) (hr:0<r) (hN:0<N) (hf:∀ j,occurrenceCount (Fin.snoc pre i) j+l≤B)
    (g:CBank→List Bool) (out:List Bool)
    (hg:∀ j,TwoCandidateRearm.kept j=true→g j=(TwoTableCandidate.input T k B l pre hR hr).stk j):
    ∃ t,Ticks (TM2.step machine) t
      (cfg start g (template T k B l pre hR hr) (List.replicate i.val false) [] [] [] out)
      ⟨none,none,owners (TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk
        (template T k B l pre hR hr) (List.replicate i.val false) [] [] [] ((candidate T k B l pre i hR hr).wire++out)⟩:=by
  let tmpl:=template T k B l pre hR hr
  let gI:=(TwoTableCandidate.input T k B l pre hR hr).stk
  let gI':=(TwoTableCandidate.input T k B l (Fin.snoc pre i) hR hr).stk
  let gO:=(TwoTableCandidate.output T k B l (Fin.snoc pre i) hR hr).stk
  let rank:=List.replicate i.val false
  have h1:=rearm_run g tmpl rank out
  rw [restored T k B l pre hR hr g hg] at h1
  have h2:=copy_run false gI tmpl rank out
  have h3:=append_run gI tmpl (TwoColumnSource.ranks pre) i.val out (input_prefix T k B l pre hR hr)
  rw [prefix_extend T k B l pre i hR hr] at h3
  obtain ⟨t,h4⟩:=generate_run T k B l (Fin.snoc pre i) hR hr hN hf tmpl rank out
  have h5:=copy_run true gO tmpl rank out
  have h6:=packet_run gO tmpl i.val (candidate T k B l pre i hR hr) rfl
    (TwoTableCandidate.actual_stream T k B l (Fin.snoc pre i) hR hr) out
  have hall:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) h5) h6
  exact ⟨_,ticks_join hall (ticks_one rfl)⟩
end SharpSparseBases.Algorithm.Binary.TwoCandidateCycle

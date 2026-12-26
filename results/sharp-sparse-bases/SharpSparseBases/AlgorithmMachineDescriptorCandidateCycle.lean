module
public import SharpSparseBases.AlgorithmMachineDescriptorCandidateReadySource
public import SharpSparseBases.AlgorithmMachineTwoCandidatePacket
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorCandidateCycle
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev RB:=DescriptorCandidateRearm.Bank
abbrev GBank:=DescriptorCandidateRearm.GBank
inductive Bank | core (b:RB) | rank | rankCopy | work | temp | out deriving DecidableEq
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase
 | rearm (p:DescriptorCandidateRearm.Phase)
 | copy (b:Bool) (p:CompactCopy.Phase)
 | append (p:PrefixRankAppend.Phase)
 | generate (p:DescriptorFamilies.Phase)
 | packet (p:TwoCandidatePacket.Phase)
 | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def cslot (b:GBank):Bank:=.core (.gen b)
def rearmLayout:Layout DescriptorCandidateRearm.Alphabet Alphabet:=⟨⟨Bank.core,fun _ _ h=>Bank.core.inj h⟩,fun _=>Equiv.refl Bool⟩
def genLayout:Layout DescriptorFamilyLayout.Alphabet Alphabet:=
 ⟨⟨cslot,fun _ _ h=>DescriptorCandidateRearm.Bank.gen.inj (Bank.core.inj h)⟩,fun _=>Equiv.refl Bool⟩
def copySlot : CompactCopy.Bank→Bank
 | .source=>.rank | .work=>.work | .out=>.rankCopy
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=
 ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def appendSlot:PrefixRankAppend.Bank→Bank
 | .pre=>cslot DescriptorCandidateRearm.prefixBank | .rank=>.rankCopy | .temp=>.temp
def appendLayout:Layout PrefixRankAppend.Alphabet Alphabet:=
 ⟨⟨appendSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def packetSlot:TwoCandidatePacket.Bank→Bank
 | .jobs=>cslot DescriptorCandidateRearm.jobBank | .rank=>.rankCopy | .work=>.work | .out=>.out
def packetLayout:Layout TwoCandidatePacket.Alphabet Alphabet:=
 ⟨⟨packetSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def start:Phase:=.rearm DescriptorCandidateRearm.start
def genStart:DescriptorFamilies.Phase:=.pair (DescriptorFamilies.startRank 3 _)
noncomputable def machine (nz jp jnz ps hs:Bool):Phase→Stmt
 | .rearm p=>relocate rearmLayout Phase.rearm (fun _=>.copy false .take) (DescriptorCandidateRearm.machine p)
 | .copy b p=>relocate copyLayout (Phase.copy b) (fun _=>if b then .packet (.copy .take) else .append (.reverse .move)) (CompactCopy.machine p)
 | .append p=>relocate appendLayout Phase.append (fun _=>.generate genStart) (PrefixRankAppend.machine p)
 | .generate p=>relocate genLayout Phase.generate (fun _=>.copy true .take) (DescriptorFamilies.machine nz jp jnz ps hs p)
 | .packet p=>relocate packetLayout Phase.packet (fun _=>.done) (TwoCandidatePacket.machine p)
 | .done=>.halt
def owners (g:GBank→List Bool) (pre idx rank cp tmp work out:List Bool):Bank→List Bool
 | .core b=>DescriptorCandidateRearm.owners g pre idx b
 | .rank=>rank | .rankCopy=>cp | .temp=>tmp | .work=>work | .out=>out
def cfg (p:Option Phase) (g:GBank→List Bool) (pre idx rank cp tmp work out:List Bool):Cfg:=⟨p,none,owners g pre idx rank cp tmp work out⟩
theorem exact_stage (nz jp jnz ps hs:Bool) {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (next:Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Register)
    (hcode:∀ p,machine nz jp jnz ps hs (tag p)=relocate L tag (fun _=>next) (child p))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ Register} {s:K→List Bool}
    {b:Cfg} {o:Bank→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,none,s⟩)
    (hb:Related L tag (fun _=>next) a b)
    (ho:project L o=s)
    (hf:∀ j,(∀ k,j≠L.slot k) → o j=b.stk j):
    Ticks (TM2.step (machine nz jp jnz ps hs)) n b ⟨some next,none,o⟩:=by
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next L tag (fun _=>next) child (machine nz jp jnz ps hs) hcode h hb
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
theorem rearm_run (nz jp jnz ps hs:Bool) (g:GBank→List Bool) (pre idx rank out:List Bool) (U:ℕ) (hU:∀ b,(g b).length≤U):
    ∃ n≤Fintype.card GBank*(U+1)+1+1+(2*pre.length+3)+(2*idx.length+3)+1,
      Ticks (TM2.step (machine nz jp jnz ps hs)) n
        (cfg (some start) g pre idx rank [] [] [] out)
        (cfg (some (.copy false .take)) (DescriptorCandidateRearm.ready g pre idx) pre idx rank [] [] [] out):=by
  obtain ⟨n,hn,h⟩:=DescriptorCandidateRearm.encoded g pre idx U hU
  refine ⟨n,hn,?_⟩
  apply exact_stage nz jp jnz ps hs rearmLayout Phase.rearm (.copy false .take) DescriptorCandidateRearm.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change (DescriptorCandidateRearm.owners g pre idx j).map id=_;simp [DescriptorCandidateRearm.cfg]
  · funext j;change (DescriptorCandidateRearm.owners (DescriptorCandidateRearm.ready g pre idx) pre idx j).map id=_;simp
  · intro j hj;cases j with
    | core j=>exact (hj j rfl).elim
    | _=>rfl
theorem copy_run (nz jp jnz ps hs b:Bool) (g:GBank→List Bool) (pre idx rank out:List Bool):
    Ticks (TM2.step (machine nz jp jnz ps hs)) (2*rank.length+3)
      (cfg (some (.copy b .take)) g pre idx rank [] [] [] out)
      (cfg (some (if b then .packet (.copy .take) else .append (.reverse .move))) g pre idx rank rank [] [] out):=by
  apply exact_stage nz jp jnz ps hs copyLayout (Phase.copy b) (if b then .packet (.copy .take) else .append (.reverse .move)) CompactCopy.machine
    (fun _=>rfl) (CompactCopy.encoded_copy rank [] none)
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners]
  · funext j;cases j <;> simp [project,copyLayout,copySlot,owners,CompactCopy.owners]
  · intro j hj;cases j with
    | rankCopy=>exact (hj .out rfl).elim
    | _=>rfl
theorem append_run (nz jp jnz ps hs:Bool) (g:GBank→List Bool) (r:List ℕ) (pre idx:List Bool) (i:ℕ) (out:List Bool)
    (hp:g DescriptorCandidateRearm.prefixBank=PrefixRankAppend.wire r):
    Ticks (TM2.step (machine nz jp jnz ps hs)) (2*(PrefixRankAppend.wire r).length+i+9)
      (cfg (some (.append (.reverse .move))) g pre idx (List.replicate i false) (List.replicate i false) [] [] out)
      (cfg (some (.generate genStart)) (Function.update g DescriptorCandidateRearm.prefixBank (PrefixRankAppend.wire (r++[i])))
        pre idx (List.replicate i false) [] [] [] out):=by
  apply exact_stage nz jp jnz ps hs appendLayout Phase.append (.generate genStart) PrefixRankAppend.machine
    (fun _=>rfl) (PrefixRankAppend.encoded r i none)
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,appendLayout,appendSlot,cslot,cfg,owners,DescriptorCandidateRearm.owners,PrefixRankAppend.input,PrefixRankAppend.cfg,PrefixRankAppend.owners,hp]
  · funext j;cases j <;> simp [project,appendLayout,appendSlot,cslot,owners,DescriptorCandidateRearm.owners,PrefixRankAppend.owners]
  · intro j hj;cases j with
    | core j=>cases j with
      | gen j=>
        have h:j≠DescriptorCandidateRearm.prefixBank:=by intro e;subst j;exact hj .pre rfl
        simp [owners,DescriptorCandidateRearm.owners,cfg,Function.update_of_ne h]
      | _=>rfl
    | rankCopy=>exact (hj .rank rfl).elim
    | _=>rfl
theorem generate_run (nz jp jnz ps hs:Bool) (g z:GBank→List Bool) (pre idx rank out:List Bool) (n:ℕ)
    (h:Ticks (TM2.step (DescriptorFamilies.machine nz jp jnz ps hs)) n (DescriptorFamilies.cfg (some genStart) g) (DescriptorFamilies.cfg none z)):
      Ticks (TM2.step (machine nz jp jnz ps hs)) n
      (cfg (some (.generate genStart)) g pre idx rank [] [] [] out)
      (cfg (some (.copy true .take)) z pre idx rank [] [] [] out):=by
  apply exact_stage nz jp jnz ps hs genLayout Phase.generate (.copy true .take) (DescriptorFamilies.machine nz jp jnz ps hs) (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;change (g j).map id=g j;simp
  · funext j;change (z j).map id=z j;simp
  · intro j hj;cases j with
    | core j=>cases j with
      | gen j=>exact (hj j rfl).elim
      | _=>rfl
    | _=>rfl
theorem packet_run (nz jp jnz ps hs:Bool) (g:GBank→List Bool) (pre idx:List Bool) (i:ℕ) (c:RawArgmax.Candidate)
    (hc:c.token=List.replicate i false) (hg:g DescriptorCandidateRearm.jobBank=c.jobs.flatMap RawScoreLoop.Job.wire++[false]) (out:List Bool):
    Ticks (TM2.step (machine nz jp jnz ps hs)) (2*(g DescriptorCandidateRearm.jobBank).length+i+7)
      (cfg (some (.packet (.copy .take))) g pre idx (List.replicate i false) (List.replicate i false) [] [] out)
      (cfg (some .done) g pre idx (List.replicate i false) [] [] [] (c.wire++out)):=by
  have h:=TwoCandidatePacket.encoded_candidate c i hc out
  rw [hg]
  apply exact_stage nz jp jnz ps hs packetLayout Phase.packet .done TwoCandidatePacket.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,packetLayout,packetSlot,cslot,cfg,owners,DescriptorCandidateRearm.owners,TwoCandidatePacket.input,TwoCandidatePacket.cfg,TwoCandidatePacket.owners,TwoCandidatePacket.tokenWord,hg]
  · funext j;cases j <;> simp [project,packetLayout,packetSlot,cslot,owners,DescriptorCandidateRearm.owners,TwoCandidatePacket.owners,hg]
  · intro j hj;cases j with
    | rankCopy=>exact (hj .rank rfl).elim
    | out=>exact (hj .out rfl).elim
    | _=>rfl
end SharpSparseBases.Algorithm.Binary.DescriptorCandidateCycle

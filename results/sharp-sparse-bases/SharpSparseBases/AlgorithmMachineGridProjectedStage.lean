module
public import SharpSparseBases.AlgorithmMachineGridProjectedClean
public import SharpSparseBases.AlgorithmMachineGridRowChunk
public import SharpSparseBases.AlgorithmMachineLocalRouteCopy
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridProjectedStage
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank
 | chunk (side:Bool) (k:GridRowChunk.Bank)
 | project (k:GridProjectedRow.Bank)
 | template (j:Fin 4)
 | work | revI | revM
deriving DecidableEq,Fintype
inductive Phase
 | chunk (side:Bool) (p:GridRowChunk.Phase)
 | copy (p:LocalRouteCopy.Phase 4)
 | project (p:GridProjectedClean.Phase)
 | archiveI | archiveM | done
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def rawSlot:GridProjectedRow.Bank:=.trim (.inl .input)
def markSlot:GridProjectedRow.Bank:=.gate .marks
def chunkSlot (side:Bool):GridRowChunk.Bank→Bank
 | .out=>.project (if side then rawSlot else markSlot)
 | k=>.chunk side k
def chunkLayout (side:Bool):Layout GridRowChunk.Alphabet Alphabet:=⟨⟨chunkSlot side,by
  intro k l h;cases k <;> cases l <;> simp_all [chunkSlot]⟩,fun _=>Equiv.refl Bool⟩
def destSlot (j:Fin 4):GridProjectedRow.Bank:=
  ![.trim (.inl .front),.trim (.inr .quota),.gate .count,.foldM .front] j
def copySlot :LocalRouteCopy.Bank 4 4→Bank
 | .source j=>.template j | .dest j=>.project (destSlot j) | .work=>.work
def copyLayout:Layout (LocalRouteCopy.Alphabet (S:=4) (D:=4)) Alphabet:=⟨⟨copySlot,by
  intro k l h
  cases k <;> cases l <;> simp_all [copySlot]
  rename_i j j'
  fin_cases j <;> fin_cases j' <;> simp_all [destSlot]⟩,fun _=>Equiv.refl Bool⟩
def projectLayout:Layout GridProjectedClean.Alphabet Alphabet:=⟨⟨Bank.project,fun _ _ h=>Bank.project.inj h⟩,fun _=>Equiv.refl Bool⟩
def templates (N C T:ℕ):Fin 4→List Bool:=![GridRetainMask.tokens N,GridTrimMask.tokens T,GridMaskMarks.tokens C,GridFoldOr.tokens (N*C)]
def start:Phase:=.chunk true .take
noncomputable def projectStart:Phase:=.project (.run (.trim (.retain .scan)))
def chunkNext (side:Bool):Phase:=if side then .chunk false .take else .copy (LocalRouteCopy.firstPhase 4)
noncomputable def machine :Phase→Stmt
 | .chunk side p=>relocate (chunkLayout side) (.chunk side) (fun _=>chunkNext side) (GridRowChunk.machine p)
 | .copy p=>relocate copyLayout Phase.copy (fun _=>projectStart) (LocalRouteCopy.machine id p)
 | .project p=>relocate projectLayout Phase.project (fun _=>.archiveI) (GridProjectedClean.machine p)
 | .archiveI=>.pop (.project (.foldI .out)) (fun _ x=>x) (.branch Option.isSome (.push .revI (fun x=>x.getD false) (.goto fun _=>.archiveI)) (.goto fun _=>.archiveM))
 | .archiveM=>.pop (.project (.foldM .out)) (fun _ x=>x) (.branch Option.isSome (.push .revM (fun x=>x.getD false) (.goto fun _=>.archiveM)) (.goto fun _=>.done))
 | .done=>.halt
def owners (N C T L M:ℕ) (raw marks ri rm:List Bool):Bank→List Bool
 | .chunk side .source=>if side then raw else marks
 | .chunk side .count=>GridRowChunk.tokens (if side then L else M)
 | .template j=>templates N C T j
 | .revI=>ri | .revM=>rm | _=>[]
def cfg (q:Option Phase) (v:Reg) (s:Bank→List Bool):Cfg:=⟨q,v,s⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | chunk side p=>rw [machine,relocate_calls];exact Nat.le_trans (GridRowChunk.stack_calls p) (by decide)
  | copy p=>rw [machine,relocate_calls];exact Nat.le_trans (LocalRouteCopy.stack_calls id p) (by decide)
  | project p=>rw [machine,relocate_calls];exact GridProjectedClean.stack_calls p
  | archiveI | archiveM | done=>decide
def stageLoaded (s:Bank→List Bool) (raw marks:List Bool):Bank→List Bool:=
  Function.update (Function.update s (.project rawSlot) raw) (.project markSlot) marks
-- Actual first row loads form a literal prefix cut in each long raw array.
set_option linter.unusedSimpArgs false in
theorem load_chunks (N C T:ℕ) (raw marks rt mt ri rm:List Bool) (v:Reg):
    let s:=owners N C T raw.length marks.length (raw++rt) (marks++mt) ri rm
    let e:=stageLoaded (owners N C T raw.length marks.length rt mt ri rm) raw marks
    Ticks (TM2.step machine) (2*raw.length+2*marks.length+6) (cfg (some start) v s)
      (cfg (some (.copy (LocalRouteCopy.firstPhase 4))) none e):=by
  intro s e
  have h0:=GridRowChunk.encoded raw rt [] v
  have hr0:Related (chunkLayout true) (Phase.chunk true) (fun _=>chunkNext true)
      (GridRowChunk.cfg (some .take) v (raw++rt) (GridRowChunk.tokens raw.length) [] [] []) (cfg (some start) v s):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (s (chunkSlot true k)).map id=_;rw [List.map_id]
    cases k <;> rfl
  obtain ⟨s0,hs0,hv0,hf0⟩:=halt_to_next (chunkLayout true) (Phase.chunk true) (fun _=>chunkNext true) GridRowChunk.machine machine (fun _=>rfl) h0 hr0
  have hv0' (k:GridRowChunk.Bank):s0 (chunkSlot true k)=GridRowChunk.owners rt (GridRowChunk.tokens raw.length) [] [] raw k:=by
    have h:=congrFun hv0 k;change (s0 (chunkSlot true k)).map id=_ at h;simpa using h
  have hr1:Related (chunkLayout false) (Phase.chunk false) (fun _=>chunkNext false)
      (GridRowChunk.cfg (some .take) none (marks++mt) (GridRowChunk.tokens marks.length) [] [] []) (cfg (some (.chunk false .take)) none s0):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (s0 (chunkSlot false k)).map id=_;rw [List.map_id]
    rw [hf0 _ (by intro j;cases j <;> cases k <;> simp [chunkLayout,chunkSlot,rawSlot,markSlot])]
    cases k <;> rfl
  have h1:=GridRowChunk.encoded marks mt [] none
  obtain ⟨s1,hs1,hv1,hf1⟩:=halt_to_next (chunkLayout false) (Phase.chunk false) (fun _=>chunkNext false) GridRowChunk.machine machine (fun _=>rfl) h1 hr1
  have hv1' (k:GridRowChunk.Bank):s1 (chunkSlot false k)=GridRowChunk.owners mt (GridRowChunk.tokens marks.length) [] [] marks k:=by
    have h:=congrFun hv1 k;change (s1 (chunkSlot false k)).map id=_ at h;simpa using h
  change ∀ j,(∀ k,j≠chunkSlot false k)→s1 j=s0 j at hf1
  change ∀ j,(∀ k,j≠chunkSlot true k)→s0 j=s j at hf0
  have he:s1=e:=by
    funext k
    by_cases hA:∃ j,k=chunkSlot false j
    · obtain ⟨j,rfl⟩:=hA
      rw [hv1']
      cases j <;> simp [e,stageLoaded,owners,chunkSlot,GridRowChunk.owners,rawSlot,markSlot,Function.update]
    · rw [hf1 _ (by intro j h;exact hA ⟨j,h⟩)]
      by_cases hB:∃j,k=chunkSlot true j
      · obtain ⟨j,rfl⟩:=hB
        rw [hv0']; cases j <;> simp [e,stageLoaded,owners,chunkSlot,GridRowChunk.owners,rawSlot,markSlot,Function.update]
      · rw [hf0 _ (by intro j h;exact hB ⟨j,h⟩)]
        have hraw:k≠.project rawSlot:=by intro h;exact hB ⟨.out,h⟩
        have hmark:k≠.project markSlot:=by intro h;exact hA ⟨.out,h⟩
        rw [show e k=owners N C T raw.length marks.length rt mt ri rm k by simp [e,stageLoaded,hraw,hmark,Function.update]]
        cases k with
        | chunk side j=>cases side <;> cases j <;> first | rfl | exact False.elim (hA ⟨.source,rfl⟩) | exact False.elim (hB ⟨.source,rfl⟩)
        | project j | template j | work | revI | revM=>rfl
  subst s1
  have ht:=ticks_join hs0 hs1
  convert ht using 1
  all_goals first | omega | rfl
def withProject (s:Bank→List Bool) (p:GridProjectedRow.Bank→List Bool):Bank→List Bool
 | .project k=>p k | k=>s k
theorem copy_templates (N C T:ℕ) (raw:List (List Bool)) (blocks:List (List (Bool×List Bool)))
    (rt mt ri rm:List Bool):
    let s:=owners N C T raw.flatten.length (GridProjectedRow.rawMarkWire blocks).length rt mt ri rm
    let e:=stageLoaded s raw.flatten (GridProjectedRow.rawMarkWire blocks)
    let c:=GridProjectedRow.input N C T raw blocks
    Ticks (TM2.step machine) (LocalRouteCopy.priceFrom id (0:Fin 4) (templates N C T))
      (cfg (some (.copy (LocalRouteCopy.firstPhase 4))) none e)
      (cfg (some projectStart) none (withProject s c.stk)) :=by
  intro s e c
  have h:=LocalRouteCopy.encoded_from id (0:Fin 4) (templates N C T) (fun _=>[]) none
  simp only [List.append_nil,id_eq] at h
  have hr:Related copyLayout Phase.copy (fun _=>projectStart)
      (LocalRouteCopy.cfg (some (.copy 0 .take)) none (templates N C T) (fun _=>[])) (cfg (some (.copy (LocalRouteCopy.firstPhase 4))) none e):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (e (copySlot k)).map id=_;rw [List.map_id]
    cases k with
    | source i=>rfl
    | work=>rfl
    | dest i=>fin_cases i <;> rfl
  obtain ⟨s0,hs0,hp,hf⟩:=halt_to_next copyLayout Phase.copy (fun _=>projectStart) (LocalRouteCopy.machine id) machine (fun _=>rfl) h hr
  change ∀ j,(∀ k,j≠copySlot k)→s0 j=e j at hf
  have hp' (k:LocalRouteCopy.Bank 4 4):s0 (copySlot k)=LocalRouteCopy.owners (templates N C T) (templates N C T) k:=by
    have h:=congrFun hp k;change (s0 (copySlot k)).map id=_ at h;simpa using h
  have he:s0=withProject s c.stk:=by
    funext k
    by_cases hk:∃j,k=copySlot j
    · obtain ⟨j,rfl⟩:=hk
      rw [hp']
      cases j with
      | source i=>rfl
      | dest i=>fin_cases i <;> rfl
      | work=>rfl
    · rw [hf _ (by intro j h;exact hk ⟨j,h⟩)]
      cases k with
      | chunk side j=>rfl
      | template j=>exact False.elim (hk ⟨.source j,rfl⟩)
      | work=>exact False.elim (hk ⟨.work,rfl⟩)
      | revI | revM=>rfl
      | project j=>
        have hne:∀i:Fin 4,j≠destSlot i:=by intro i h;exact hk ⟨.dest i,congrArg Bank.project h⟩
        have h0:=hne 0;have h1:=hne 1;have h2:=hne 2;have h3:=hne 3
        fin_cases j <;> first | rfl | exact False.elim (h0 rfl) | exact False.elim (h1 rfl) | exact False.elim (h2 rfl) | exact False.elim (h3 rfl)
  subst s0
  exact hs0
set_option linter.unusedSimpArgs false in
theorem archiveI_step (s:Bank→List Bool) (a:Bool) (tail:List Bool) (h:s (.project (.foldI .out))=a::tail) (v:Reg):
    TM2.step machine (cfg (some .archiveI) v s)=some (cfg (some .archiveI) (some a)
      (Function.update (Function.update s (.project (.foldI .out)) tail) .revI (a::s .revI))) :=by
  simp [TM2.step,TM2.stepAux,machine,cfg,h,Function.update]
set_option linter.unusedSimpArgs false in
theorem archiveM_step (s:Bank→List Bool) (a:Bool) (tail:List Bool) (h:s (.project (.foldM .out))=a::tail) (v:Reg):
    TM2.step machine (cfg (some .archiveM) v s)=some (cfg (some .archiveM) (some a)
      (Function.update (Function.update s (.project (.foldM .out)) tail) .revM (a::s .revM))) :=by
  simp [TM2.step,TM2.stepAux,machine,cfg,h,Function.update]
theorem archiveI_run (s:Bank→List Bool) (xs:List Bool) (h:s (.project (.foldI .out))=xs) (v:Reg):
    Ticks (TM2.step machine) (xs.length+1) (cfg (some .archiveI) v s)
      (cfg (some .archiveM) none (Function.update (Function.update s (.project (.foldI .out)) []) .revI (xs.reverse++s .revI))) :=by
  induction xs generalizing s v with
  | nil=>
    have he:Function.update s (.project (.foldI .out)) []=s:=by
      funext k;by_cases hk:k=.project (.foldI .out) <;> simp_all
    rw [he];simp
    exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,h])
  | cons a xs ih=>
    let s':=Function.update (Function.update s (.project (.foldI .out)) xs) .revI (a::s .revI)
    have h':s' (.project (.foldI .out))=xs:=by simp [s']
    have ht:=ticks_join (ticks_one (archiveI_step s a xs h v)) (ih s' h' (some a))
    have he:Function.update (Function.update s' (.project (.foldI .out)) []) .revI (xs.reverse++s' .revI)=
        Function.update (Function.update s (.project (.foldI .out)) []) .revI ((a::xs).reverse++s .revI):=by
      funext k
      by_cases h1:k=.revI <;> by_cases h2:k=.project (.foldI .out) <;> simp_all [s',List.reverse_cons,List.append_assoc,Function.update]
    rw [he] at ht
    convert ht using 1
    simp [Nat.add_comm]
theorem archiveM_run (s:Bank→List Bool) (xs:List Bool) (h:s (.project (.foldM .out))=xs) (v:Reg):
    Ticks (TM2.step machine) (xs.length+1) (cfg (some .archiveM) v s)
      (cfg (some .done) none (Function.update (Function.update s (.project (.foldM .out)) []) .revM (xs.reverse++s .revM))) :=by
  induction xs generalizing s v with
  | nil=>
    have he:Function.update s (.project (.foldM .out)) []=s:=by
      funext k;by_cases hk:k=.project (.foldM .out) <;> simp_all
    rw [he];simp
    exact ticks_one (by simp [TM2.step,TM2.stepAux,machine,cfg,h])
  | cons a xs ih=>
    let s':=Function.update (Function.update s (.project (.foldM .out)) xs) .revM (a::s .revM)
    have h':s' (.project (.foldM .out))=xs:=by simp [s']
    have ht:=ticks_join (ticks_one (archiveM_step s a xs h v)) (ih s' h' (some a))
    have he:Function.update (Function.update s' (.project (.foldM .out)) []) .revM (xs.reverse++s' .revM)=
        Function.update (Function.update s (.project (.foldM .out)) []) .revM ((a::xs).reverse++s .revM):=by
      funext k
      by_cases h1:k=.revM <;> by_cases h2:k=.project (.foldM .out) <;> simp_all [s',List.reverse_cons,List.append_assoc,Function.update]
    rw [he] at ht
    convert ht using 1
    simp [Nat.add_comm]
def inputBound (N C T:ℕ) (raw:List (List Bool)) (blocks:List (List (Bool×List Bool))):ℕ:=
  raw.flatten.length+(GridProjectedRow.rawMarkWire blocks).length+N+C+T+N*C
set_option linter.unusedSimpArgs false in
theorem initial_bound (N C T:ℕ) (raw:List (List Bool)) (blocks:List (List (Bool×List Bool))):
    Bounded (GridProjectedRow.input N C T raw blocks).stk (inputBound N C T raw blocks):=by
  intro k
  cases k with
  | trim j=>cases j <;> rename_i j <;> cases j <;> simp [GridProjectedRow.input,GridProjectedRow.owners,GridRowTrimJoin.owners,GridRetainMask.owners,GridMaskMarks.owners,GridFoldOr.owners,GridRetainMask.tokens,GridTrimMask.tokens,GridMaskMarks.tokens,GridFoldOr.tokens,inputBound] <;> omega
  | gate j | foldI j | foldM j=>cases j <;> simp [GridProjectedRow.input,GridProjectedRow.owners,GridRowTrimJoin.owners,GridRetainMask.owners,GridMaskMarks.owners,GridFoldOr.owners,GridRetainMask.tokens,GridTrimMask.tokens,GridMaskMarks.tokens,GridFoldOr.tokens,inputBound] <;> omega
def stagePrice (N C T:ℕ) (raw:List (List Bool)) (blocks:List (List (Bool×List Bool))):ℕ:=
  let P:=GridProjectedRow.price N C T raw blocks
  2*raw.flatten.length+2*(GridProjectedRow.rawMarkWire blocks).length+6+
  LocalRouteCopy.priceFrom id (0:Fin 4) (templates N C T)+
  P+Fintype.card GridProjectedRow.Bank*(inputBound N C T raw blocks+5*P+1)+2+
  N+N*C+3
theorem encoded (N C T:ℕ) (hN:0<N) (hC:0<C) (raw:List (List Bool)) (blocks:List (List (Bool×List Bool)))
    (hraw:∀r∈raw,r.length=N) (hne:raw≠[]) (hblocks:∀xs∈blocks,xs.length=N) (hbne:blocks≠[])
    (hmarks:∀xs∈blocks,∀z∈xs,z.2.length=C)
    (he:(GridProjectedRow.iBlocks blocks).flatten=GridTrimMask.mask T (GridRetainMask.retainBlocks (GridRetainMask.tokens N) raw))
    (rt mt ri rm:List Bool) (v:Reg):
    let rawWire:=raw.flatten
    let markWire:=GridProjectedRow.rawMarkWire blocks
    let I:=GridFoldOr.finalSeen (GridFoldOr.tokens N) (GridProjectedRow.iBlocks blocks)
    let M:=GridFoldOr.finalSeen (GridFoldOr.tokens (N*C)) (GridProjectedRow.mBlocks blocks)
    ∃ n≤stagePrice N C T raw blocks,Ticks (TM2.step machine) n
      (cfg (some start) v (owners N C T rawWire.length markWire.length (rawWire++rt) (markWire++mt) ri rm))
      (cfg none none (owners N C T rawWire.length markWire.length rt mt (I.reverse++ri) (M.reverse++rm))) :=by
  intro rawWire markWire I M
  let s:=owners N C T rawWire.length markWire.length rt mt ri rm
  let c:=GridProjectedRow.input N C T raw blocks
  let p:=GridProjectedRow.price N C T raw blocks
  have hload:=load_chunks N C T rawWire markWire rt mt ri rm v
  have hcopy:=copy_templates N C T raw blocks rt mt ri rm
  obtain ⟨n,hn,b,hb,hl,hv,hi,hm⟩:=GridProjectedRow.encoded N C T hN hC raw blocks hraw hne hblocks hbne hmarks he
  obtain ⟨n',hn',hclean⟩:=GridProjectedClean.actual_run c b n (inputBound N C T raw blocks) hb hl hv (initial_bound N C T raw blocks)
  rw [hi,hm] at hclean
  have hr:Related projectLayout Phase.project (fun _=>.archiveI) (GridProjectedClean.input c)
      (cfg (some projectStart) none (withProject s c.stk)):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change ((withProject s c.stk) (.project k)).map id=_;rw [List.map_id];rfl
  obtain ⟨s0,h0,hp,hf⟩:=halt_to_next projectLayout Phase.project (fun _=>.archiveI) GridProjectedClean.machine machine (fun _=>rfl) hclean hr
  have hs0:s0=withProject s (GridProjectedClean.result I M):=by
    funext k;cases k with
    | project j=>
      have h:=congrFun hp j;change (s0 (.project j)).map id=_ at h;rw [List.map_id] at h;exact h
    | chunk side j=>rw [hf _ (by intro k;cases k <;> simp [projectLayout])];rfl
    | template j=>rw [hf _ (by intro k;cases k <;> simp [projectLayout])];rfl
    | work | revI | revM=>rw [hf _ (by intro k;cases k <;> simp [projectLayout])];rfl
  subst s0
  let sI:=withProject s (GridProjectedClean.result I M)
  have hI:=archiveI_run sI I rfl none
  let sM:=Function.update (Function.update sI (.project (.foldI .out)) []) .revI (I.reverse++sI .revI)
  have hM:=archiveM_run sM M rfl none
  let sF:=Function.update (Function.update sM (.project (.foldM .out)) []) .revM (M.reverse++sM .revM)
  have hfinal:sF=owners N C T rawWire.length markWire.length rt mt (I.reverse++ri) (M.reverse++rm):=by
    funext k
    cases k with
    | project j=>
      cases j with
      | trim j=>cases j <;> rename_i j <;> cases j <;> rfl
      | gate j | foldI j | foldM j=>cases j <;> rfl
    | chunk side j=>cases j <;> rfl
    | template j | work | revI | revM=>rfl
  have hlast:TM2.step machine (cfg (some .done) none sF)=some (cfg none none sF):=rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hload hcopy) h0) hI) hM) (ticks_one hlast)
  rw [hfinal] at ht
  refine ⟨_,?_,ht⟩
  have hiLen:I.length=N:=by
    apply GridProjectionMeaning.finalSeen_length
    · simp [GridFoldOr.tokens]
    · intro r hr;obtain ⟨xs,hxs,rfl⟩:=List.mem_map.mp hr;simpa using hblocks xs hxs
  have hmLen:M.length=N*C:=by
    apply GridProjectionMeaning.finalSeen_length
    · simp [GridFoldOr.tokens]
    · intro r hr;obtain ⟨xs,hxs,rfl⟩:=List.mem_map.mp hr
      rw [GridProjectedRow.masked_length C xs (hmarks xs hxs),hblocks xs hxs]
  rw [hiLen,hmLen]
  have hn0:n'≤p+Fintype.card GridProjectedRow.Bank*(inputBound N C T raw blocks+5*p+1)+2:=by
    apply hn'.trans
    gcongr
  unfold stagePrice
  dsimp [p,rawWire,markWire] at hn0 ⊢
  omega
end SharpSparseBases.Algorithm.Binary.GridProjectedStage

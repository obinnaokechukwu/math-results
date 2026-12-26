module
public import SharpSparseBases.AlgorithmMachineTwoOriginalData
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoDirectSeed
open Turing ConditionalTM2 StackLinker CountedStackCompiler
inductive Bank | N | C | x | current | best | fuel | width | col | row | idx | work | saved | valid
deriving DecidableEq,Fintype
inductive Phase | copy (i:Fin 14) (q:CompactCopy.Phase) | set (q:MaskRankSet.Phase) | seed | done
deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def src (i:Fin 14):Bank:=if i.val=4 ∨ i.val=9 ∨ i.val=10 then .C else if i.val=13 then .x else .N
def dst (i:Fin 14):Bank:=if i.val<2 then .current else if i.val<4 then .best else if i.val=4 then .fuel
  else if i.val<11 then .width else if i.val=11 then .col else if i.val=12 then .row else .idx
def copySlot (i:Fin 14):CompactCopy.Bank→Bank | .source=>src i | .work=>.work | .out=>dst i
def copyLayout (i:Fin 14):Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot i,by fin_cases i <;> intro j k h <;> cases j <;> cases k <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def setSlot:MaskRankSet.Bank→Bank | .index=>.idx | .mask=>.row | .saved=>.saved
def setLayout:Layout MaskRankSet.Alphabet Alphabet:=⟨⟨setSlot,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def after (i:Fin 14):Phase:=if h:i.val+1<14 then .copy ⟨i.val+1,h⟩ .take else .set .index
def machine:Phase→Stmt
 | .copy i q=>relocate (copyLayout i) (.copy i) (fun _=>after i) (CompactCopy.machine q)
 | .set q=>relocate setLayout .set (fun _=>.seed) (MaskRankSet.machine q)
 | .seed=>.push .width (fun _=>false) (.push .width (fun _=>false) (.push .width (fun _=>false)
    (.push .width (fun _=>false) (.push .width (fun _=>false) (.push .valid (fun _=>false) (.goto fun _=>.done))))))
 | .done=>.halt
def initial (N C x:ℕ):Bank→List Bool
 | .N=>List.replicate N false | .C=>List.replicate C false | .x=>List.replicate x false | _=>[]
def input (N C x:ℕ):Cfg:=⟨some (.copy 0 .take),none,initial N C x⟩
def finalWords (N C x:ℕ):Bank→List Bool
 | .N=>List.replicate N false | .C=>List.replicate C false | .x=>List.replicate x false
 | .current | .best=>List.replicate (2*N) false | .fuel=>List.replicate C false
 | .width=>List.replicate (2*(2*N+C+2)+1) false | .col=>List.replicate N false
 | .row=>(List.replicate N false).set x true | .valid=>[false] | _=>[]
def output (N C x:ℕ):Cfg:=⟨none,none,finalWords N C x⟩
theorem calls (p:Phase):stackCalls (machine p)≤6:=by
  cases p with
  | copy i q=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls q).trans (by decide)
  | set q=>rw [machine,relocate_calls];exact (MaskRankSet.stack_calls q).trans (by decide)
  | seed | done=>simp [machine,stackCalls]
def updated (s:Bank→List Bool) (i:Fin 14):Bank→List Bool:=Function.update s (dst i) (s (src i)++s (dst i))
theorem src_ne_dst (i:Fin 14):src i≠dst i:=by fin_cases i <;> decide
theorem src_ne_work (i:Fin 14):src i≠.work:=by fin_cases i <;> decide
theorem dst_ne_work (i:Fin 14):dst i≠.work:=by fin_cases i <;> decide
theorem copy_run (i:Fin 14) (s:Bank→List Bool) (hw:s .work=[]):
    Ticks (TM2.step machine) (2*(s (src i)).length+3)
      ⟨some (.copy i .take),none,s⟩ ⟨some (after i),none,updated s i⟩:=by
  have h:=CompactCopy.encoded_copy (s (src i)) (s (dst i)) none
  have hrel:Related (copyLayout i) (Phase.copy i) (fun _=>after i)
      (CompactCopy.cfg .take none (s (src i)) [] (s (dst i))) ⟨some (.copy i .take),none,s⟩:=by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (s (copySlot i k)).map id=_
    rw [List.map_id]
    cases k <;> first | rfl | exact hw
  obtain ⟨z,hz,hp,hf⟩:=halt_to_next (copyLayout i) (Phase.copy i) (fun _=>after i) CompactCopy.machine machine (fun _=>rfl) h hrel
  have he:z=updated s i:=by
    funext k
    by_cases hk:k=dst i
    · subst k
      have hh:=congrFun hp .out;change (z (dst i)).map id=_ at hh
      simpa [updated,CompactCopy.owners] using hh
    · rw [show updated s i k=s k by simp [updated,hk]]
      by_cases hs:k=src i
      · subst k
        have hh:=congrFun hp .source;change (z (src i)).map id=_ at hh
        simpa [CompactCopy.owners] using hh
      · by_cases hW:k=.work
        · subst k
          have hh:=congrFun hp .work;change (z .work).map id=[] at hh
          simpa [hw] using hh
        · exact hf k (by intro j;cases j <;> first | exact hk | exact hs | exact hW)
  rw [he] at hz;exact hz
def state (N C x:ℕ) :ℕ→Bank→List Bool
 | 0=>initial N C x
 | i+1=>if h:i<14 then updated (state N C x i) ⟨i,h⟩ else state N C x i
theorem state_step (N C x:ℕ) (i:Fin 14):state N C x (i.val+1)=updated (state N C x i.val) i:=by simp [state,i.isLt]
theorem dst_ne_N (i:Fin 14):Bank.N≠dst i:=by fin_cases i <;> decide
theorem dst_ne_C (i:Fin 14):Bank.C≠dst i:=by fin_cases i <;> decide
theorem dst_ne_x (i:Fin 14):Bank.x≠dst i:=by fin_cases i <;> decide
theorem src_state (N C x:ℕ) (i:ℕ):
    state N C x i .N=List.replicate N false ∧ state N C x i .C=List.replicate C false ∧
    state N C x i .x=List.replicate x false ∧ state N C x i .work=[]:=by
  induction i with
  | zero=>exact ⟨rfl,rfl,rfl,rfl⟩
  | succ i ih=>
    simp only [state]
    split
    · rename_i hi
      have eN:=dst_ne_N ⟨i,hi⟩
      have eC:=dst_ne_C ⟨i,hi⟩
      have ex:=dst_ne_x ⟨i,hi⟩
      have ew:Bank.work≠dst ⟨i,hi⟩:=(dst_ne_work _).symm
      simpa [updated,eN,eC,ex,ew] using ih
    · exact ih
theorem state_src_bound (N C x:ℕ) (i:Fin 14):
    (state N C x i.val (src i)).length≤N+C+x:=by
  obtain ⟨hN,hC,hx,_⟩:=src_state N C x i.val
  unfold src
  split
  · rw [hC,List.length_replicate];omega
  · split
    · rw [hx,List.length_replicate];omega
    · rw [hN,List.length_replicate];omega
theorem all_copies (N C x:ℕ) (i:Fin 14):
    ∃ t≤(14-i.val)*(2*(N+C+x)+3),
    Ticks (TM2.step machine) t ⟨some (.copy i .take),none,state N C x i.val⟩
      ⟨some (.set .index),none,state N C x 14⟩:=by
  have h:=copy_run i (state N C x i.val) (src_state N C x i.val).2.2.2
  rw [←state_step] at h
  by_cases hi:i.val+1<14
  · have he:after i=.copy ⟨i.val+1,hi⟩ .take:=by simp [after,hi]
    rw [he] at h
    obtain ⟨n,hn,hnext⟩:=all_copies N C x ⟨i.val+1,hi⟩
    refine ⟨_,?_,ticks_join h hnext⟩
    have hb:=state_src_bound N C x i
    change n≤(14-(i.val+1))*(2*(N+C+x)+3) at hn
    rw [show 14-i.val=(14-(i.val+1))+1 by omega,Nat.add_mul,Nat.one_mul]
    omega
  · have he:after i=.set .index:=by simp [after,hi]
    have hv:i.val+1=14:=by omega
    rw [he,hv] at h
    refine ⟨_,?_,h⟩
    have hb:=state_src_bound N C x i
    rw [show 14-i.val=1 by omega,Nat.one_mul]
    omega
termination_by 14-i.val
decreasing_by omega
def beforeSet (N C x:ℕ):Bank→List Bool
 | .N=>List.replicate N false | .C=>List.replicate C false | .x=>List.replicate x false
 | .current | .best=>List.replicate (2*N) false | .fuel=>List.replicate C false
 | .width=>List.replicate (4*N+2*C) false | .col | .row=>List.replicate N false
 | .idx=>List.replicate x false | _=>[]
set_option linter.unusedSimpArgs false in
theorem state14 (N C x:ℕ):state N C x 14=beforeSet N C x:=by
  funext k;cases k <;> simp [state,updated,src,dst,initial,beforeSet,Function.update,←List.replicate_add] <;> omega
def afterSet (N C x:ℕ):Bank→List Bool:=Function.update (Function.update (beforeSet N C x) .idx []) .row ((List.replicate N false).set x true)
theorem set_run (N C x:ℕ) (hx:x<N):
    Ticks (TM2.step machine) (3*x+4) ⟨some (.set .index),none,beforeSet N C x⟩
      ⟨some .seed,none,afterSet N C x⟩:=by
  have h:=MaskRankSet.encoded (List.replicate N false) x (by simpa using hx) none
  have hr:Related setLayout Phase.set (fun _=>.seed) (MaskRankSet.cfg (some .index) none (List.replicate x false) (List.replicate N false) [])
      (⟨some (.set .index),none,beforeSet N C x⟩:Cfg):=by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,setLayout,setSlot,MaskRankSet.cfg,MaskRankSet.owners,beforeSet]
  obtain ⟨s,hS,hP,hF⟩:=halt_to_next setLayout Phase.set (fun _=>.seed) MaskRankSet.machine machine (fun _=>rfl) h hr
  have hs:s=afterSet N C x:=by
    funext k
    cases k with
    | idx=>have H:=congrFun hP .index;change (s .idx).map id=[] at H;simpa [afterSet,Function.update] using H
    | row=>have H:=congrFun hP .mask;change (s .row).map id=(List.replicate N false).set x true at H;simpa [afterSet,Function.update] using H
    | saved=>have H:=congrFun hP .saved;change (s .saved).map id=[] at H;simpa [afterSet,Function.update,beforeSet] using H
    | _=>rw [hF _ (by intro j;cases j <;> simp [setLayout,setSlot])];rfl
  rwa [hs] at hS
set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
theorem seed_run (N C x:ℕ):
    Ticks (TM2.step machine) 2 ⟨some .seed,none,afterSet N C x⟩ (output N C x):=by
  have h:TM2.step machine ⟨some .seed,none,afterSet N C x⟩=
      some ⟨some .done,none,finalWords N C x⟩:=by
    simp [machine,TM2.step,TM2.stepAux]
    funext k
    cases k <;> simp [afterSet,beforeSet,finalWords,Function.update,←List.replicate_succ] <;> omega
  exact ticks_join (ticks_one h) (ticks_one rfl)
def price (N C x:ℕ):ℕ:=14*(2*(N+C+x)+3)+3*x+6
theorem encoded (N C x:ℕ) (hx:x<N):
    ∃ n≤price N C x,Ticks (TM2.step machine) n (input N C x) (output N C x):=by
  obtain ⟨n,hn,h⟩:=all_copies N C x 0
  rw [state14] at h
  have h2:=set_run N C x hx
  have h3:=seed_run N C x
  refine ⟨n+(3*x+4)+2,?_,ticks_join (ticks_join h h2) h3⟩
  unfold price
  simp only [Fin.val_zero,Nat.sub_zero] at hn
  omega
end SharpSparseBases.Algorithm.Binary.TwoDirectSeed

module
public import SharpSparseBases.AlgorithmMachineTwoOriginalSetupTape
public import SharpSparseBases.AlgorithmMachineAuxiliaryCostWire

/-! Actual feedback unit weights and denominator from the retained raw width.
The input supplies no numeric values except the two unary dimensions. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoFeedbackStatic
open Turing StackLinker ConditionalTM2 CountedStackCompiler
inductive Bank | N | width | saved | count | zeroNum | zeroCount | D | unit | weights | temp (k:RepeatWeightField.Bank)
deriving DecidableEq,Fintype
inductive Phase | template (i:Fin 6) (q:TwoTemplateBits.Phase) | emit (q:RepeatWeightField.Phase) | done
deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def src (i:Fin 6):Bank:=if i.val<2 then .N else .width
def dst (i:Fin 6):Bank:=if i.val<2 then .count else if i.val=2 then .zeroNum else if i.val=3 then .zeroCount else if i.val=4 then .D else .unit
def mode (i:Fin 6):TwoTemplateBits.Mode:=if i.val<2 then .ones else if i.val<4 then .zeros else if i.val=4 then .unitRev else .unit
def slot (i:Fin 6):TwoTemplateBits.Bank→Bank | .source=>src i | .saved=>.saved | .out=>dst i
def layout (i:Fin 6):Layout TwoTemplateBits.Alphabet Alphabet:=⟨⟨slot i,by fin_cases i <;> intro j k h <;> cases j <;> cases k <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def emitSlot:RepeatWeightField.Bank→Bank | .count=>.count | .word=>.unit | .out=>.weights | k=>.temp k
def emitBack:Bank→RepeatWeightField.Bank | .count=>.count | .unit=>.word | .weights=>.out | .temp k=>k | _=>.count
theorem emit_left:Function.LeftInverse emitBack emitSlot:=by intro k;cases k <;> rfl
def emitLayout:Layout RepeatWeightField.Alphabet Alphabet:=⟨⟨emitSlot,emit_left.injective⟩,fun _=>Equiv.refl Bool⟩
def after (i:Fin 6):Phase:=if h:i.val+1<6 then .template ⟨i.val+1,h⟩ .init else .emit .next
def machine:Phase→Stmt
 | .template i q=>relocate (layout i) (.template i) (fun _=>after i) (TwoTemplateBits.machine (mode i) q)
 | .emit q=>relocate emitLayout .emit (fun _=>.done) (RepeatWeightField.machine q)
 | .done=>.halt
def initial (N w:ℕ):Bank→List Bool
 | .N=>List.replicate N false | .width=>List.replicate w false | _=>[]
def input (N w:ℕ):Cfg:=⟨some (.template 0 .init),none,initial N w⟩
def value (N w:ℕ) (i:Fin 6):List Bool:=if i.val<2 then List.replicate N true else if i.val<4 then List.replicate w false else if i.val=4 then (bits w 1).reverse else bits w 1
def state (N w:ℕ):ℕ→Bank→List Bool
 | 0=>initial N w
 | n+1=>if h:n<6 then Function.update (state N w n) (dst ⟨n,h⟩) (value N w ⟨n,h⟩++state N w n (dst ⟨n,h⟩)) else state N w n
def beforeEmit (N w:ℕ):Bank→List Bool
 | .N=>List.replicate N false | .width=>List.replicate w false | .count=>List.replicate (2*N) true
 | .zeroNum | .zeroCount=>bits w 0 | .D=>(bits w 1).reverse | .unit=>bits w 1 | _=>[]
def finalWords (N w:ℕ):Bank→List Bool:=Function.update (beforeEmit N w) .weights (WeightScan.rawWeights w (List.replicate (2*N) 1))
def output (N w:ℕ):Cfg:=⟨none,none,finalWords N w⟩
theorem stage {K Λ:Type} [DecidableEq K]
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
theorem state_step (N w:ℕ) (i:Fin 6):state N w (i.val+1)=Function.update (state N w i.val) (dst i) (value N w i++state N w i.val (dst i)):=by simp [state,i.isLt]
theorem src_ne_dst (i:Fin 6):src i≠dst i:=by fin_cases i <;> decide
theorem src_ne_saved (i:Fin 6):src i≠.saved:=by fin_cases i <;> decide
theorem dst_ne_saved (i:Fin 6):dst i≠.saved:=by fin_cases i <;> decide
theorem state_frame (N w n:ℕ):state N w n .N=List.replicate N false ∧ state N w n .width=List.replicate w false ∧ state N w n .saved=[]:=by
  induction n with
  | zero=>exact ⟨rfl,rfl,rfl⟩
  | succ n ih=>
    simp only [state]
    split
    · rename_i h
      have h1:Bank.N≠dst ⟨n,h⟩:=by generalize (⟨n,h⟩:Fin 6)=i;fin_cases i <;> decide
      have h2:Bank.width≠dst ⟨n,h⟩:=by generalize (⟨n,h⟩:Fin 6)=i;fin_cases i <;> decide
      simpa [Function.update,h1,h2,(dst_ne_saved ⟨n,h⟩).symm] using ih
    · exact ih
theorem src_value (N w:ℕ) (i:Fin 6):state N w i.val (src i)=List.replicate (if i.val<2 then N else w) false:=by
  unfold src
  split <;> simp_all [(state_frame N w i.val).1,(state_frame N w i.val).2.1]
set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
theorem state6 (N w:ℕ):state N w 6=beforeEmit N w:=by
  funext k;cases k <;> simp [state,dst,value,initial,beforeEmit,Function.update,RawSeedWords.zero_bits,←List.replicate_add]; omega
theorem template_run (N w:ℕ) (hw:0<w) (i:Fin 6):
    ∃ t≤2*(N+w)+6,Ticks (TM2.step machine) t ⟨some (.template i .init),none,state N w i.val⟩
      ⟨some (after i),none,state N w (i.val+1)⟩:=by
  let s:=state N w i.val
  let srcw:=s (src i)
  let out:=s (dst i)
  have hs:srcw=List.replicate (if i.val<2 then N else w) false:=src_value N w i
  have hsave:s .saved=[]:=(state_frame N w i.val).2.2
  have hchild:∃ t≤2*(N+w)+6,Ticks (TM2.step (TwoTemplateBits.machine (mode i))) t
      (TwoTemplateBits.cfg (some .init) none srcw [] out)
      (TwoTemplateBits.cfg none none srcw [] (value N w i++out)):=by
    fin_cases i
    all_goals simp [mode,value] at hs ⊢
    case «0» | «1» =>
      refine ⟨2*srcw.length+5,?_,?_⟩
      · rw [hs,List.length_replicate];omega
      · simpa [hs] using TwoTemplateBits.repeat_run .ones (Or.inr rfl) srcw out none
    case «2» | «3» =>
      refine ⟨2*srcw.length+5,?_,?_⟩
      · rw [hs,List.length_replicate];omega
      · simpa [hs] using TwoTemplateBits.repeat_run .zeros (Or.inl rfl) srcw out none
    case «4» =>
      obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
      rw [hs,List.replicate_succ]
      refine ⟨2*v+6,by omega,?_⟩
      simpa [RawSeedWords.one_bits,List.reverse_cons] using TwoTemplateBits.unit_run .unitRev (Or.inr rfl) false (List.replicate v false) out none
    case «5» =>
      obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hw)
      rw [hs,List.replicate_succ]
      refine ⟨2*v+6,by omega,?_⟩
      simpa [RawSeedWords.one_bits] using TwoTemplateBits.unit_run .unit (Or.inl rfl) false (List.replicate v false) out none
  obtain ⟨t,ht,h⟩:=hchild
  refine ⟨t,ht,?_⟩
  apply stage (layout i) (Phase.template i) (after i) (TwoTemplateBits.machine (mode i)) (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,layout,slot,TwoTemplateBits.cfg,TwoTemplateBits.owners,srcw,out,hsave,s]
  · rw [state_step]
    funext k;cases k <;> simp [project,layout,slot,TwoTemplateBits.owners,srcw,out,Function.update,src_ne_dst,(dst_ne_saved i).symm,hsave,s]
  · intro j hj
    rw [state_step]
    exact Function.update_of_ne (hj .out) ..
theorem templates (N w:ℕ) (hw:0<w) (i:Fin 6):
    ∃ t≤(6-i.val)*(2*(N+w)+6),
    Ticks (TM2.step machine) t ⟨some (.template i .init),none,state N w i.val⟩
      ⟨some (.emit .next),none,beforeEmit N w⟩:=by
  obtain ⟨t,ht,h⟩:=template_run N w hw i
  by_cases hi:i.val+1<6
  · have he:after i=.template ⟨i.val+1,hi⟩ .init:=by simp [after,hi]
    rw [he] at h
    obtain ⟨n,hn,hnext⟩:=templates N w hw ⟨i.val+1,hi⟩
    refine ⟨t+n,?_,ticks_join h hnext⟩
    change n≤(6-(i.val+1))*(2*(N+w)+6) at hn
    rw [show 6-i.val=(6-(i.val+1))+1 by omega,Nat.add_mul,Nat.one_mul]
    omega
  · have he:after i=.emit .next:=by simp [after,hi]
    rw [he,show i.val+1=6 by omega,state6] at h
    refine ⟨t,?_,h⟩
    rw [show 6-i.val=1 by omega,Nat.one_mul];exact ht
termination_by 6-i.val
decreasing_by omega
theorem repeat_exact (N w:ℕ):
    RepeatWeightField.repeated (2*N) (bits w 1)=WeightScan.rawWeights w (List.replicate (2*N) 1):=by
  simp [RepeatWeightField.repeated,WeightScan.rawWeights,List.flatMap_replicate]
theorem emit_run (N w:ℕ):
    Ticks (TM2.step machine) (RepeatWeightField.price (2*N) w)
      ⟨some (.emit .next),none,beforeEmit N w⟩ ⟨some .done,none,finalWords N w⟩:=by
  have h:=RepeatWeightField.encoded (2*N) (bits w 1) []
  rw [bits_length] at h
  simp only [List.append_nil,repeat_exact] at h
  apply stage emitLayout Phase.emit .done RepeatWeightField.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,emitLayout,emitSlot,RepeatWeightField.clean,RepeatWeightField.cfg,RepeatWeightField.owners,beforeEmit]
  · funext k;cases k <;> simp [project,emitLayout,emitSlot,RepeatWeightField.owners,beforeEmit,finalWords,Function.update]
  · intro j hj
    exact Function.update_of_ne (hj .out) ..
def price (N w:ℕ):ℕ:=6*(2*(N+w)+6)+RepeatWeightField.price (2*N) w+1
theorem encoded (N w:ℕ) (hw:0<w):
    ∃ t≤price N w,Ticks (TM2.step machine) t (input N w) (output N w):=by
  obtain ⟨t,ht,h⟩:=templates N w hw 0
  have h2:=emit_run N w
  have h3:TM2.step machine ⟨some .done,none,finalWords N w⟩=some (output N w):=rfl
  refine ⟨_,?_,ticks_join (ticks_join h h2) (ticks_one h3)⟩
  dsimp [price] at *;omega
def staticView (s:Bank→List Bool) (req residual:List Bool):TrialEvaluate.Field→List Bool
 | .incidence=>req | .residual=>residual | .D=>s .D | .weights=>s .weights | .zeroNum=>s .zeroNum | .zeroCount=>s .zeroCount
theorem static_exact (N w:ℕ) (req:List Recount.Request) (residual:List Bool):
    staticView (output N w).stk (Recount.recountWire req) residual =
      TrialEvaluate.staticWords w 1 (List.replicate (2*N) 1) req residual:=by
  funext k;cases k <;> rfl
theorem calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | template i q=>rw [machine,relocate_calls];exact TwoTemplateBits.stack_calls _ _
  | emit q=>rw [machine,relocate_calls];exact RepeatWeightField.stack_calls _
  | done=>decide
noncomputable section
open Turing.TM2to1
open CountedTapeShuttle (TapeCfg)
instance :Inhabited Phase:=⟨.done⟩
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def tapeClock (L T:ℕ):ℕ:=T*(1+3*(2*(L+3*T)+3))
theorem ordinary_run (x y:Cfg) (n L T:ℕ) (h:Ticks (TM2.step machine) n x y) (hn:n≤T) (hL:Bounded x.stk L):
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock L T,TrCfg y z ∧
      Ticks (TM1.step (tr machine)) t (packedTape L x) z:=by
  obtain ⟨z,t,ht,hcfg,htrace⟩:=translate_run machine h (packedTape_related _ _ hL) _ 3 hL calls
  refine ⟨z,t,ht.trans ?_,hcfg,htrace⟩
  unfold tapeClock
  exact Nat.mul_le_mul hn (by omega)
theorem input_bound (N w P:ℕ) (hN:N≤P) (hw:w≤P):Bounded (input N w).stk P:=by
  intro k;cases k <;> simp [input,initial] <;> assumption
theorem price_bound (N w P:ℕ) (hN:N≤P) (hw:w≤P):price N w≤price P P:=by
  unfold price RepeatWeightField.price
  gcongr
theorem encoded_one_tape (N w P:ℕ) (hw:0<w) (hN:N≤P) (hW:w≤P):
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeClock P (price P P),TrCfg (output N w) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape P (input N w)) z:=by
  obtain ⟨n,hn,h⟩:=encoded N w hw
  exact ordinary_run _ _ n _ _ h (hn.trans (price_bound N w P hN hW)) (input_bound N w P hN hW)
end
end SharpSparseBases.Algorithm.Binary.TwoFeedbackStatic

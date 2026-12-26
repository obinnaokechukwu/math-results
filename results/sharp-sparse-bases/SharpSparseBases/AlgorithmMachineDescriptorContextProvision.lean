module
public import SharpSparseBases.AlgorithmMachineDescriptorArithmeticCircuit
public import SharpSparseBases.AlgorithmMachineShapeEmit
public import SharpSparseBases.AlgorithmMachineUnaryBinary
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorContextProvision
open Turing StackLinker CountedStackCompiler ConditionalTM2
inductive Work | context (i:Fin 20) | dim (i:Fin 4) | pairCap | pairQuery
  | binary (u:ShapeEmit.Kind) | count (k:Bool) | convertWork | temp (b:ShapeEmit.Bank)
deriving DecidableEq,Repr,Fintype
abbrev Bank:=FiniteFanout.Bank Work 38
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Reg:=Option Bool
inductive Phase | copy (p:FiniteFanout.Phase 22) | index | convert (k:Bool) (p:UnaryBinary.Phase)
  | shape (paired:Bool) (p:ShapeEmit.Phase) | done
deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg

def slots:Fin 22→Work:=![.context 1,.context 2,.context 3,.context 11,.context 12,.context 13,.context 14,.context 15,.context 16,.context 17,.context 19,
  .dim 0,.dim 1,.dim 2,.dim 3,.pairCap,.pairQuery,.binary .zero,.binary .one,.binary .k,.count false,.count true]
def route:Fin 22→Fin 38:=![3,2,1,35,13,7,7,8,7,33,37,0,1,2,3,7,7,35,35,35,7,5]
theorem slots_inj:Function.Injective slots:=by decide

def kind (k:Bool):ShapeEmit.Kind:=if k then .k else .one
def unaryPool:ShapeEmit.Kind→Fin 38 | .zero=>6 | .one=>7 | .k=>5
def convSlot (k:Bool):UnaryBinary.Bank→Bank
 | .count=>.child (.count k) | .word=>.child (.binary (kind k)) | .work=>.child .convertWork
def convLayout (k:Bool):Layout UnaryBinary.Alphabet Alphabet:=⟨⟨convSlot k,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def shapeSlot (paired:Bool):ShapeEmit.Bank→Bank
 | .unary u=>.source (unaryPool u)
 | .binary u=>.child (.binary u)
 | .caps=>.child (if paired then .pairCap else .context 14)
 | .degree=>.child (if paired then .pairQuery else .context 16)
 | b=>.child (.temp b)
theorem shape_slot_inj (paired:Bool):Function.Injective (shapeSlot paired):=by
  cases paired <;> decide
def shapeLayout (paired:Bool):Layout ShapeEmit.Alphabet Alphabet:=⟨⟨shapeSlot paired,shape_slot_inj paired⟩,fun _=>Equiv.refl Bool⟩
def copyLayout:Layout (@FiniteFanout.Alphabet Work 38) Alphabet:=⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def nextConvert (k:Bool):Phase:=if k then .shape false (ShapeEmit.start false) else .convert true .next
def nextShape (paired:Bool):Phase:=if paired then .done else .shape true (ShapeEmit.start true)
def machine:Phase→Stmt
 | .copy p=>relocate copyLayout Phase.copy (fun _=>.index) (FiniteFanout.machine slots slots_inj route p)
 | .index=>.pop (.child (.context 19)) (fun _ _=>none) (.goto fun _=>.convert false .next)
 | .convert k p=>relocate (convLayout k) (.convert k) (fun _=>nextConvert k) (UnaryBinary.machine p)
 | .shape paired p=>relocate (shapeLayout paired) (.shape paired) (fun _=>nextShape paired) (ShapeEmit.machine (ShapeEmit.next paired) p)
 | .done=>.halt

def vk (v:Fin 38→ℕ):ℕ:=v 5
def vb (v:Fin 38→ℕ):ℕ:=v 35
def tok (n:ℕ):List Bool:=List.replicate n false
def pool (v:Fin 38→ℕ):Fin 38→List Bool:=fun i=>tok (v i)
def copied (v:Fin 38→ℕ):Work→List Bool
 | .context i=>if i=1 then tok (v 3) else if i=2 then tok (v 2) else if i=3 then tok (v 1)
    else if i=11 then tok (v 35) else if i=12 then tok (v 13) else if i=13 ∨ i=14 ∨ i=16 then tok (v 7)
    else if i=15 then tok (v 8) else if i=17 then tok (v 33) else if i=19 then tok (v 37) else []
 | .dim i=>tok (v ⟨i.val,by omega⟩)
 | .pairCap | .pairQuery=>tok (v 7)
 | .binary _=>tok (v 35)
 | .count k=>tok (v (if k then 5 else 7))
 | _=>[]
def store (v:Fin 38→ℕ) (s:Work→List Bool):Bank→List Bool:=FiniteFanout.owners s (pool v)
def cfg (p:Option Phase) (v:Fin 38→ℕ) (s:Work→List Bool):Cfg:=⟨p,none,store v s⟩
def start:Phase:=.copy (.run (LocalRouteCopy.firstPhase 22))

theorem copy_exact (v:Fin 38→ℕ):
    Ticks (TM2.step machine) (LocalRouteCopy.priceFrom route 0 (pool v)+1)
      (cfg (some start) v (fun _=>[])) (cfg (some .index) v (copied v)):=by
  obtain ⟨z,h,hl,hv,hD,hF,hS,hW⟩:=FiniteFanout.encoded_active slots slots_inj route (fun _=>[]) (pool v) (by decide) (fun _=>rfl)
  have he:z.stk=store v (copied v):=by
    funext k
    cases k with
    | source i=>exact hS i
    | work=>exact hW
    | child b=>
      have hd (i:Fin 22):z.stk (.child (slots i))=copied v (slots i):=by
        rw [hD]
        fin_cases i <;> rfl
      by_cases hh:∃i,b=slots i
      · obtain ⟨i,rfl⟩:=hh;exact hd i
      · have hno:∀i,b≠slots i:=by simpa using hh
        rw [hF b hno]
        cases b with
        | context i=>fin_cases i <;> first | rfl | exact False.elim (hh ⟨0,rfl⟩) | exact False.elim (hh ⟨1,rfl⟩) | exact False.elim (hh ⟨2,rfl⟩) | exact False.elim (hh ⟨3,rfl⟩) | exact False.elim (hh ⟨4,rfl⟩) | exact False.elim (hh ⟨5,rfl⟩) | exact False.elim (hh ⟨6,rfl⟩) | exact False.elim (hh ⟨7,rfl⟩) | exact False.elim (hh ⟨8,rfl⟩) | exact False.elim (hh ⟨9,rfl⟩) | exact False.elim (hh ⟨10,rfl⟩) 
        | dim i=>exact False.elim (hh ⟨⟨11+i.val,by omega⟩,by fin_cases i <;> rfl⟩)
        | pairCap=>exact False.elim (hh ⟨15,rfl⟩)
        | pairQuery=>exact False.elim (hh ⟨16,rfl⟩)
        | binary u=>cases u with
          | zero=>exact False.elim (hh ⟨17,rfl⟩)
          | one=>exact False.elim (hh ⟨18,rfl⟩)
          | k=>exact False.elim (hh ⟨19,rfl⟩)
        | count k=>cases k with
          | false=>exact False.elim (hh ⟨20,rfl⟩)
          | true=>exact False.elim (hh ⟨21,rfl⟩)
        | _=>rfl
  have hz:z=⟨some .done,none,store v (copied v)⟩:=by cases z;simp_all
  rw [hz] at h
  have hhalt:TM2.step (FiniteFanout.machine slots slots_inj route) ⟨some .done,none,store v (copied v)⟩=
      some ⟨none,none,store v (copied v)⟩:=rfl
  obtain ⟨s,hs,hP,_⟩:=halt_to_next copyLayout Phase.copy (fun _=>.index)
    (FiniteFanout.machine slots slots_inj route) machine (fun _=>rfl) (ticks_join h (ticks_one hhalt))
    (b:=cfg (some start) v (fun _=>[])) (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;simp [cfg,store,FiniteFanout.cfg,copyLayout])
  have he':s=store v (copied v):=by funext k;have e:=congrFun hP k;change (s k).map id=_ at e;simpa using e
  rw [he'] at hs;exact hs

def popped (v:Fin 38→ℕ):Work→List Bool:=Function.update (copied v) (.context 19) (tok (v 37-1))
theorem index_exact (v:Fin 38→ℕ) (h:0<v 37):
    Ticks (TM2.step machine) 1 (cfg (some .index) v (copied v)) (cfg (some (.convert false .next)) v (popped v)):=by
  apply ticks_one
  have hv:tok (v 37)=false::tok (v 37-1):=by unfold tok;rw [←List.replicate_succ,show v 37-1+1=v 37 by omega]
  simp only [TM2.step,TM2.stepAux,machine,cfg,store,FiniteFanout.owners,copied,hv]
  congr 1
  congr 1
  funext k;cases k with
  | child k=>by_cases e:k=.context 19 <;> simp [Function.update,popped,e,FiniteFanout.owners,copied,hv]
  | source i=>rfl
  | work=>rfl
def convOut (k:Bool) (s:Work→List Bool) (w n:ℕ):Work→List Bool:=
  Function.update (Function.update s (.count k) []) (.binary (kind k)) (bits w n)
theorem conv_exact (v:Fin 38→ℕ) (s:Work→List Bool) (k:Bool) (w n:ℕ)
    (hc:s (.count k)=tok n) (hw:s (.binary (kind k))=bits w 0) (hs:s .convertWork=[]) (hf:n<2^w):
    Ticks (TM2.step machine) (n*(2*w+3)+2)
      (cfg (some (.convert k .next)) v s) (cfg (some (nextConvert k)) v (convOut k s w n)):=by
  have h:=UnaryBinary.convert_run w 0 (tok n) none (by simpa [tok] using hf)
  simp only [tok,List.length_replicate,Nat.zero_add] at h
  obtain ⟨z,hz,hp,hF⟩:=halt_to_next (convLayout k) (.convert k) (fun _=>nextConvert k) UnaryBinary.machine machine (fun _=>rfl) h
    (b:=cfg (some (.convert k .next)) v s) (by refine ⟨rfl,rfl,?_⟩;funext q;cases q <;> simp [project,convLayout,convSlot,cfg,store,FiniteFanout.owners,UnaryBinary.cfg,UnaryBinary.owners,hc,hw,hs,tok])
  have he:z=store v (convOut k s w n):=by
    funext b
    have eq (q:UnaryBinary.Bank):z (convSlot k q)=UnaryBinary.owners [] (bits w n) [] q:=by
      have hh:=congrFun hp q;change (z (convSlot k q)).map id=_ at hh;simpa using hh
    cases b with
    | source i=>exact hF _ (by intro q;cases q <;> simp [convLayout,convSlot])
    | work=>exact hF _ (by intro q;cases q <;> simp [convLayout,convSlot])
    | child b=>
      by_cases hcount:b=.count k
      · subst b;simpa [store,convOut,FiniteFanout.owners] using (show z (.child (.count k))=[] from eq .count)
      · by_cases hbin:b=.binary (kind k)
        · subst b;simpa [store,convOut,FiniteFanout.owners] using (show z (.child (.binary (kind k)))=bits w n from eq .word)
        · by_cases hwork:b=.convertWork
          · subst b;simpa [store,convOut,FiniteFanout.owners,hs] using (show z (.child .convertWork)=[] from eq .work)
          · rw [hF _ (by intro q;cases q <;> simp_all [convLayout,convSlot])]
            simp [cfg,store,FiniteFanout.owners,convOut,hcount,hbin]
  rw [he] at hz;exact hz

def capsSlot (paired:Bool):Work:=if paired then .pairCap else .context 14
def degreeSlot (paired:Bool):Work:=if paired then .pairQuery else .context 16
def shapeOut (paired:Bool) (s:Work→List Bool) (k w:ℕ):Work→List Bool:=
  Function.update (Function.update s (capsSlot paired) (OdometerInit.capsWire (DescriptorFields.shape paired k)))
    (degreeSlot paired) (AddressPair.degreeSingle w (DescriptorFields.shape paired k))
theorem shape_exact (v:Fin 38→ℕ) (s:Work→List Bool) (paired:Bool) (k w:ℕ)
    (hview:project (shapeLayout paired) (store v s)=ShapeEmit.owners k w [false] [false]):
    Ticks (TM2.step machine) (ShapeEmit.price paired k w+1)
      (cfg (some (.shape paired (ShapeEmit.start paired))) v s)
      (cfg (some (nextShape paired)) v (shapeOut paired s k w)):=by
  obtain ⟨z,hz,hp,hF⟩:=halt_to_next (shapeLayout paired) (.shape paired) (fun _=>nextShape paired)
    (ShapeEmit.machine (ShapeEmit.next paired)) machine (fun _=>rfl) (ShapeEmit.full_shape paired k w)
    (b:=cfg (some (.shape paired (ShapeEmit.start paired))) v s) (by exact ⟨rfl,rfl,hview⟩)
  have he:z=store v (shapeOut paired s k w):=by
    funext b
    have eq (q:ShapeEmit.Bank):z (shapeSlot paired q)=ShapeEmit.owners k w
        (OdometerInit.capsWire (DescriptorFields.shape paired k)) (AddressPair.degreeSingle w (DescriptorFields.shape paired k)) q:=by
      have hh:=congrFun hp q;change (z (shapeSlot paired q)).map id=_ at hh;simpa using hh
    have eq0 (q:ShapeEmit.Bank):(store v s) (shapeSlot paired q)=ShapeEmit.owners k w [false] [false] q:=by
      have hh:=congrFun hview q;change ((store v s) (shapeSlot paired q)).map id=_ at hh;simpa using hh
    by_cases hb:∃ q,b=shapeSlot paired q
    · obtain ⟨q,rfl⟩:=hb
      have hh:=eq0 q
      rw [eq]
      cases paired <;> cases q <;> first | rfl | (simpa [store,FiniteFanout.owners,shapeSlot,shapeOut,capsSlot,degreeSlot,ShapeEmit.owners] using hh.symm)
    · rw [hF _ (by simpa [shapeLayout] using hb)]
      cases b with
      | source i=>rfl
      | work=>rfl
      | child b=>
        have hcap:b≠capsSlot paired:=fun e=>hb ⟨.caps,by rw [e];rfl⟩
        have hdegree:b≠degreeSlot paired:=fun e=>hb ⟨.degree,by rw [e];rfl⟩
        simp [cfg,store,FiniteFanout.owners,shapeOut,hcap,hdegree]
  rw [he] at hz;exact hz
def converted (v:Fin 38→ℕ):Work→List Bool:=
  convOut true (convOut false (popped v) (vb v) 1) (vb v) (vk v)
def firstShape (v:Fin 38→ℕ):Work→List Bool:=shapeOut false (converted v) (vk v) (vb v)
def finalWords (v:Fin 38→ℕ):Work→List Bool:=shapeOut true (firstShape v) (vk v) (vb v)
def price (v:Fin 38→ℕ):ℕ:=LocalRouteCopy.priceFrom route 0 (pool v)+1+1+
  (1*(2*vb v+3)+2)+(vk v*(2*vb v+3)+2)+
  (ShapeEmit.price false (vk v) (vb v)+1)+(ShapeEmit.price true (vk v) (vb v)+1)+1

theorem shape_view_false (v:Fin 38→ℕ) (hzero:v 6=0) (hone:v 7=1):
    project (shapeLayout false) (store v (converted v))=ShapeEmit.owners (vk v) (vb v) [false] [false]:=by
  funext q;cases q with
  | unary u=>cases u <;> simp [project,shapeLayout,shapeSlot,unaryPool,store,FiniteFanout.owners,pool,tok,ShapeEmit.owners,ShapeEmit.number,hzero,hone,vk]
  | binary u=>cases u <;> simp [project,shapeLayout,shapeSlot,store,FiniteFanout.owners,converted,convOut,popped,copied,kind,ShapeEmit.owners,ShapeEmit.number,OnesWire.bits_zero_word,tok,vk,vb]
  | _=>simp [project,shapeLayout,shapeSlot,store,FiniteFanout.owners,converted,convOut,popped,copied,kind,ShapeEmit.owners,tok,hone]
theorem shape_view_true (v:Fin 38→ℕ) (hzero:v 6=0) (hone:v 7=1):
    project (shapeLayout true) (store v (firstShape v))=ShapeEmit.owners (vk v) (vb v) [false] [false]:=by
  funext q;cases q with
  | unary u=>cases u <;> simp [project,shapeLayout,shapeSlot,unaryPool,store,FiniteFanout.owners,pool,tok,ShapeEmit.owners,ShapeEmit.number,hzero,hone,vk]
  | binary u=>cases u <;> simp [project,shapeLayout,shapeSlot,store,FiniteFanout.owners,firstShape,shapeOut,capsSlot,degreeSlot,converted,convOut,popped,copied,kind,ShapeEmit.owners,ShapeEmit.number,OnesWire.bits_zero_word,tok,vk,vb]
  | _=>simp [project,shapeLayout,shapeSlot,store,FiniteFanout.owners,firstShape,shapeOut,capsSlot,degreeSlot,converted,convOut,popped,copied,kind,ShapeEmit.owners,tok,hone]

theorem encoded (v:Fin 38→ℕ) (hzero:v 6=0) (hone:v 7=1) (hidx:0<v 37) (h1:1<2^vb v) (hk:vk v<2^vb v):
    Ticks (TM2.step machine) (price v) (cfg (some start) v (fun _=>[])) (cfg none v (finalWords v)):=by
  have hcopy:=copy_exact v
  have hi:=index_exact v hidx
  have h1c:=conv_exact v (popped v) false (vb v) 1 (by simp [popped,copied,hone]) (by simp [popped,copied,kind,vb,OnesWire.bits_zero_word,tok]) (by simp [popped,copied]) h1
  have hkc:=conv_exact v (convOut false (popped v) (vb v) 1) true (vb v) (vk v)
    (by simp [convOut,popped,copied,vk]) (by simp [convOut,popped,copied,kind,vb,OnesWire.bits_zero_word,tok]) (by simp [convOut,popped,copied,kind]) hk
  have hshape:=shape_exact v (converted v) false (vk v) (vb v) (shape_view_false v hzero hone)
  have hshape':=shape_exact v (firstShape v) true (vk v) (vb v) (shape_view_true v hzero hone)
  have hstop:TM2.step machine (cfg (some .done) v (finalWords v))=some (cfg none v (finalWords v)):=rfl
  exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hcopy hi) h1c) hkc) hshape) hshape') (ticks_one hstop)

theorem source_run (R C N B g k:ℕ) (hR:0<R):
    let v:=DescriptorArithmeticCircuit.values R C N B g k
    Ticks (TM2.step machine) (price v) (cfg (some start) v (fun _=>[])) (cfg none v (finalWords v)):=by
  intro v
  rw [show v=DescriptorArithmeticCircuit.expected R C N B g k from DescriptorArithmeticCircuit.values_exact R C N B g k]
  apply encoded
  · rfl
  · rfl
  · change 0<R*(B*B*(N*N)+1)+C*(R*R)
    positivity
  · change 1<2^(k+2)
    exact Nat.one_lt_pow (by omega) (by decide)
  · change k<2^(k+2)
    exact (Nat.lt_two_pow_self (n:=k)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem context_source {R C N B:ℕ} (g k:ℕ) (y:Fin R) (c:Fin C) (hy:y.val=0) (hc:c.val=0):
    let v:=DescriptorArithmeticCircuit.values R C N B g k
    let V:=PrefixSelect.integerCandidateWidth R C N B g k
    let idx:=RawArgmax.termCount R C N B-1
    ∀ q,finalWords v (.context q)=PenaltySourceState.blank y c k ([]:List (ColumnToken B N)) V idx q:=by
  intro v V idx q
  have ⟨hW,hCount,hV,hPad,hExp,hGK,hIx⟩:=DescriptorArithmeticCircuit.exact_widths R C N B g k
  have hv5:v 5=k:=by unfold v;rw [DescriptorArithmeticCircuit.values_exact];rfl
  have hv1:v 1=C:=by unfold v;rw [DescriptorArithmeticCircuit.values_exact];rfl
  have hv2:v 2=N:=by unfold v;rw [DescriptorArithmeticCircuit.values_exact];rfl
  have hv3:v 3=B:=by unfold v;rw [DescriptorArithmeticCircuit.values_exact];rfl
  have hv7:v 7=1:=by unfold v;rw [DescriptorArithmeticCircuit.values_exact];rfl
  have hv8:v 8=2:=by unfold v;rw [DescriptorArithmeticCircuit.values_exact];rfl
  change v 13=B*(N+4)+1 at hW
  change v 35=k+2 at hExp
  change v 37=RawArgmax.termCount R C N B at hIx
  have hp:v 33=V-(B*(N+4)+1):=by change v 33+B*(N+4)+1=V at hPad;omega
  fin_cases q <;> simp [finalWords,firstShape,shapeOut,capsSlot,degreeSlot,converted,convOut,kind,popped,copied,
    PenaltySourceState.blank,PenaltySourceState.baseContext,DescriptorContext.context,tok,vk,vb,hy,hc,hv5,hv1,hv2,hv3,hv7,hv8,hW,hExp,hIx,hp,idx,OnesWire.bits_zero_word]
theorem pair_source (R C N B g k:ℕ):
    let v:=DescriptorArithmeticCircuit.values R C N B g k
    finalWords v .pairCap=DescriptorFamilies.capWord k ∧ finalWords v .pairQuery=DescriptorFamilies.queryWord k:=by
  intro v
  have hv5:v 5=k:=by unfold v;rw [DescriptorArithmeticCircuit.values_exact];rfl
  have hv35:v 35=k+2:=(DescriptorArithmeticCircuit.exact_widths R C N B g k).2.2.2.2.1
  simp [finalWords,shapeOut,capsSlot,degreeSlot,vk,vb,hv5,hv35,DescriptorFamilies.capWord,DescriptorFamilies.queryWord]
theorem dims_source (R C N B g k:ℕ) (i:Fin 4):
    let v:=DescriptorArithmeticCircuit.values R C N B g k
    finalWords v (.dim i)=DescriptorRadixInit.words (DescriptorRadixInit.dim R C N B) i:=by
  intro v
  fin_cases i <;> simp [finalWords,firstShape,shapeOut,capsSlot,degreeSlot,converted,convOut,popped,copied,
    DescriptorRadixInit.words,DescriptorRadixInit.dim,tok,v,DescriptorArithmeticCircuit.values_exact,DescriptorArithmeticCircuit.expected]
theorem source_preserved (v:Fin 38→ℕ) (i:Fin 38):store v (finalWords v) (.source i)=tok (v i):=rfl
theorem stack_calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact FiniteFanout.calls _ _ _ _
  | index=>simp [machine,stackCalls]
  | convert k p=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls p).trans (by decide)
  | shape b p=>
    rw [machine,relocate_calls]
    cases p with
    | cap i u p=>rw [ShapeEmit.machine,relocate_calls];exact CapRecordEmit.stack_calls p
    | query i u p=>rw [ShapeEmit.machine,relocate_calls];exact CopyCoordinate.stack_calls p
    | done=>simp [ShapeEmit.machine,stackCalls]
  | done=>simp [machine,stackCalls]
open Turing.TM2to1
open CountedTapeShuttle (TapeCfg)
private theorem stmt_support (p:Stmt):TM2.SupportsStmt Finset.univ p:=by
  induction p with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ h⟩
def priceP (X:ℕ):ℕ:=22*(2*X+4)+1+1+1+(1*(2*X+3)+2)+(X*(2*X+3)+2)+
  (2*X+10+2*(5*X+10)+1)+(4*X+4+20+4*(5*X+10)+1)+1
theorem price_bound (v:Fin 38→ℕ) (X:ℕ) (hv:∀i,v i≤X):price v≤priceP X:=by
  have h:=DescriptorTupleEmit.fanout_bound route 0 (pool v) X (by intro i;simpa [pool,tok] using hv i)
  have hw:=hv 35
  have hk:=hv 5
  dsimp [price,priceP,ShapeEmit.price,vk,vb]
  gcongr;simpa using h
theorem initial_bound (v:Fin 38→ℕ) (X:ℕ) (hv:∀i,v i≤X):Bounded (cfg (some start) v (fun _=>[])).stk X:=by
  intro b;cases b with
  | source i=>simpa [cfg,store,FiniteFanout.owners,pool,tok] using hv i
  | _=>exact Nat.zero_le _
def poolP (R C N B g k:ℕ):ℕ:=(∑ i,DescriptorArithmeticCircuit.expected R C N B g k i)+1
theorem source_pool_bound (R C N B g k:ℕ) (i:Fin 38):
    DescriptorArithmeticCircuit.values R C N B g k i≤poolP R C N B g k:=by
  rw [DescriptorArithmeticCircuit.values_exact]
  unfold poolP
  exact (Finset.single_le_sum (f:=DescriptorArithmeticCircuit.expected R C N B g k) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_succ _)
def tapeP (X:ℕ):ℕ:=let t:=priceP X;t*(1+3*(2*(X+3*t)+3))
theorem encoded_source_one_tape (R C N B g k:ℕ) (hR:0<R):
    let v:=DescriptorArithmeticCircuit.values R C N B g k
    let X:=poolP R C N B g k
    ∃ z:TapeCfg Alphabet Phase Reg,∃ t≤tapeP X,TrCfg (cfg none v (finalWords v)) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape X (cfg (some start) v (fun _=>[]))) z:=by
  intro v X
  have h:=source_run R C N B g k hR
  have hv:=source_pool_bound R C N B g k
  have hb:=initial_bound v X hv
  obtain ⟨z,t,ht,hrel,htrace⟩:=translate_run machine h (packedTape_related _ _ hb) _ 3 hb stack_calls
  refine ⟨z,t,ht.trans ?_,hrel,htrace⟩
  have hm:=price_bound v X hv
  dsimp [tapeP]
  rw [Nat.mul_comm (price v) 3]
  gcongr
end SharpSparseBases.Algorithm.Binary.DescriptorContextProvision

module
public import SharpSparseBases.AlgorithmMachineGridSupportOccurrenceInit
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSupportInitLoop
open Turing CountedStackCompiler StackLinker ConditionalTM2
inductive Bank (D L:ℕ)
  | axis (i:Fin D) | size (i:Fin D) | slot (j:Fin L)
  | constant (j:Fin L) | high (j:Fin L) | used | saved | work | flags
deriving DecidableEq,Fintype,Repr
abbrev Flags L:=Fin L→Bool
inductive Phase (L:ℕ)
  | run (j:Fin L) (f:Flags L) (q:GridSupportOccurrenceInit.Phase)
  | next (j:Fin L) (f:Flags L) | done (f:Flags L) | emit (j:Fin L) (f:Flags L) | halt
deriving Fintype
abbrev Alphabet {D L:ℕ} (_:Bank D L):=Bool
abbrev Reg:=Option Bool
abbrev Stmt (D L:ℕ):=TM2.Stmt (Alphabet (D:=D) (L:=L)) (Phase L) Reg
abbrev Cfg (D L:ℕ):=TM2.Cfg (Alphabet (D:=D) (L:=L)) (Phase L) Reg

def slot {D L:ℕ} (axis:Fin D) (j:Fin L):GridSupportOccurrenceInit.Bank→Bank D L
  | .inl .stream=>.axis axis
  | .inl .index=>.slot j
  | .inl .used=>.used
  | .inl .saved=>.saved
  | .inl .out=>.constant j
  | .inr .size=>.size axis
  | .inr .high=>.high j
  | .inr .work=>.work
def layout {D L:ℕ} (axis:Fin D) (j:Fin L):Layout GridSupportOccurrenceInit.Alphabet (Alphabet (D:=D) (L:=L)):=
  ⟨⟨slot axis j,by intro x y h;cases x <;> cases y <;> rename_i x y <;> cases x <;> cases y <;> simp_all [slot]⟩,
    fun _=>Equiv.refl Bool⟩
def machine {D L:ℕ} (axis:Fin L→Fin D):Phase L→Stmt D L
  | .run j f q=>relocate (layout (axis j) j) (.run j f) (fun r=>.next j (Function.update f j (r.getD false)))
      (GridSupportOccurrenceInit.machine q)
  | .next j f=>.goto fun _=>if h:j.val+1<L then .run ⟨j.val+1,h⟩ f (.read (.lookup .skip)) else .done f
  | .done f=>.goto fun _=>if h:0<L then .emit ⟨L-1,by omega⟩ f else .halt
  | .emit i f=>.push .flags (fun _=>f i) (.goto fun _=>if h : 0 < i.val then Phase.emit ⟨i.val-1,by omega⟩ f else .halt)
  | .halt=>.halt
def start {L:ℕ} (f:Flags L):Phase L:=
  if h:0<L then .run ⟨0,h⟩ f (.read (.lookup .skip)) else .done f
abbrev tok:=RowLookup.tokens
def owners {D L:ℕ} (size:Fin D→ℕ) (support:Fin D→List ℕ) (idx constant high:Fin L→ℕ):Bank D L→List Bool
  | .axis i=>UnaryRecordLookup.wire (support i)
  | .size i=>tok (size i)
  | .slot j=>tok (idx j)
  | .constant j=>tok (constant j)
  | .high j=>tok (high j)
  | .used | .saved | .work | .flags=>[]
def cfg {D L:ℕ} (q:Option (Phase L)) (r:Reg) (size:Fin D→ℕ) (support:Fin D→List ℕ)
    (idx constant high:Fin L→ℕ):Cfg D L:=⟨q,r,owners size support idx constant high⟩
def decoded (n:ℕ):Option ℕ:=if n=0 then none else some (n-1)

theorem code_decoded (n:ℕ):GridSupportLookup.code (decoded n)=n:=by
  cases n <;> simp [decoded,GridSupportLookup.code]

theorem one_run {D L:ℕ} (axis:Fin L→Fin D) (j:Fin L) (f:Flags L)
    (size:Fin D→ℕ) (support:Fin D→List ℕ) (idx constant high:Fin L→ℕ)
    (hs:0<size (axis j)) (hi:idx j<(support (axis j)).length)
    (hc:constant j=0) (hh:high j=0) (r:Reg):
    let code:=(support (axis j))[idx j]
    let v:=decoded code
    let constant':=Function.update constant j (v.getD 0)
    let high':=Function.update high j (if v.isSome then 0 else size (axis j)-1)
    ∃ t≤UnaryRecordLookup.price ((support (axis j)).take (idx j)) code+2*size (axis j)+7,
      Ticks (TM2.step (machine axis)) t
        (cfg (some (.run j f (.read (.lookup .skip)))) r size support idx constant high)
        (cfg (some (.next j (Function.update f j v.isSome))) (some v.isSome) size support idx constant' high'):=by
  dsimp only
  let code:=(support (axis j))[idx j]
  let v:=decoded code
  let pre:=(support (axis j)).take (idx j)
  let tail:=(support (axis j)).drop (idx j+1)
  let constant':=Function.update constant j (v.getD 0)
  let high':=Function.update high j (if v.isSome then 0 else size (axis j)-1)
  have hsplit:pre++GridSupportLookup.code v::tail=support (axis j):=by
    rw [show GridSupportLookup.code v=code from code_decoded code]
    dsimp [pre,tail,code]
    rw [←List.drop_eq_getElem_cons hi,List.take_append_drop]
  have hlen:pre.length=idx j:=by simp [pre,List.length_take,Nat.min_eq_left hi.le]
  obtain ⟨t,ht,hchild⟩:=GridSupportOccurrenceInit.encoded pre tail v (size (axis j)) r hs
  rw [hsplit,hlen] at hchild
  have hb:Related (layout (axis j) j) (.run j f) (fun r=>.next j (Function.update f j (r.getD false)))
      (GridSupportOccurrenceInit.cfg (some (.read (.lookup .skip))) r (tok (idx j))
        (UnaryRecordLookup.wire (support (axis j))) [] (size (axis j)) 0)
      (cfg (some (.run j f (.read (.lookup .skip)))) r size support idx constant high):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | inl k=>cases k <;> simp [project,layout,slot,cfg,owners,GridSupportOccurrenceInit.cfg,GridSupportOccurrenceInit.owners,UnaryRecordLookup.owners,hc,tok,RowLookup.tokens]
    | inr k=>cases k <;> simp [project,layout,slot,cfg,owners,GridSupportOccurrenceInit.cfg,GridSupportOccurrenceInit.owners,hh,tok,GridSupportOccurrenceInit.tokens,RowLookup.tokens]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (layout (axis j) j) (.run j f) (fun r=>.next j (Function.update f j (r.getD false)))
    GridSupportOccurrenceInit.machine (machine axis) (fun _=>rfl) hchild hb
  have he:z=cfg (some (.next j (Function.update f j v.isSome))) (some v.isSome) size support idx constant' high':=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.next j (Function.update f j v.isSome)) at hq
    change r=some v.isSome at hr
    subst q;subst r;congr 1;funext k
    have hv (c:GridSupportOccurrenceInit.Bank):st (slot (axis j) j c)=
      GridSupportOccurrenceInit.owners (tok (idx j)) (UnaryRecordLookup.wire (support (axis j))) (tok (v.getD 0)) (size (axis j)) (if v.isSome then 0 else size (axis j)-1) c:=by
      have hh:=congrFun hproj c
      simp [project,layout,GridSupportOccurrenceInit.cfg] at hh;exact hh
    cases k with
    | used=>exact hv (.inl .used)
    | saved=>exact hv (.inl .saved)
    | work=>exact hv (.inr .work)
    | flags=>exact hf _ (by intro c;cases c <;> rename_i c <;> cases c <;> simp [layout,slot])
    | axis i=>
      by_cases h:i=axis j
      · subst i;exact hv (.inl .stream)
      · exact hf _ (by intro c;cases c <;> rename_i c <;> cases c <;> simp [layout,slot,h])
    | size i=>
      by_cases h:i=axis j
      · subst i;exact hv (.inr .size)
      · exact hf _ (by intro c;cases c <;> rename_i c <;> cases c <;> simp [layout,slot,h])
    | slot i=>
      by_cases h:i=j
      · subst i;exact hv (.inl .index)
      · exact hf _ (by intro c;cases c <;> rename_i c <;> cases c <;> simp [layout,slot,h])
    | constant i=>
      by_cases h:i=j
      · subst i;simpa [slot,GridSupportOccurrenceInit.owners,UnaryRecordLookup.owners,owners,constant'] using hv (.inl .out)
      · have hfr:=hf (.constant i) (by intro c;cases c <;> rename_i c <;> cases c <;> simp [layout,slot,h])
        simpa [cfg,owners,constant',Function.update_of_ne h] using hfr
    | high i=>
      by_cases h:i=j
      · subst i;simpa [slot,GridSupportOccurrenceInit.owners,owners,high'] using hv (.inr .high)
      · have hfr:=hf (.high i) (by intro c;cases c <;> rename_i c <;> cases c <;> simp [layout,slot,h])
        simpa [cfg,owners,high',Function.update_of_ne h] using hfr
  exact ⟨t,by rw [code_decoded code] at ht;exact ht,he ▸ hz⟩

def finalFlags {D L:ℕ} (axis:Fin L→Fin D) (support:Fin D→List ℕ) (idx:Fin L→ℕ)
    (hidx:∀j,idx j<(support (axis j)).length):Flags L:=
  fun j=>(decoded ((support (axis j)).get ⟨idx j,hidx j⟩)).isSome
def finalConstant {D L:ℕ} (axis:Fin L→Fin D) (support:Fin D→List ℕ) (idx:Fin L→ℕ)
    (hidx:∀j,idx j<(support (axis j)).length):Fin L→ℕ:=
  fun j=>(decoded ((support (axis j)).get ⟨idx j,hidx j⟩)).getD 0
def finalHigh {D L:ℕ} (axis:Fin L→Fin D) (size:Fin D→ℕ) (support:Fin D→List ℕ) (idx:Fin L→ℕ)
    (hidx:∀j,idx j<(support (axis j)).length):Fin L→ℕ:=
  fun j=>if (finalFlags axis support idx hidx j) then 0 else size (axis j)-1
def onePrice {D L:ℕ} (axis:Fin L→Fin D) (size:Fin D→ℕ) (support:Fin D→List ℕ) (idx:Fin L→ℕ)
    (hidx:∀j,idx j<(support (axis j)).length) (j:Fin L):ℕ:=
  UnaryRecordLookup.price ((support (axis j)).take (idx j)) ((support (axis j)).get ⟨idx j,hidx j⟩)+2*size (axis j)+8
def suffixPrice {L:ℕ} (cost:Fin L→ℕ) (j:Fin L):ℕ:=
  ((List.ofFn cost).drop j.val).sum
def prefixState {L:ℕ} (f g:Fin L→ℕ) (j:ℕ):Prop:=∀i:Fin L, f i=if i.val<j then g i else 0
def flagsPrefix {L:ℕ} (f g:Flags L) (j:ℕ):Prop:=∀i:Fin L, f i=if i.val<j then g i else false

theorem prefix_update {L:ℕ} (f g:Fin L→ℕ) (j:Fin L) (h:prefixState f g j.val):
    prefixState (Function.update f j (g j)) g (j.val+1):=by
  intro i
  by_cases he:i=j
  · subst i;simp
  · rw [Function.update_of_ne he,h i]
    have hh:(i.val<j.val+1)↔i.val<j.val:=by
      have hne:i.val≠j.val:=fun h=>he (Fin.ext h)
      omega
    simp [hh]

theorem flags_update {L:ℕ} (f g:Flags L) (j:Fin L) (h:flagsPrefix f g j.val):
    flagsPrefix (Function.update f j (g j)) g (j.val+1):=by
  intro i
  by_cases he:i=j
  · subst i;simp
  · rw [Function.update_of_ne he,h i]
    have hh:(i.val<j.val+1)↔i.val<j.val:=by
      have hne:i.val≠j.val:=fun h=>he (Fin.ext h)
      omega
    simp [hh]

theorem run_from {D L:ℕ} (axis:Fin L→Fin D) (size:Fin D→ℕ) (support:Fin D→List ℕ)
    (idx constant high:Fin L→ℕ) (j:Fin L) (f:Flags L) (r:Reg)
    (hs:∀i,0<size i) (hidx:∀j,idx j<(support (axis j)).length)
    (hc:prefixState constant (finalConstant axis support idx hidx) j.val)
    (hh:prefixState high (finalHigh axis size support idx hidx) j.val)
    (hf:flagsPrefix f (finalFlags axis support idx hidx) j.val):
    ∃ t≤suffixPrice (onePrice axis size support idx hidx) j+1, ∃ r',
      Ticks (TM2.step (machine axis)) t
        (cfg (some (.run j f (.read (.lookup .skip)))) r size support idx constant high)
        (cfg (some (.done (finalFlags axis support idx hidx))) r' size support idx
          (finalConstant axis support idx hidx) (finalHigh axis size support idx hidx)) := by
  let g:=finalFlags axis support idx hidx
  let a:=finalConstant axis support idx hidx
  let b:=finalHigh axis size support idx hidx
  let f':=Function.update f j (g j)
  let a':=Function.update constant j (a j)
  let b':=Function.update high j (b j)
  have hc0:constant j=0:=by simpa using hc j
  have hh0:high j=0:=by simpa using hh j
  obtain ⟨t,ht,h₁⟩:=one_run axis j f size support idx constant high (hs _) (hidx j) hc0 hh0 r
  have ht':t+1≤onePrice axis size support idx hidx j:=by
    unfold onePrice
    have hJ:=hidx j
    change t+1≤UnaryRecordLookup.price ((support (axis j)).take (idx j)) (support (axis j))[idx j]+2*size (axis j)+8
    omega
  have hc':prefixState a' a (j.val+1):=prefix_update _ _ j hc
  have hh':prefixState b' b (j.val+1):=prefix_update _ _ j hh
  have hf':flagsPrefix f' g (j.val+1):=flags_update _ _ j hf
  have hdrop:j.val<(List.ofFn (onePrice axis size support idx hidx)).length:=by simp
  have hsum:suffixPrice (onePrice axis size support idx hidx) j=
      onePrice axis size support idx hidx j+((List.ofFn (onePrice axis size support idx hidx)).drop (j.val+1)).sum:=by
    unfold suffixPrice;rw [List.drop_eq_getElem_cons hdrop,List.getElem_ofFn,List.sum_cons]
  by_cases hj:j.val+1<L
  · let k:Fin L:=⟨j.val+1,hj⟩
    have h₂:TM2.step (machine axis) (cfg (some (.next j f')) (some (g j)) size support idx a' b')=
      some (cfg (some (.run k f' (.read (.lookup .skip)))) (some (g j)) size support idx a' b'):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,hj,k]
    obtain ⟨u,hu,r',htail⟩:=run_from axis size support idx a' b' k f' (some (g j)) hs hidx hc' hh' hf'
    refine ⟨t+1+u,?_,r',?_⟩
    · rw [hsum]
      change u≤(((List.ofFn (onePrice axis size support idx hidx)).drop (j.val+1)).sum)+1 at hu
      omega
    · exact ticks_join (ticks_join h₁ (ticks_one h₂)) htail
  · have hdone:j.val+1=L:=by omega
    have ha:a'=a:=by funext i;rw [hc' i];simp [hdone]
    have hb:b'=b:=by funext i;rw [hh' i];simp [hdone]
    have hfg:f'=g:=by funext i;rw [hf' i];simp [hdone]
    have h₂:TM2.step (machine axis) (cfg (some (.next j f')) (some (g j)) size support idx a' b')=
      some (cfg (some (.done g)) (some (g j)) size support idx a b):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,hj,ha,hb,hfg]
    refine ⟨t+1,?_,some (g j),?_⟩
    · rw [hsum];omega
    · exact ticks_join h₁ (ticks_one h₂)
termination_by L-j.val
decreasing_by omega

def withFlags {D L:ℕ} (q:Option (Phase L)) (r:Reg) (size:Fin D→ℕ) (support:Fin D→List ℕ)
    (idx constant high:Fin L→ℕ) (flags:List Bool):Cfg D L:=
  ⟨q,r,Function.update (owners size support idx constant high) .flags flags⟩
theorem emit_from {D L:ℕ} (axis:Fin L→Fin D) (size:Fin D→ℕ) (support:Fin D→List ℕ)
    (idx constant high:Fin L→ℕ) (i:Fin L) (f:Flags L) (r:Reg) (tail:List Bool):
    Ticks (TM2.step (machine axis)) (i.val+1)
      (withFlags (some (.emit i f)) r size support idx constant high tail)
      (withFlags (some .halt) r size support idx constant high ((List.ofFn f).take (i.val+1)++tail)):=by
  have hstep:TM2.step (machine axis) (withFlags (some (.emit i f)) r size support idx constant high tail)=
    some (withFlags (some (if h : 0 < i.val then Phase.emit ⟨i.val-1,by omega⟩ f else .halt)) r size support idx constant high (f i::tail)):=by
    simp [TM2.step,TM2.stepAux,machine,withFlags,Function.update]
  by_cases hi : 0 < i.val
  · let j:Fin L:=⟨i.val-1,by omega⟩
    rw [dite_eq_left hi] at hstep
    have hh:=emit_from axis size support idx constant high j f r (f i::tail)
    have he:i.val=j.val+1:=by dsimp [j];omega
    have ht:((List.ofFn f).take (j.val+1))++f i::tail=((List.ofFn f).take (i.val+1))++tail:=by
      rw [←he,List.take_add_one]
      simp
    rw [ht] at hh
    simpa [he,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one hstep) hh
  · have hz:i.val=0:=by omega
    rw [dite_eq_right hi] at hstep
    have ht:((List.ofFn f).take (i.val+1))=[f i]:=by
      rw [hz,zero_add,List.take_one]
      have hiL:0<L:=by have H:=i.isLt;omega
      have H:(List.ofFn f).head?=some (f i):=by
        rw [List.head?_eq_getElem?]
        have H0:0<(List.ofFn f).length:=by simpa using hiL
        rw [List.getElem?_eq_getElem H0,List.getElem_ofFn]
        congr 1
        congr 1
        exact Fin.ext hz.symm
      rw [H]
      rfl
    rw [ht]
    simpa [hz] using ticks_one hstep
termination_by i.val
decreasing_by omega

theorem emptyFlags_cfg {D L:ℕ} (q:Option (Phase L)) (r:Reg) (size:Fin D→ℕ)
    (support:Fin D→List ℕ) (idx constant high:Fin L→ℕ):
    withFlags q r size support idx constant high []=cfg q r size support idx constant high :=by
  unfold withFlags cfg;congr 1;funext k;cases k <;> rfl

theorem encoded {D L:ℕ} (axis:Fin L→Fin D) (size:Fin D→ℕ) (support:Fin D→List ℕ)
    (idx:Fin L→ℕ) (hs:∀i,0<size i) (hidx:∀j,idx j<(support (axis j)).length) (r:Reg):
    ∃ t≤(List.ofFn (onePrice axis size support idx hidx)).sum+L+3, ∃ r',
      Ticks (TM2.step (machine axis)) t
        (cfg (some (start (fun _=>false))) r size support idx (fun _=>0) (fun _=>0))
        (withFlags none r' size support idx
          (finalConstant axis support idx hidx) (finalHigh axis size support idx hidx)
          (List.ofFn (finalFlags axis support idx hidx))) := by
  let g:=finalFlags axis support idx hidx
  let a:=finalConstant axis support idx hidx
  let b:=finalHigh axis size support idx hidx
  by_cases hL:0<L
  · let j:Fin L:=⟨0,hL⟩
    let i:Fin L:=⟨L-1,by omega⟩
    have hc:prefixState (fun _=>0) a j.val:=by intro k;simp [j]
    have hh:prefixState (fun _=>0) b j.val:=by intro k;simp [j]
    have hf:flagsPrefix (fun _=>false) g j.val:=by intro k;simp [j]
    obtain ⟨u,hu,r',h₁⟩:=run_from axis size support idx (fun _=>0) (fun _=>0)
      j (fun _=>false) r hs hidx hc hh hf
    have hstart:start (fun _ : Fin L=>false)=.run j (fun _=>false) (.read (.lookup .skip)):=by simp [start,hL,j]
    rw [←hstart] at h₁
    have h₂:TM2.step (machine axis) (cfg (some (.done g)) r' size support idx a b)=
        some (withFlags (some (.emit i g)) r' size support idx a b []) :=by
      rw [emptyFlags_cfg];simp [TM2.step,TM2.stepAux,machine,cfg,hL,i]
    have h₃:=emit_from axis size support idx a b i g r' []
    have hi:i.val+1=L:=by dsimp [i];omega
    rw [hi] at h₃
    have ht:(List.ofFn g).take L=List.ofFn g:=List.take_of_length_le (by simp)
    rw [ht,List.append_nil] at h₃
    have h₄:TM2.step (machine axis) (withFlags (some .halt) r' size support idx a b (List.ofFn g))=
        some (withFlags none r' size support idx a b (List.ofFn g)):=rfl
    refine ⟨u+1+L+1,?_,r',ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) h₃) (ticks_one h₄)⟩
    simp [suffixPrice,j] at hu
    omega
  · have hz:L=0:=by omega
    subst L
    have ha:a=(fun _=>0):=by funext i;exact Fin.elim0 i
    have hb:b=(fun _=>0):=by funext i;exact Fin.elim0 i
    have hg:g=(fun _=>false):=by funext i;exact Fin.elim0 i
    have h₁:TM2.step (machine axis) (cfg (some (start (fun _=>false))) r size support idx (fun _=>0) (fun _=>0))=
        some (cfg (some .halt) r size support idx (fun _=>0) (fun _=>0)):=rfl
    have h₂:TM2.step (machine axis) (cfg (some .halt) r size support idx (fun _=>0) (fun _=>0))=
        some (withFlags none r size support idx a b (List.ofFn g)):=by
      rw [ha,hb,hg];simp [emptyFlags_cfg];rfl
    exact ⟨2,by omega,r,ticks_join (ticks_one h₁) (ticks_one h₂)⟩

end SharpSparseBases.Algorithm.Binary.GridSupportInitLoop

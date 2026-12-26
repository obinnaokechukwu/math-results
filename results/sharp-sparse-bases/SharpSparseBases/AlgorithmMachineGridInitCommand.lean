module
public import SharpSparseBases.AlgorithmMachineGridSlotsComplete
public import SharpSparseBases.AlgorithmMachineGridSupportFullInit
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridInitCommand
open Turing ConditionalTM2 StackLinker GridCandidateMaster GridSharedScore
inductive Kind | copy | tail | full deriving DecidableEq,Fintype,Repr
structure Command (H:Type) where
  src:H
  dst:H
  ne:src≠dst
  kind:Kind
abbrev Bank (H:Type):=H⊕Unit
abbrev Alphabet {H:Type} (_:Bank H):=Bool
abbrev Reg:=Option Bool
inductive Phase | copy (q:CompactCopy.Phase) | full (q:GridSupportFullInit.Phase) | trim | done
def slot {H:Type} (c:Command H):CompactCopy.Bank→Bank H
  | .source=>.inl c.src
  | .out=>.inl c.dst
  | .work=>.inr ()
def fullSlot {H:Type} (c:Command H):GridSupportFullInit.Bank→Bank H
  | .count=>.inl c.src
  | .out=>.inl c.dst
  | .saved=>.inr ()
def layout {H:Type} (c:Command H):Layout CompactCopy.Alphabet (Alphabet (H:=H)):=
  ⟨⟨slot c,by intro x y h;cases x <;> cases y <;> simp_all [slot,c.ne,c.ne.symm]⟩,fun _=>Equiv.refl Bool⟩
def fullLayout {H:Type} (c:Command H):Layout GridSupportFullInit.Alphabet (Alphabet (H:=H)):=
  ⟨⟨fullSlot c,by intro x y h;cases x <;> cases y <;> simp_all [fullSlot,c.ne,c.ne.symm]⟩,fun _=>Equiv.refl Bool⟩
def start (k:Kind):Phase:=match k with | .full=>.full .start | _=>.copy .take
def next (k:Kind):Phase:=if k=.tail then .trim else .done
def machine {H:Type} (c:Command H):Phase→TM2.Stmt (Alphabet (H:=H)) Phase Reg
  | .copy q=>relocate (layout c) .copy (fun _=>next c.kind) (CompactCopy.machine q)
  | .full q=>relocate (fullLayout c) .full (fun _=>.done) (GridSupportFullInit.machine q)
  | .trim=>.pop (.inl c.dst) (fun _ _=>none) (.goto fun _=>.done)
  | .done=>.halt
def owners {H:Type} (s:H→List Bool):Bank H→List Bool
  | .inl k=>s k
  | .inr _=>[]
def cfg {H:Type} (p:Option Phase) (r:Reg) (s:H→List Bool):TM2.Cfg (Alphabet (H:=H)) Phase Reg:=⟨p,r,owners s⟩
def value (k:Kind) (xs:List Bool):List Bool:=
  match k with | .copy=>xs | .tail=>xs.tail | .full=>UnaryRecordLookup.wire (List.replicate xs.length 0)
def valid (k:Kind) (xs:List Bool):Prop:=k=.full→xs=RowLookup.tokens xs.length
theorem copy_project {H:Type} (c:Command H) (s:H→List Bool):
    project (layout c) (owners s)=CompactCopy.owners (s c.src) [] (s c.dst):=by
  funext k;cases k <;> simp [project,layout,slot,owners,CompactCopy.owners]
theorem full_project {H:Type} (c:Command H) (s:H→List Bool):
    project (fullLayout c) (owners s)=GridSupportFullInit.owners (s c.src) [] (s c.dst):=by
  funext k;cases k <;> simp [project,fullLayout,fullSlot,owners,GridSupportFullInit.owners]
theorem copy_run {H:Type} [DecidableEq H] (c:Command H) (s:H→List Bool) (r:Reg) (he:s c.dst=[]):
    Ticks (TM2.step (machine c)) (2*(s c.src).length+3)
      (cfg (some (.copy .take)) r s) (cfg (some (next c.kind)) none (Function.update s c.dst (s c.src))):=by
  have hc:=CompactCopy.encoded_copy (s c.src) [] r
  simp only [List.append_nil] at hc
  have hb:Related (layout c) Phase.copy (fun _=>next c.kind)
    (CompactCopy.cfg .take r (s c.src) [] []) (cfg (some (.copy .take)) r s):=⟨rfl,rfl,by change project (layout c) (owners s)=_;rw [copy_project,he];rfl⟩
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (layout c) Phase.copy (fun _=>next c.kind)
    CompactCopy.machine (machine c) (fun _=>rfl) hc hb
  have eq:z=cfg (some (next c.kind)) none (Function.update s c.dst (s c.src)):=by
    rcases z with ⟨p,v,stk⟩
    obtain ⟨hp,hv,hs⟩:=hr
    change p=some (next c.kind) at hp;change v=none at hv
    subst p;subst v;congr 1
    have hh:project (layout c) stk=CompactCopy.owners (s c.src) [] (s c.src):=hs
    rw [relocated_after (layout c) (owners s) stk _ (fun _=>rfl) hh hf]
    apply GridCandidateMaster.match_stage _ _ _ _ (fun _=>rfl)
    · rw [copy_project];simp [Function.update_of_ne c.ne]
    · intro j hj;cases j with
      | inr u=>rfl
      | inl k=>have h:k≠c.dst:=fun e=>hj .out (by simp [layout,slot,e]);simp [owners,Function.update_of_ne h]
  exact eq ▸ hz
theorem full_run {H:Type} [DecidableEq H] (c:Command H) (s:H→List Bool) (r:Reg) (n:ℕ)
    (hs:s c.src=RowLookup.tokens n) (he:s c.dst=[]):
    Ticks (TM2.step (machine c)) (2*n+4)
      (cfg (some (.full .start)) r s) (cfg (some .done) none (Function.update s c.dst (UnaryRecordLookup.wire (List.replicate n 0)))):=by
  have hc:=GridSupportFullInit.encoded n r
  have hb:Related (fullLayout c) Phase.full (fun _=>.done)
    (GridSupportFullInit.cfg (some .start) r (RowLookup.tokens n) [] []) (cfg (some (.full .start)) r s):=⟨rfl,rfl,by change project (fullLayout c) (owners s)=_;rw [full_project,hs,he];rfl⟩
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (fullLayout c) Phase.full (fun _=>.done)
    GridSupportFullInit.machine (machine c) (fun _=>rfl) hc hb
  have eq:z=cfg (some .done) none (Function.update s c.dst (UnaryRecordLookup.wire (List.replicate n 0))):=by
    rcases z with ⟨p,v,stk⟩
    obtain ⟨hp,hv,hproj⟩:=hr
    change p=some .done at hp;change v=none at hv
    subst p;subst v;congr 1
    have hh:project (fullLayout c) stk=GridSupportFullInit.owners (RowLookup.tokens n) [] (UnaryRecordLookup.wire (List.replicate n 0)):=hproj
    rw [relocated_after (fullLayout c) (owners s) stk _ (fun _=>rfl) hh hf]
    apply GridCandidateMaster.match_stage _ _ _ _ (fun _=>rfl)
    · rw [full_project];simp [Function.update_of_ne c.ne,hs]
    · intro j hj;cases j with
      | inr u=>rfl
      | inl k=>have h:k≠c.dst:=fun e=>hj .out (by simp [fullLayout,fullSlot,e]);simp [owners,Function.update_of_ne h]
  exact eq ▸ hz
theorem trim_run {H:Type} [DecidableEq H] (c:Command H) (s:H→List Bool):
    Ticks (TM2.step (machine c)) 1 (cfg (some .trim) none s)
      (cfg (some .done) none (Function.update s c.dst (s c.dst).tail)):=by
  apply ticks_one
  cases h:s c.dst with
  | nil=>simp [TM2.step,TM2.stepAux,machine,cfg,owners,h];funext k;cases k <;> simp [owners,Function.update_apply]
  | cons x xs=>simp [TM2.step,TM2.stepAux,machine,cfg,owners,h];funext k;cases k <;> simp [owners,Function.update_apply]
theorem encoded {H:Type} [DecidableEq H] (c:Command H) (s:H→List Bool) (r:Reg)
    (he:s c.dst=[]) (hv:valid c.kind (s c.src)):
    ∃ t≤2*(s c.src).length+5,Ticks (TM2.step (machine c)) t
      (cfg (some (start c.kind)) r s)
      (cfg none none (Function.update s c.dst (value c.kind (s c.src)))):=by
  have halt (u:H→List Bool):Ticks (TM2.step (machine c)) 1 (cfg (some .done) none u) (cfg none none u):=ticks_one rfl
  cases h:c.kind with
  | copy=>
    have hc:=copy_run c s r he
    rw [h] at hc
    refine ⟨2*(s c.src).length+4,by omega,?_⟩
    simpa [h,start,next,value,Nat.add_assoc] using ticks_join hc (halt _)
  | tail=>
    have hc:=copy_run c s r he
    rw [h] at hc
    have ht:=trim_run c (Function.update s c.dst (s c.src))
    simp only [Function.update_self,Function.update_idem] at ht
    refine ⟨2*(s c.src).length+5,by omega,?_⟩
    simpa [h,start,next,value,Nat.add_assoc] using ticks_join (ticks_join hc ht) (halt _)
  | full=>
    have hh:=hv h
    have hc:=full_run c s r (s c.src).length hh he
    refine ⟨2*(s c.src).length+5,by omega,?_⟩
    simpa [h,start,value,Nat.add_assoc] using ticks_join hc (halt _)
end SharpSparseBases.Algorithm.Binary.GridInitCommand

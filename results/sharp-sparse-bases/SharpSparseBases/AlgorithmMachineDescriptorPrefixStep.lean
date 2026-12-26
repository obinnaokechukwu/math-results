module
public import SharpSparseBases.AlgorithmMachineDescriptorPrefixMeaning
import Mathlib.Tactic

/-! Actual all-candidate generator and original prefix selector share
the physical candidate stream and original prefix owners. Selector
word and denominator owners are explicit actual input words (from
physical width/count provisioning); no supplied winning candidate. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorPrefixStep
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev Bank:=DescriptorAllCandidates.Bank⊕PrefixSelect.Bank
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | generate (p:DescriptorAllCandidates.Phase) | select (p:PrefixSelect.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def prefixTemplate:DescriptorAllCandidates.Bank:=.core .prefix
def stream:PrefixSelect.Bank:=.argmax RawArgmax.streamBank
def genLayout:Layout DescriptorAllCandidates.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def selSlot (j:PrefixSelect.Bank):Bank:=
  if j=.pre then .inl prefixTemplate else if j=stream then .inl .out else .inr j
def selLayout:Layout PrefixSelect.Alphabet Alphabet:=⟨⟨selSlot,by
  intro a b h
  by_cases ha:a=PrefixCommit.Bank.pre <;> by_cases hb:b=PrefixCommit.Bank.pre
  · exact ha.trans hb.symm
  · subst a;unfold selSlot at h;rw [ite_eq_left rfl,ite_eq_right hb] at h
    split at h <;> cases h
  · subst b;unfold selSlot at h;rw [ite_eq_right ha,ite_eq_left rfl] at h
    split at h <;> cases h
  · unfold selSlot at h;rw [ite_eq_right ha,ite_eq_right hb] at h
    by_cases h1:a=stream <;> by_cases h2:b=stream
    · exact h1.trans h2.symm
    · rw [ite_eq_left h1,ite_eq_right h2] at h;cases h
    · rw [ite_eq_right h1,ite_eq_left h2] at h;cases h
    · rw [ite_eq_right h1,ite_eq_right h2] at h;exact Sum.inr.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (nz jp jnz ps hs:Bool):Phase→Stmt
  | .generate p=>relocate genLayout Phase.generate (fun _=>.select (.argmax (.next false false))) (DescriptorAllCandidates.machine nz jp jnz ps hs p)
  | .select p=>relocate selLayout Phase.select (fun _=>.done) (PrefixSelect.machine p)
  | .done=>.halt
def owners (g:DescriptorAllCandidates.Bank→List Bool) (s:PrefixSelect.Bank→List Bool):Bank→List Bool
  | .inl j=>g j | .inr j=>s j
def parked (s:PrefixSelect.Bank→List Bool):PrefixSelect.Bank→List Bool:=
  fun j=>if j=.pre ∨ j=stream then [] else s j
def ready (w:ℕ) (ds:List ℕ):PrefixSelect.Bank→List Bool:=parked (PrefixSelect.input w ds [] []).stk
def transfer (g:DescriptorAllCandidates.Bank→List Bool) (s:PrefixSelect.Bank→List Bool):DescriptorAllCandidates.Bank→List Bool:=
  Function.update (Function.update g .out (s stream)) prefixTemplate (s .pre)
def cfg (p:Option Phase) (g:DescriptorAllCandidates.Bank→List Bool) (s:PrefixSelect.Bank→List Bool):Cfg:=⟨p,none,owners g s⟩
theorem ready_projection (w:ℕ) (ds:List ℕ) (cs:List RawArgmax.Candidate) (pre:List ℕ) (g:DescriptorAllCandidates.Bank→List Bool)
    (hpre:g prefixTemplate=PrefixRankAppend.wire pre) (hs:g .out=RawArgmax.wire cs):
    project selLayout (owners g (ready w ds))=(PrefixSelect.input w ds cs pre).stk:=by
  funext j
  change ((owners g (ready w ds) (selSlot j))).map id=_
  rw [List.map_id]
  by_cases hp:j=.pre
  · subst j;rw [selSlot,ite_eq_left rfl];exact hpre
  · by_cases hj:j=stream
    · subst j;rw [selSlot,ite_eq_right hp,ite_eq_left rfl];exact hs
    · rw [selSlot,ite_eq_right hp,ite_eq_right hj]
      change ready w ds j=_
      simp only [ready,parked,hp,hj,or_self,ite_false]
      cases j with
      | pre=>exact (hp rfl).elim
      | temp=>rfl
      | argmax j=>
        have h:j≠RawArgmax.streamBank:=by intro e;subst j;exact hj rfl
        cases j with
        | raw j=>cases j with
          | inl j=>rfl
          | inr j=>cases j <;> rename_i b <;> cases b <;> first | rfl | exact (h rfl).elim
        | cmp j=>cases j <;> rfl
        | token b=>cases b <;> rfl
        | _=>rfl
theorem transfer_projection (g:DescriptorAllCandidates.Bank→List Bool) (s:PrefixSelect.Bank→List Bool):
    project selLayout (owners (transfer g s) (parked s))=s:=by
  funext j
  change ((owners (transfer g s) (parked s) (selSlot j))).map id=_
  rw [List.map_id]
  by_cases hp:j=.pre
  · subst j;rw [selSlot,ite_eq_left rfl];simp [owners,transfer]
  · by_cases hj:j=stream
    · subst j;rw [selSlot,ite_eq_right hp,ite_eq_left rfl];simp [owners,transfer,prefixTemplate]
    · rw [selSlot,ite_eq_right hp,ite_eq_right hj];simp [owners,parked,hp,hj]
theorem transfer_frame (g:DescriptorAllCandidates.Bank→List Bool) (s:PrefixSelect.Bank→List Bool) (w:ℕ) (ds:List ℕ):
    ∀ j,(∀ k,j≠selLayout.slot k) → owners (transfer g s) (parked s) j=owners g (ready w ds) j:=by
  intro j hj;cases j with
  | inl j=>
    have h1:j≠prefixTemplate:=by intro e;subst j;exact hj .pre rfl
    have h2:j≠DescriptorCandidateCycle.Bank.out:=by intro e;subst j;exact hj stream rfl
    simp [owners,transfer,Function.update_of_ne h1,Function.update_of_ne h2]
  | inr j=>
    by_cases hp:j=.pre
    · subst j;rfl
    · by_cases hs:j=stream
      · subst j;rfl
      · exfalso;apply hj j;change Sum.inr j=selSlot j;simp [selSlot,hp,hs]
theorem gen_run (nz jp jnz ps hs:Bool) (g z:DescriptorAllCandidates.Bank→List Bool) (w n:ℕ) (ds:List ℕ)
    (h:Ticks (TM2.step (DescriptorAllCandidates.machine nz jp jnz ps hs)) n ⟨some .next,none,g⟩ ⟨none,none,z⟩):
    Ticks (TM2.step (machine nz jp jnz ps hs)) n (cfg (some (.generate .next)) g (ready w ds))
       (cfg (some (.select (.argmax (.next false false)))) z (ready w ds)):=by
  have hr:Related genLayout Phase.generate (fun _=>.select (.argmax (.next false false))) ⟨some .next,none,g⟩ (cfg (some (.generate .next)) g (ready w ds)):=by
    refine ⟨rfl,rfl,?_⟩;funext j;change (g j).map id=g j;simp
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next genLayout Phase.generate (fun _=>.select (.argmax (.next false false)))
    (DescriptorAllCandidates.machine nz jp jnz ps hs) (machine nz jp jnz ps hs) (fun _=>rfl) h hr
  have he:u=owners z (ready w ds):=by
    funext j;cases j with
    | inl j=>have h:=congrFun hp j;change (u (.inl j)).map id=_ at h;rw [List.map_id] at h;exact h
    | inr j=>exact hf _ (by intro k e;cases e)
  subst u;exact hu
theorem select_run (nz jp jnz ps hs:Bool) (V:ℕ) (ds:List ℕ) (cs:List RawArgmax.Candidate) (pre:List ℕ) (g:DescriptorAllCandidates.Bank→List Bool)
    (i n:ℕ) (hpre:g prefixTemplate=PrefixRankAppend.wire pre) (hstream:g .out=RawArgmax.wire cs)
    (h:Ticks (TM2.step PrefixSelect.machine) n (PrefixSelect.input V ds cs pre) (PrefixSelect.output (RawArgmax.scan ds false none cs).1 V ds (pre++[i]))):
    let sO:=(PrefixSelect.output (RawArgmax.scan ds false none cs).1 V ds (pre++[i])).stk
    Ticks (TM2.step (machine nz jp jnz ps hs)) (n+1) (cfg (some (.select (.argmax (.next false false)))) g (ready V ds))
      (cfg none (transfer g sO) (parked sO)):=by
  intro sO
  have hr:Related selLayout Phase.select (fun _=>.done) (PrefixSelect.input V ds cs pre)
    (cfg (some (.select (.argmax (.next false false)))) g (ready V ds)):=⟨rfl,rfl,ready_projection V ds cs pre g hpre hstream⟩
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next selLayout Phase.select (fun _=>.done) PrefixSelect.machine (machine nz jp jnz ps hs) (fun _=>rfl) h hr
  have he:u=owners (transfer g sO) (parked sO):=by
    funext j;by_cases hj:∃ k,j=selLayout.slot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun (transfer_projection g sO) k
      change (u (selSlot k)).map id=_ at h1
      change ((owners (transfer g sO) (parked sO) (selSlot k))).map id=_ at h2
      rw [List.map_id] at h1 h2
      exact h1.trans h2.symm
    · rw [huf j (fun k e=>hj ⟨k,e⟩)]
      exact (transfer_frame g sO V ds j (fun k e=>hj ⟨k,e⟩)).symm
  subst u
  exact ticks_join hu (ticks_one rfl)
end SharpSparseBases.Algorithm.Binary.DescriptorPrefixStep

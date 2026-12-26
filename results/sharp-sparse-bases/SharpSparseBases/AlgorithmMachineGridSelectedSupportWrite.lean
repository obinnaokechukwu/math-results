module
public import SharpSparseBases.AlgorithmMachineGridSelectedCode
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSelectedSupportWrite
open Turing ConditionalTM2 StackLinker GridJobs GridSupportLookup
abbrev tok:=RowLookup.tokens
inductive Extra | size | rank | work deriving DecidableEq,Fintype,Repr
abbrev Bank:=GridSupportReplace.Bank⊕Extra
inductive Phase | code (q:GridSelectedCode.Phase) | replace (q:GridSupportReplace.Phase) | done
deriving DecidableEq,Fintype,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def codeSlot:GridSelectedCode.Bank→Bank
  | .size=>.inr .size | .rank=>.inr .rank | .work=>.inr .work | .out=>.inl .fresh
def codeLayout:Layout GridSelectedCode.Alphabet Alphabet:=
  ⟨⟨codeSlot,by intro i j h;cases i <;> cases j <;> simp_all [codeSlot]⟩,fun _=>Equiv.refl Bool⟩
def replaceLayout:Layout GridSupportReplace.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .code q=>relocate codeLayout .code (fun _=>.replace .skip) (GridSelectedCode.machine q)
  | .replace q=>relocate replaceLayout .replace (fun _=>.done) (GridSupportReplace.machine q)
  | .done=>.halt
def owners (idx:ℕ) (ds:List ℕ) (n j c:ℕ):Bank→List Bool
  | .inl k=>GridSupportReplace.owners (tok idx) [] (UnaryRecordLookup.wire ds) [] (tok c) k
  | .inr .size=>tok n
  | .inr .rank=>tok j
  | .inr .work=>[]
def cfg (q:Option Phase) (r:Reg) (idx:ℕ) (ds:List ℕ) (n j c:ℕ):Cfg:=⟨q,r,owners idx ds n j c⟩

theorem code_run (idx:ℕ) (ds:List ℕ) (n j:ℕ) (r:Reg) (hn:0<n):
    ∃ t≤2*j+8,
      Ticks (TM2.step machine) t (cfg (some (.code .first)) r idx ds n j 0)
        (cfg (some (.replace .skip)) none idx ds n j (if n=1 then 0 else j+1)):=by
  obtain ⟨t,ht,hc⟩:=GridSelectedCode.encoded n j r hn
  have hb:Related codeLayout .code (fun _=>.replace .skip) (GridSelectedCode.cfg (some .first) r n j 0)
      (cfg (some (.code .first)) r idx ds n j 0):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,codeLayout,codeSlot,cfg,owners,GridSelectedCode.cfg,GridSelectedCode.owners,GridSupportReplace.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run codeLayout .code (fun _=>.replace .skip)
    GridSelectedCode.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.replace .skip)) none idx ds n j (if n=1 then 0 else j+1):=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hproj⟩:=hr
    change p=some (.replace .skip) at hp
    change v=none at hv
    subst p;subst v;congr 1;funext k
    have H (k:GridSelectedCode.Bank):st (codeSlot k)=GridSelectedCode.owners n j (if n=1 then 0 else j+1) k:=by
      have hh:=congrFun hproj k;simp [project,codeLayout,GridSelectedCode.cfg] at hh;exact hh
    cases k with
    | inr k=>cases k with
      | size=>exact H .size
      | rank=>exact H .rank
      | work=>exact H .work
    | inl k=>cases k with
      | fresh=>exact H .out
      | index=>exact hf _ (by intro j;cases j <;> simp [codeLayout,codeSlot])
      | used=>exact hf _ (by intro j;cases j <;> simp [codeLayout,codeSlot])
      | source=>exact hf _ (by intro j;cases j <;> simp [codeLayout,codeSlot])
      | saved=>exact hf _ (by intro j;cases j <;> simp [codeLayout,codeSlot])
  exact ⟨t,ht,he ▸ hz⟩

theorem replace_run (pre tail:List ℕ) (old new n j:ℕ) (r:Reg):
    Ticks (TM2.step machine) (GridSupportReplace.price pre old new)
      (cfg (some (.replace .skip)) r pre.length (pre++old::tail) n j new)
      (cfg (some .done) none pre.length (pre++new::tail) n j 0):=by
  have hc:=GridSupportReplace.encoded pre tail old new r
  have hb:Related replaceLayout .replace (fun _=>.done)
      (GridSupportReplace.cfg (some .skip) r (tok pre.length) [] (UnaryRecordLookup.wire (pre++old::tail)) [] (tok new))
      (cfg (some (.replace .skip)) r pre.length (pre++old::tail) n j new):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (GridSupportReplace.owners (tok pre.length) [] (UnaryRecordLookup.wire (pre++old::tail)) [] (tok new) k).map id=_
    simp [GridSupportReplace.cfg]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run replaceLayout .replace (fun _=>.done)
    GridSupportReplace.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some .done) none pre.length (pre++new::tail) n j 0:=by
    rcases z with ⟨p,v,st⟩
    obtain ⟨hp,hv,hproj⟩:=hr
    change p=some .done at hp
    change v=none at hv
    subst p;subst v;congr 1;funext k
    cases k with
    | inl k=>have hh:=congrFun hproj k;simp [project,replaceLayout,GridSupportReplace.cfg] at hh;exact hh
    | inr k=>have hh:=hf (.inr k) (by intro j;simp [replaceLayout]);cases k <;> exact hh
  exact he ▸ hz

theorem encoded (pre tail:List ℕ) (old n j:ℕ) (r:Reg) (hn:0<n):
    let new:=if n=1 then 0 else j+1
    ∃ t≤2*j+9+GridSupportReplace.price pre old new,
      Ticks (TM2.step machine) t (cfg (some (.code .first)) r pre.length (pre++old::tail) n j 0)
        (cfg none none pre.length (pre++new::tail) n j 0):=by
  dsimp only
  let new:=if n=1 then 0 else j+1
  obtain ⟨t,ht,h₁⟩:=code_run pre.length (pre++old::tail) n j r hn
  have h₂:=replace_run pre tail old new n j none
  have h₃:TM2.step machine (cfg (some .done) none pre.length (pre++new::tail) n j 0)=
      some (cfg none none pre.length (pre++new::tail) n j 0):=rfl
  exact ⟨t+GridSupportReplace.price pre old new+1,by dsimp [new];omega,ticks_join (ticks_join h₁ h₂) (ticks_one h₃)⟩

universe u
variable {d:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type u} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
theorem encoded_source_fix (S:GridSupports Z b) (base:SupportAssignment S) (h:FullOrSingleton S)
    (alphabet:∀i,Z i≃Fin (sizes i)) (i:Fin d) (j:Fin (b i)) (z:↥(S ⟨i,j⟩))
    (base':SupportAssignment (fixSupport S ⟨i,j⟩ z)) (r:Reg) (hn:0<sizes i):
    let old:=supportCodes S alphabet base i
    let new:=if sizes i=1 then 0 else (alphabet i z.val).val+1
    ∃ t≤2*(alphabet i z.val).val+9+GridSupportReplace.price (old.take j.val) (old[j.val]'(by simp [old,supportCodes])) new,
      Ticks (TM2.step machine) t
        (cfg (some (.code .first)) r j.val old (sizes i) (alphabet i z.val).val 0)
        (cfg none none j.val (supportCodes (fixSupport S ⟨i,j⟩ z) alphabet base' i) (sizes i) (alphabet i z.val).val 0):=by
  dsimp only
  let old:=supportCodes S alphabet base i
  let pre:=old.take j.val
  let tail:=old.drop (j.val+1)
  have hj:j.val<old.length:=by simp [old,supportCodes]
  have hsplit:pre++old[j.val]::tail=old:=by
    dsimp only [pre,tail]
    rw [←List.drop_eq_getElem_cons hj,List.take_append_drop]
  have hlen:pre.length=j.val:=by simp [pre,List.length_take,Nat.min_eq_left hj.le]
  obtain ⟨t,ht,hh⟩:=encoded pre tail old[j.val] (sizes i) (alphabet i z.val).val r hn
  rw [hlen,hsplit,←supportCodes_fix S base h alphabet i j z base'] at hh
  exact ⟨t,ht,hh⟩

end SharpSparseBases.Algorithm.Binary.GridSelectedSupportWrite

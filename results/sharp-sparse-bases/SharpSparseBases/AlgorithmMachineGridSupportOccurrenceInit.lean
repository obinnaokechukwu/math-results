module
public import SharpSparseBases.AlgorithmMachineGridSupportLookup
public import SharpSparseBases.AlgorithmMachineCompactCopy
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSupportOccurrenceInit
open Turing CountedStackCompiler StackLinker ConditionalTM2
inductive Extra | size | high | work deriving DecidableEq,Fintype,Repr
abbrev Bank:=GridSupportLookup.Bank⊕Extra
inductive Phase | read (q:GridSupportLookup.Phase) | copy (q:CompactCopy.Phase) | lower | done (fixed:Bool)
deriving DecidableEq,Fintype,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev tokens:=RowLookup.tokens
def readLayout:Layout GridSupportLookup.Alphabet Alphabet:=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def copySlot:CompactCopy.Bank→Bank
  | .source=>.inr .size | .work=>.inr .work | .out=>.inr .high
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro i j h;cases i <;> cases j <;> simp_all [copySlot]⟩,fun _=>Equiv.refl Bool⟩
def readEnd (r:Reg):Phase:=if r.getD false then .done true else .copy .take
def machine:Phase→Stmt
  | .read q=>relocate readLayout .read readEnd (GridSupportLookup.machine q)
  | .copy q=>relocate copyLayout .copy (fun _=>.lower) (CompactCopy.machine q)
  | .lower=>.pop (.inr .high) (fun _ _=>none) (.goto fun _=>.done false)
  | .done b=>.load (fun _=>some b) .halt
def owners (idx stream value:List Bool) (size high:ℕ):Bank→List Bool
  | .inl k=>UnaryRecordLookup.owners idx [] stream [] value k
  | .inr .size=>tokens size
  | .inr .high=>tokens high
  | .inr .work=>[]
def cfg (q:Option Phase) (r:Reg) (idx stream value:List Bool) (size high:ℕ):Cfg:=⟨q,r,owners idx stream value size high⟩

theorem read_run (pre tail:List ℕ) (v:Option ℕ) (size:ℕ) (r:Reg):
    Ticks (TM2.step machine) (UnaryRecordLookup.price pre (GridSupportLookup.code v)+2)
      (cfg (some (.read (.lookup .skip))) r (tokens pre.length) (UnaryRecordLookup.wire (pre++GridSupportLookup.code v::tail)) [] size 0)
      (cfg (some (readEnd (some v.isSome))) (some v.isSome) (tokens pre.length)
        (UnaryRecordLookup.wire (pre++GridSupportLookup.code v::tail)) (tokens (v.getD 0)) size 0):=by
  let stream:=UnaryRecordLookup.wire (pre++GridSupportLookup.code v::tail)
  have hc:=GridSupportLookup.encoded pre tail v r
  have hb:Related readLayout .read readEnd
      (GridSupportLookup.cfg (some (.lookup .skip)) r (tokens pre.length) stream [])
      (cfg (some (.read (.lookup .skip))) r (tokens pre.length) stream [] size 0):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change ((UnaryRecordLookup.owners (tokens pre.length) [] stream [] [] k).map id)=_
    simp [GridSupportLookup.cfg]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run readLayout .read readEnd GridSupportLookup.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (readEnd (some v.isSome))) (some v.isSome) (tokens pre.length) stream (tokens (v.getD 0)) size 0:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (readEnd (some v.isSome)) at hq
    change r=some v.isSome at hr
    subst q;subst r;congr 1;funext k
    cases k with
    | inl k=>have hh:=congrFun hproj k;simp [project,readLayout,GridSupportLookup.cfg] at hh;exact hh
    | inr k=>have hfr:=hf (.inr k) (by intro j;simp [readLayout]);cases k <;> exact hfr
  exact he ▸ hz

theorem copy_run (idx stream value:List Bool) (size:ℕ) (r:Reg):
    Ticks (TM2.step machine) (2*size+3)
      (cfg (some (.copy .take)) r idx stream value size 0)
      (cfg (some .lower) none idx stream value size size):=by
  have hc:=CompactCopy.encoded_copy (tokens size) [] r
  simp only [RowLookup.tokens,List.length_replicate,List.append_nil] at hc
  have hb:Related copyLayout .copy (fun _=>.lower)
      (CompactCopy.cfg .take r (tokens size) [] [])
      (cfg (some (.copy .take)) r idx stream value size 0):=by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,tokens,RowLookup.tokens]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run copyLayout .copy (fun _=>.lower) CompactCopy.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some .lower) none idx stream value size size:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some .lower at hq
    change r=none at hr
    subst q;subst r;congr 1;funext k
    have hs (j:CompactCopy.Bank):st (copySlot j)=CompactCopy.owners (tokens size) [] (tokens size) j:=by
      have hh:=congrFun hproj j
      simp [project,copyLayout] at hh;exact hh
    cases k with
    | inl k=>exact hf _ (by intro j;cases j <;> simp [copyLayout,copySlot])
    | inr k=>cases k with
      | size=>exact hs .source
      | high=>exact hs .out
      | work=>exact hs .work
  exact he ▸ hz

theorem encoded (pre tail:List ℕ) (v:Option ℕ) (size:ℕ) (r:Reg) (hs:0<size):
    ∃ t≤UnaryRecordLookup.price pre (GridSupportLookup.code v)+2*size+7,
      Ticks (TM2.step machine) t
        (cfg (some (.read (.lookup .skip))) r (tokens pre.length) (UnaryRecordLookup.wire (pre++GridSupportLookup.code v::tail)) [] size 0)
        (cfg none (some v.isSome) (tokens pre.length) (UnaryRecordLookup.wire (pre++GridSupportLookup.code v::tail))
          (tokens (v.getD 0)) size (if v.isSome then 0 else size-1)):=by
  have h₁:=read_run pre tail v size r
  cases v with
  | none=>
    simp [readEnd] at h₁
    let stream:=UnaryRecordLookup.wire (pre++GridSupportLookup.code none::tail)
    have h₂:=copy_run (tokens pre.length) stream [] size (some false)
    have h₃:TM2.step machine (cfg (some .lower) none (tokens pre.length) stream [] size size)=
      some (cfg (some (.done false)) none (tokens pre.length) stream [] size (size-1)):=by
      obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hs.ne'
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,tokens,RowLookup.tokens,List.replicate_succ]
      funext k;cases k with
      | inl k=>rfl
      | inr k=>cases k <;> rfl
    have h₄:TM2.step machine (cfg (some (.done false)) none (tokens pre.length) stream [] size (size-1))=
      some (cfg none (some false) (tokens pre.length) stream [] size (size-1)):=rfl
    exact ⟨UnaryRecordLookup.price pre (GridSupportLookup.code none)+2+(2*size+3)+1+1,by omega,by simpa [stream,tokens,RowLookup.tokens] using ticks_join (ticks_join (ticks_join h₁ h₂) (ticks_one h₃)) (ticks_one h₄)⟩
  | some z=>
    simp [readEnd] at h₁
    let stream:=UnaryRecordLookup.wire (pre++GridSupportLookup.code (some z)::tail)
    have h₂:TM2.step machine (cfg (some (.done true)) (some true) (tokens pre.length) stream (tokens z) size 0)=
      some (cfg none (some true) (tokens pre.length) stream (tokens z) size 0):=rfl
    exact ⟨UnaryRecordLookup.price pre (GridSupportLookup.code (some z))+2+1,by omega,by simpa [stream] using ticks_join h₁ (ticks_one h₂)⟩

end SharpSparseBases.Algorithm.Binary.GridSupportOccurrenceInit

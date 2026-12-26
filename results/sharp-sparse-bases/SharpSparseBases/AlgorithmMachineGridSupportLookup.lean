module
public import SharpSparseBases.AlgorithmMachineUnaryRecordLookup
public import SharpSparseBases.AlgorithmMachineGridOccurrenceSourcePlan
public import SharpSparseBases.AlgorithmMachineStackLinker
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSupportLookup
open Turing CountedStackCompiler StackLinker ConditionalTM2
abbrev Bank:=UnaryRecordLookup.Bank
inductive Phase | lookup (q:UnaryRecordLookup.Phase) | classify | done
deriving DecidableEq,Fintype,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def layout:Layout UnaryRecordLookup.Alphabet Alphabet:=
  ⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .lookup q=>relocate layout .lookup (fun _=>.classify) (UnaryRecordLookup.machine q)
  | .classify=>.pop .out (fun _ x=>some x.isSome) (.goto fun _=>.done)
  | .done=>.halt
def cfg (q:Option Phase) (r:Reg) (idx stream out:List Bool):Cfg:=
  ⟨q,r,UnaryRecordLookup.owners idx [] stream [] out⟩

def code : Option ℕ→ℕ
  | none=>0
  | some v=>v+1

theorem encoded (pre tail:List ℕ) (v:Option ℕ) (r:Reg):
    Ticks (TM2.step machine) (UnaryRecordLookup.price pre (code v)+2)
      (cfg (some (.lookup .skip)) r (UnaryRecordLookup.tokens pre.length) (UnaryRecordLookup.wire (pre++code v::tail)) [])
      (cfg none (some v.isSome) (UnaryRecordLookup.tokens pre.length) (UnaryRecordLookup.wire (pre++code v::tail))
        (UnaryRecordLookup.tokens (v.getD 0))) := by
  have hc:=UnaryRecordLookup.encoded pre (code v) tail r
  have hb:Related layout .lookup (fun _=>.classify)
      (UnaryRecordLookup.cfg .skip r (UnaryRecordLookup.tokens pre.length) []
        (UnaryRecordLookup.wire (pre++code v::tail)) [] [])
      (cfg (some (.lookup .skip)) r (UnaryRecordLookup.tokens pre.length) (UnaryRecordLookup.wire (pre++code v::tail)) []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k <;> simp [project,layout,cfg,UnaryRecordLookup.cfg,UnaryRecordLookup.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run layout .lookup (fun _=>.classify) UnaryRecordLookup.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some .classify) none (UnaryRecordLookup.tokens pre.length) (UnaryRecordLookup.wire (pre++code v::tail))
      (UnaryRecordLookup.tokens (code v)):=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some .classify at hq
    change r=none at hr
    subst q;subst r;congr 1;funext k
    have hh:=congrFun hproj k
    simp [project,layout] at hh
    exact hh
  have hstep:TM2.step machine (cfg (some .classify) none (UnaryRecordLookup.tokens pre.length) (UnaryRecordLookup.wire (pre++code v::tail))
      (UnaryRecordLookup.tokens (code v)))=
    some (cfg (some .done) (some v.isSome) (UnaryRecordLookup.tokens pre.length)
      (UnaryRecordLookup.wire (pre++code v::tail)) (UnaryRecordLookup.tokens (v.getD 0))):=by
    cases v <;> simp [TM2.step,TM2.stepAux,machine,cfg,UnaryRecordLookup.owners,code,RowLookup.tokens,List.replicate_succ]
    case some => funext k;cases k <;> rfl
  have hhalt:TM2.step machine (cfg (some .done) (some v.isSome) (UnaryRecordLookup.tokens pre.length)
      (UnaryRecordLookup.wire (pre++code v::tail)) (UnaryRecordLookup.tokens (v.getD 0)))=
    some (cfg none (some v.isSome) (UnaryRecordLookup.tokens pre.length)
        (UnaryRecordLookup.wire (pre++code v::tail)) (UnaryRecordLookup.tokens (v.getD 0))):=rfl
  have ht:=ticks_join (ticks_join (he ▸ hz) (ticks_one hstep)) (ticks_one hhalt)
  convert ht using 1

universe u
variable {d:ℕ} {b sizes:Fin d→ℕ} {Z:Fin d→Type u} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]

def supportCodes (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S) (i:Fin d):List ℕ:=
  List.ofFn fun j:Fin (b i)=>code ((GridJobs.fixedFor S base ⟨i,j⟩).map fun v=>(alphabet i v).val)

theorem encoded_source_support (S:GridSupports Z b) (alphabet:∀i,Z i≃Fin (sizes i)) (base:SupportAssignment S)
    (i:Fin d) (j:Fin (b i)) (r:Reg):
    let v:Option ℕ:=(GridJobs.fixedFor S base ⟨i,j⟩).map fun v=>(alphabet i v).val
    let ds:=supportCodes S alphabet base i
    ∃ t≤UnaryRecordLookup.price (ds.take j.val) (code v)+2,
      Ticks (TM2.step machine) t
        (cfg (some (.lookup .skip)) r (UnaryRecordLookup.tokens j.val) (UnaryRecordLookup.wire ds) [])
        (cfg none (some v.isSome) (UnaryRecordLookup.tokens j.val) (UnaryRecordLookup.wire ds) (UnaryRecordLookup.tokens (v.getD 0))) := by
  dsimp only
  let v:Option ℕ:=(GridJobs.fixedFor S base ⟨i,j⟩).map fun v=>(alphabet i v).val
  let ds:=supportCodes S alphabet base i
  have hj:j.val<ds.length:=by simp [ds,supportCodes]
  have he:ds[j.val]?=some (code v):=by simp [ds,supportCodes,v]
  have hsplit:ds=ds.take j.val++code v::ds.drop (j.val+1):=by
    nth_rw 1 [←List.take_append_drop j.val ds]
    rw [List.drop_eq_getElem_cons hj]
    exact congrArg (fun n=>ds.take j.val++n::ds.drop (j.val+1)) (Option.some.inj (by simpa [List.getElem?_eq_getElem hj] using he))
  have hlen:(ds.take j.val).length=j.val:=by simp [List.length_take,Nat.min_eq_left hj.le]
  have ht:=encoded (ds.take j.val) (ds.drop (j.val+1)) v r
  rw [hlen,←hsplit] at ht
  exact ⟨_,le_rfl,ht⟩

end SharpSparseBases.Algorithm.Binary.GridSupportLookup

module
public import SharpSparseBases.AlgorithmMachineAdaptiveCanonicalAuxTM2
public import SharpSparseBases.AlgorithmMachineUniformCopy
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryCompact
open SharpSparseBases.Algorithm Turing StackLinker CountedStackCompiler ConditionalTM2
open scoped BigOperators
theorem auxiliary_cost_length (d N C:ℕ):
    (AxisCompactWidth.costWire (AuxiliaryHeader.fractions (d+2) N C)).length=
      2*(d+1)*Nat.log 2 (auxiliaryWeight (d+2) N C)+6*(d+2):=by
  unfold AxisCompactWidth.costWire AxisCompactWidth.rawNumbers
  simp only [List.length_flatMap,List.map_append,List.sum_append,List.map_ofFn,Function.comp_def]
  have hnum: (fun i:Fin (d+2)=>((AuxiliaryHeader.fractions (d+2) N C i).numerator).toNat)=
      Fin.cons 1 (fun _=>auxiliaryWeight (d+2) N C):=by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · simp [AuxiliaryHeader.fractions]
  have hden:(fun i:Fin (d+2)=>(AuxiliaryHeader.fractions (d+2) N C i).denominator)=(fun _=>1):=rfl
  change (List.ofFn ((fun x=>(FieldParse.wire (RawPadding.compactWord x)).length) ∘ (fun i:Fin (d+2)=>(AuxiliaryHeader.fractions (d+2) N C i).numerator.toNat))).sum+
    (List.ofFn ((fun x=>(FieldParse.wire (RawPadding.compactWord x)).length) ∘ (fun i:Fin (d+2)=>(AuxiliaryHeader.fractions (d+2) N C i).denominator))).sum=_
  rw [hnum,hden]
  simp [FieldParse.wire,RawPadding.compactWord_length]
  ring
theorem auxiliary_augmented_length (d N C:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request):
    AxisCompactWidth.augmentedSize N C sizes qs (AuxiliaryHeader.fractions (d+2) N C)=
      RawPadding.compactSize N C sizes qs+2*(d+1)*Nat.log 2 (auxiliaryWeight (d+2) N C)+6*(d+2):=by
  unfold AxisCompactWidth.augmentedSize
  rw [auxiliary_cost_length]
  omega
inductive SizeBank | log | size | saved deriving DecidableEq,Fintype
inductive SizePhase (d:ℕ) | seed | copy (i:Fin (2*(d+1))) (p:UniformCopy.Phase) | done
 deriving DecidableEq,Fintype
abbrev SizeAlphabet (_:SizeBank):Type:=Bool
abbrev SizeCfg d:=TM2.Cfg SizeAlphabet (SizePhase d) (Option Bool)
abbrev SizeStmt d:=TM2.Stmt SizeAlphabet (SizePhase d) (Option Bool)
def sizeSlot:UniformCopy.Bank→SizeBank
 | .source=>.log | .saved=>.saved | .out=>.size
def sizeLayout:Layout UniformCopy.Alphabet SizeAlphabet:=
 ⟨⟨sizeSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def sizeNext (d:ℕ) (i:Fin (2*(d+1))):SizePhase d:=
  if hi:i.val+1<2*(d+1) then .copy ⟨i.val+1,hi⟩ .scan else .done
def fixedPush {d:ℕ}:ℕ→SizeStmt d
 | 0=>.goto fun _=>.copy 0 .scan
 | n+1=>.push .size (fun _=>false) (fixedPush n)
def sizeMachine (d:ℕ):SizePhase d→SizeStmt d
 | .seed=>fixedPush (6*(d+2))
 | .copy i p=>relocate sizeLayout (SizePhase.copy i) (fun _=>sizeNext d i) (UniformCopy.machine false p)
 | .done=>.halt
def sizeOwners (S ell:ℕ):SizeBank→List Bool
 | .log=>List.replicate ell false | .size=>List.replicate S false | .saved=>[]
def sizeCfg (q:Option (SizePhase d)) (S ell:ℕ):SizeCfg d:=⟨q,none,sizeOwners S ell⟩
set_option linter.unusedSimpArgs false in
theorem push_eval {d:ℕ} (n S ell:ℕ):
    TM2.stepAux (fixedPush (d:=d) n) none (sizeOwners S ell)=
      sizeCfg (some (.copy 0 .scan)) (n+S) ell:=by
  induction n generalizing S with
  | zero=>simp only [Nat.zero_add];rfl
  | succ n ih=>
    simp only [fixedPush,TM2.stepAux]
    have H:Function.update (sizeOwners S ell) SizeBank.size (false::sizeOwners S ell .size)=sizeOwners (S+1) ell:=by
      funext k;cases k <;> simp [sizeOwners,Function.update,List.replicate_succ]
    rw [H,ih]
    rw [show n+1+S=n+(S+1) by omega]
theorem size_copy_run {d:ℕ} (i:Fin (2*(d+1))) (S ell:ℕ):
    Ticks (TM2.step (sizeMachine d)) (2*ell+3)
      (sizeCfg (some (.copy i .scan)) S ell)
      (sizeCfg (some (sizeNext d i)) (ell+S) ell):=by
  obtain ⟨z,hZ,hP,_⟩:=halt_to_next sizeLayout (SizePhase.copy i) (fun _=>sizeNext d i)
    (UniformCopy.machine false) (sizeMachine d) (fun _=>rfl)
    (UniformCopy.encoded false (List.replicate ell false) (List.replicate S false))
    (b:=sizeCfg (some (.copy i .scan)) S ell)
    ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl⟩
  have hz:z=sizeOwners (ell+S) ell:=by
    funext k;cases k with
    | log=>have H:=congrFun hP .source;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | saved=>have H:=congrFun hP .saved;change List.map id _=_ at H;rw [List.map_id] at H;exact H
    | size=>
      have H:=congrFun hP .out;change List.map id _=_ at H;rw [List.map_id,List.length_replicate,←List.replicate_add] at H
      exact H
  rw [hz] at hZ
  simpa only [List.length_replicate,sizeCfg] using hZ
theorem size_repeat {d:ℕ} (i:Fin (2*(d+1))) (S ell:ℕ):
    Ticks (TM2.step (sizeMachine d)) ((2*(d+1)-i.val)*(2*ell+3)+1)
      (sizeCfg (some (.copy i .scan)) S ell)
      (sizeCfg none ((2*(d+1)-i.val)*ell+S) ell):=by
  have H:=size_copy_run i S ell
  unfold sizeNext at H
  split at H
  · rename_i hi
    have H':=size_repeat ⟨i.val+1,hi⟩ (ell+S) ell
    have he:2*(d+1)-i.val=2*(d+1)-(i.val+1)+1:=by omega
    rw [he,Nat.add_mul,Nat.add_mul]
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join H H'
  · have he:2*(d+1)-i.val=1:=by have:=i.isLt;omega
    have hDone:Ticks (TM2.step (sizeMachine d)) 1 (sizeCfg (some .done) (ell+S) ell) (sizeCfg none (ell+S) ell):=ticks_one rfl
    simpa [he,Nat.add_assoc] using ticks_join H hDone
termination_by 2*(d+1)-i.val
decreasing_by omega
theorem encoded_size (d S ell:ℕ):
    Ticks (TM2.step (sizeMachine d)) (2*(d+1)*(2*ell+3)+2)
      (sizeCfg (some .seed) S ell) (sizeCfg none (S+2*(d+1)*ell+6*(d+2)) ell):=by
  have H:Ticks (TM2.step (sizeMachine d)) 1 (sizeCfg (some .seed) S ell)
      (sizeCfg (some (.copy 0 .scan)) (6*(d+2)+S) ell):=ticks_one (by change some (TM2.stepAux (fixedPush (d:=d) (6*(d+2))) none (sizeOwners S ell))=_;rw [push_eval])
  have H':=size_repeat (0:Fin (2*(d+1))) (6*(d+2)+S) ell
  convert ticks_join H H' using 1 <;> simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm];omega
end SharpSparseBases.Algorithm.Binary.AuxiliaryCompact

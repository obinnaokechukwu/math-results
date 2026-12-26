module
public import SharpSparseBases.AlgorithmMachinePivotRankMask
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRankMaskLoop
open Turing CountedStackCompiler StackLinker ConditionalTM2
inductive Bank (d:ℕ) | rank (i:Fin d) | cap (i:Fin d) | rev | out
deriving DecidableEq,Repr,Fintype
inductive Phase (d:ℕ) | run (i:Fin d) (p:PivotRankMask.Phase) | done
deriving DecidableEq,Repr,Fintype
abbrev Alphabet {d:ℕ} (_:Bank d):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (d:ℕ):=TM2.Cfg (@Alphabet d) (Phase d) Register
abbrev Stmt (d:ℕ):=TM2.Stmt (@Alphabet d) (Phase d) Register
def slot {d:ℕ} (i:Fin d):PivotRankMask.Bank→Bank d
 | .rank=>.rank i | .cap=>.cap i | .rev=>.rev | .out=>.out
def layout {d:ℕ} (i:Fin d):Layout PivotRankMask.Alphabet (@Alphabet d):=
 ⟨⟨slot i,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def phaseAt (d n:ℕ):Phase d:=if h:n>0 ∧ n≤d then .run ⟨n-1,by omega⟩ .low else .done
def machine {d:ℕ} (b:Fin d→Bool):Phase d→Stmt d
 | .run i p=>relocate (layout i) (Phase.run i) (fun _=>phaseAt d i.val) (PivotRankMask.machine (b i) p)
 | .done=>.halt
def owners {d:ℕ} (ranks caps:Fin d→List Bool) (out:List Bool):Bank d→List Bool
 | .rank i=>ranks i | .cap i=>caps i | .rev=>[] | .out=>out
def cfg {d:ℕ} (p:Option (Phase d)) (v:Register) (ranks caps:Fin d→List Bool) (out:List Bool):Cfg d:=
 ⟨p,v,owners ranks caps out⟩
theorem stack_calls {d:ℕ} (b:Fin d→Bool) (p:Phase d):stackCalls (machine b p)≤3:=by
 cases p with
 | run i p=>rw [machine,relocate_calls];exact PivotRankMask.stack_calls (b i) p
 | done=>simp [machine,stackCalls]
def activeWords {d:ℕ} (x:Fin d→ℕ) (n:ℕ):Fin d→List Bool:=
 fun i=>if i.val<n then List.replicate (x i) false else []
def segment {d:ℕ} (b:Fin d→Bool) (lo hi:Fin d→ℕ) (n:ℕ):List Bool:=
 ((List.ofFn fun i=>PivotRankMask.word (b i) (lo i) (hi i)).drop n).flatten
theorem segment_step {d:ℕ} (b:Fin d→Bool) (lo hi:Fin d→ℕ) (n:ℕ) (hn:n<d):
 segment b lo hi n=PivotRankMask.word (b ⟨n,hn⟩) (lo ⟨n,hn⟩) (hi ⟨n,hn⟩)++segment b lo hi (n+1):=by
 unfold segment
 rw [List.drop_eq_getElem_cons (by simpa using hn),List.getElem_ofFn]
 rfl
def cost {d:ℕ} (lo hi:Fin d→ℕ) (n:ℕ):ℕ:=
 ((List.ofFn fun i=>2*(lo i+hi i)+5).take n).sum
theorem cost_step {d:ℕ} (lo hi:Fin d→ℕ) (n:ℕ) (hn:n<d):
 cost lo hi (n+1)=2*(lo ⟨n,hn⟩+hi ⟨n,hn⟩)+5+cost lo hi n:=by
 unfold cost
 rw [List.take_succ_eq_append_getElem (by simpa using hn),List.getElem_ofFn,List.sum_append]
 simp;omega
theorem run {d:ℕ} (b:Fin d→Bool) (lo hi:Fin d→ℕ) (n:ℕ) (hn:n≤d) (tail:List Bool):
 Ticks (TM2.step (machine b)) (cost lo hi n)
 (cfg (some (phaseAt d n)) none (activeWords lo n) (activeWords (fun i=>lo i+hi i) n) (segment b lo hi n++tail))
 (cfg (some .done) none (fun _=>[]) (fun _=>[]) (segment b lo hi 0++tail)):=by
 induction n with
 | zero=>simp [phaseAt,cost];exact .nil _
 | succ n ih=>
   have ht:n<d:=by omega
   let i:Fin d:=⟨n,ht⟩
   have hp:phaseAt d (n+1)=.run i .low:=by simp [phaseAt,hn,i]
   have h:=PivotRankMask.encoded (b i) (lo i) (hi i) (segment b lo hi (n+1)++tail) none
   let a:=cfg (some (.run i .low)) none (activeWords lo (n+1)) (activeWords (fun j=>lo j+hi j) (n+1)) (segment b lo hi (n+1)++tail)
   have hr:Related (layout i) (Phase.run i) (fun _=>phaseAt d i.val)
    (PivotRankMask.cfg (some .low) none (List.replicate (lo i) false) (List.replicate (lo i+hi i) false) [] (segment b lo hi (n+1)++tail)) a:=by
     refine ⟨rfl,rfl,?_⟩
     funext j;change List.map id _=_;rw [List.map_id];cases j <;> simp [layout,slot,a,cfg,owners,activeWords,PivotRankMask.cfg,i]
   obtain ⟨s,hs,hproj,hframe⟩:=halt_to_next (layout i) (Phase.run i) (fun _=>phaseAt d i.val)
     (PivotRankMask.machine (b i)) (machine b) (fun _=>rfl) h hr
   have he:s=owners (activeWords lo n) (activeWords (fun j=>lo j+hi j) n) (segment b lo hi n++tail):=by
     funext j
     cases j with
     | rank j=>
       by_cases hj:j=i
       · subst j;have H:=congrFun hproj PivotRankMask.Bank.rank
         change (s (.rank i)).map id=[] at H;simpa [activeWords,owners,i] using H
       · have H:=hframe (.rank j) (by intro k;cases k <;> simp [layout,slot,hj])
         have hne:j.val≠n:=fun h=>hj (Fin.ext h)
         have hiff:j.val<n+1↔j.val<n:=by omega
         simpa [a,cfg,owners,activeWords,hiff] using H
     | cap j=>
       by_cases hj:j=i
       · subst j;have H:=congrFun hproj PivotRankMask.Bank.cap
         change (s (.cap i)).map id=[] at H;simpa [activeWords,owners,i] using H
       · have H:=hframe (.cap j) (by intro k;cases k <;> simp [layout,slot,hj])
         have hne:j.val≠n:=fun h=>hj (Fin.ext h)
         have hiff:j.val<n+1↔j.val<n:=by omega
         simpa [a,cfg,owners,activeWords,hiff] using H
     | rev=>
       have H:=congrFun hproj PivotRankMask.Bank.rev
       change (s .rev).map id=[] at H;simpa [owners] using H
     | out=>
       have H:=congrFun hproj PivotRankMask.Bank.out
       change (s .out).map id=PivotRankMask.word (b i) (lo i) (hi i)++(segment b lo hi (n+1)++tail) at H
       rw [segment_step b lo hi n ht];simpa [owners,List.append_assoc,i] using H
   rw [he] at hs
   rw [hp,cost_step lo hi n ht]
   exact ticks_join hs (ih (by omega))

theorem encoded {d:ℕ} (b:Fin d→Bool) (lo hi:Fin d→ℕ) (tail:List Bool):
 Ticks (TM2.step (machine b)) (cost lo hi d+1)
 (cfg (some (phaseAt d d)) none (fun i=>List.replicate (lo i) false) (fun i=>List.replicate (lo i+hi i) false) tail)
 (cfg none none (fun _=>[]) (fun _=>[]) ((List.ofFn fun i=>PivotRankMask.word (b i) (lo i) (hi i)).flatten++tail)):=by
 have h:=run b lo hi d (le_rfl) tail
 have hseg:segment b lo hi d=[]:=by unfold segment;rw [List.drop_eq_nil_iff.mpr (by simp)];rfl
 have he:segment b lo hi 0=(List.ofFn fun i=>PivotRankMask.word (b i) (lo i) (hi i)).flatten:=by simp [segment]
 rw [hseg,he] at h
 have h4:TM2.step (machine b) (cfg (some .done) none (fun _=>[]) (fun _=>[]) ((List.ofFn fun i=>PivotRankMask.word (b i) (lo i) (hi i)).flatten++tail))=
  some (cfg none none (fun _=>[]) (fun _=>[]) ((List.ofFn fun i=>PivotRankMask.word (b i) (lo i) (hi i)).flatten++tail)):=rfl
 have hw (x:Fin d→ℕ):activeWords x d=fun i=>List.replicate (x i) false:=by funext i;simp [activeWords,i.isLt]
 rw [hw,hw] at h
 simpa using ticks_join h (ticks_one h4)


open SharpSparseBases.Algorithm
variable {d:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
def ranks (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z):Fin d→ℕ:=fun i=>(rz i (z i)).val
def highs (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z):Fin d→ℕ:=fun i=>b i-ranks b rz z i-1
theorem middle_mask_exact (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z):
 (List.ofFn fun i=>PivotRankMask.word false (ranks b rz z i) (highs b rz z i)).flatten=
 GreedyBox.middleMask (fun i=>List.ofFn fun k=>(rz i).symm k) (fun i=>{z i}):=by
 unfold GreedyBox.middleMask
 congr 1
 congr 1
 funext i
 rw [show PivotRankMask.word false (ranks b rz z i) (highs b rz z i)=Bitmap.mask ({rz i (z i)}:Finset (Fin (b i))) from PivotRankMask.onehot (rz i (z i))]
 simp [Bitmap.mask,List.map_ofFn,Function.comp_def]
 funext k
 by_cases h:k=(rz i) (z i) <;> simp [Equiv.symm_apply_eq,h]
theorem encoded_middle (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z) (tail:List Bool):
 Ticks (TM2.step (machine (fun _=>false))) (cost (ranks b rz z) (highs b rz z) d+1)
 (cfg (some (phaseAt d d)) none (fun i=>List.replicate (ranks b rz z i) false) (fun i=>List.replicate (b i-1) false) tail)
 (cfg none none (fun _=>[]) (fun _=>[]) (GreedyBox.middleMask (fun i=>List.ofFn fun k=>(rz i).symm k) (fun i=>{z i})++tail)):=by
 have h:=encoded (fun _=>false) (ranks b rz z) (highs b rz z) tail
 rw [middle_mask_exact] at h
 have he:(fun i=>List.replicate (ranks b rz z i+highs b rz z i) false)=fun i=>List.replicate (b i-1) false:=by
   funext i;have H:=(rz i (z i)).isLt
   unfold highs ranks
   congr 1;omega
 rw [he] at h
 exact h
end SharpSparseBases.Algorithm.Binary.PivotRankMaskLoop

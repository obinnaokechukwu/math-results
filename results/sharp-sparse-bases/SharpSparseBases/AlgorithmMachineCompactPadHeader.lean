module
public import SharpSparseBases.AlgorithmMachineCompactPadMachine
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactPad
open Turing ConditionalTM2
variable {K:ℕ}
set_option linter.unusedTactic false
def prefixRev (k:Kind K) (xs rev:List Bool):List Bool:=
 match k with | .header _=>xs.reverse++rev | .sparse=>rev
set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem scanStep (k:Kind K) (b:Bool) (xs saved budget len raw rev out:List Bool) (v:Register):
 TM2.step machine (cfg (some (.reset k false)) v (b::xs) saved budget len raw rev out)=
 some (cfg (some (.reset k false)) (some b) xs (b::saved) (true::budget) len raw (prefixRev k [true] rev) out):=by
 cases k <;> simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,emitPrefix,prefixRev,Function.update]
 all_goals funext j;cases j <;> rfl
theorem scanEnd (k:Kind K) (saved budget len raw rev out:List Bool) (v:Register):
 TM2.step machine (cfg (some (.reset k false)) v [] saved budget len raw rev out)=
 some (cfg (some (.reset k true)) none [] saved budget len raw rev out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
set_option linter.unusedSimpArgs false in
theorem restoreStep (k:Kind K) (b:Bool) (width saved budget len raw rev out:List Bool) (v:Register):
 TM2.step machine (cfg (some (.reset k true)) v width (b::saved) budget len raw rev out)=
 some (cfg (some (.reset k true)) (some b) (b::width) saved budget len raw rev out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
 all_goals funext j;cases j <;> rfl
set_option linter.unusedSimpArgs false in
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
theorem restoreEnd (k:Kind K) (width budget len raw rev out:List Bool) (v:Register):
 TM2.step machine (cfg (some (.reset k true)) v width [] budget len raw rev out)=
 some (cfg (some (startPayload k)) none width [] budget len raw (prefixRev k [false] rev) out):=by
 cases k <;> simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,emitPrefix,prefixRev,Function.update,startPayload]
 all_goals funext j;cases j <;> rfl
theorem scanRun (k:Kind K) (xs saved budget len raw rev out:List Bool) (v:Register):
 Ticks (TM2.step machine) (xs.length+1) (cfg (some (.reset k false)) v xs saved budget len raw rev out)
 (cfg (some (.reset k true)) none [] (xs.reverse++saved) (List.replicate xs.length true++budget) len raw
  (prefixRev k (List.replicate xs.length true) rev) out):=by
 induction xs generalizing saved budget rev v with
 | nil=>cases k <;> exact ticks_one (scanEnd _ _ _ _ _ _ _ _)
 | cons b xs ih=>
   have h:=ticks_join (ticks_one (scanStep k b xs saved budget len raw rev out v))
     (ih (b::saved) (true::budget) (prefixRev k [true] rev) (some b))
   have e:List.replicate xs.length true++true::budget=List.replicate (xs.length+1) true++budget:=by rw [List.replicate_succ',List.append_assoc];rfl
   rw [e] at h
   have er:List.replicate xs.length true++true::rev=true::(List.replicate xs.length true++rev):=by
     calc
       _=List.replicate (xs.length+1) true++rev:=by rw [List.replicate_succ',List.append_assoc];rfl
       _=_:=by rw [List.replicate_succ];rfl
   cases k <;> simpa [prefixRev,List.reverse_cons,List.append_assoc,List.replicate_succ,er,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem restoreRun (k:Kind K) (width saved budget len raw rev out:List Bool) (v:Register):
 Ticks (TM2.step machine) (saved.length+1) (cfg (some (.reset k true)) v width saved budget len raw rev out)
 (cfg (some (startPayload k)) none (saved.reverse++width) [] budget len raw (prefixRev k [false] rev) out):=by
 induction saved generalizing width v with
 | nil=>exact ticks_one (restoreEnd k width budget len raw rev out v)
 | cons b bs ih=>
   simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
    ticks_join (ticks_one (restoreStep k b width bs budget len raw rev out v)) (ih (b::width) (some b))
theorem resetRun (k:Kind K) (w:ℕ) (raw rev out:List Bool) (v:Register):
 Ticks (TM2.step machine) (2*w+2) (clean (some (.reset k false)) v w raw rev out)
 (cfg (some (startPayload k)) none (List.replicate w false) [] (List.replicate w true) [] raw
   (prefixRev k (List.replicate w true++[false]) rev) out):=by
 have h1:=scanRun k (List.replicate w false) [] [] [] raw rev out v
 simp only [List.length_replicate,List.reverse_replicate,List.append_nil] at h1
 have h2:=restoreRun k [] (List.replicate w false) (List.replicate w true) [] raw
   (prefixRev k (List.replicate w true) rev) out none
 have H:=ticks_join h1 h2
 cases k <;> simpa [clean,prefixRev,List.reverse_append,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.two_mul] using H

set_option linter.unusedSimpArgs false in
theorem countStep (i:Fin K) (w:ℕ) (len raw rev out:List Bool) (v:Register):
 TM2.step machine (cfg (some (.headerCount i)) v (List.replicate w false) [] (List.replicate w true) len (true::raw) rev out)=
 some (cfg (some (.headerCount i)) (some true) (List.replicate w false) [] (List.replicate w true) (true::len) raw rev out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
 all_goals funext j;cases j <;> rfl
set_option linter.unusedSimpArgs false in
theorem countEnd (i:Fin K) (w:ℕ) (len raw rev out:List Bool) (v:Register):
 TM2.step machine (cfg (some (.headerCount i)) v (List.replicate w false) [] (List.replicate w true) len (false::raw) rev out)=
 some (cfg (some (.headerRead i)) (some false) (List.replicate w false) [] (List.replicate w true) len raw rev out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
 all_goals funext j;cases j <;> rfl
theorem countRun (i:Fin K) (w n:ℕ) (len raw rev out:List Bool) (v:Register):
 Ticks (TM2.step machine) (n+1)
 (cfg (some (.headerCount i)) v (List.replicate w false) [] (List.replicate w true) len (List.replicate n true++false::raw) rev out)
 (cfg (some (.headerRead i)) (some false) (List.replicate w false) [] (List.replicate w true) (List.replicate n true++len) raw rev out):=by
 induction n generalizing len v with
 | zero=>exact ticks_one (countEnd i w len raw rev out v)
 | succ n ih=>
   have h:=ticks_join (ticks_one (countStep i w len (List.replicate n true++false::raw) rev out v))
     (ih (true::len) (some true))
   have e:List.replicate n true++true::len=List.replicate (n+1) true++len:=by rw [List.replicate_succ',List.append_assoc];rfl
   rw [e] at h
   simpa [List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

set_option linter.unusedSimpArgs false in
theorem readStep (i:Fin K) (w B:ℕ) (len raw rev out:List Bool) (b:Bool) (v:Register):
 TM2.step machine (cfg (some (.headerRead i)) v (List.replicate w false) [] (true::List.replicate B true) (true::len) (b::raw) rev out)=
 some (cfg (some (.headerRead i)) (some b) (List.replicate w false) [] (List.replicate B true) len raw (b::rev) out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
 all_goals funext j;cases j <;> rfl
theorem readEnd (i:Fin K) (w B:ℕ) (raw rev out:List Bool) (v:Register):
 TM2.step machine (cfg (some (.headerRead i)) v (List.replicate w false) [] (List.replicate B true) [] raw rev out)=
 some (cfg (some (.headerFill i)) none (List.replicate w false) [] (List.replicate B true) [] raw rev out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
theorem readRun (i:Fin K) (w B:ℕ) (xs raw rev out:List Bool) (h:xs.length≤B) (v:Register):
 Ticks (TM2.step machine) (xs.length+1)
 (cfg (some (.headerRead i)) v (List.replicate w false) [] (List.replicate B true) (List.replicate xs.length true) (xs++raw) rev out)
 (cfg (some (.headerFill i)) none (List.replicate w false) [] (List.replicate (B-xs.length) true) [] raw (xs.reverse++rev) out):=by
 induction xs generalizing B rev v with
 | nil=>simpa using ticks_one (readEnd i w B raw rev out v)
 | cons b xs ih=>
   obtain ⟨B,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by simp at h;omega : B≠0)
   have h1:=readStep i w B (List.replicate xs.length true) (xs++raw) rev out b v
   have h2:=ih B (b::rev) (by simp at h;omega) (some b)
   simpa [List.replicate_succ,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_one h1) h2

set_option linter.unusedSimpArgs false in
theorem fillStep (i:Fin K) (w B:ℕ) (raw rev out:List Bool) (v:Register):
 TM2.step machine (cfg (some (.headerFill i)) v (List.replicate w false) [] (true::List.replicate B true) [] raw rev out)=
 some (cfg (some (.headerFill i)) (some true) (List.replicate w false) [] (List.replicate B true) [] raw (false::rev) out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
 all_goals funext j;cases j <;> rfl
theorem fillEnd (i:Fin K) (w:ℕ) (raw rev out:List Bool) (v:Register):
 TM2.step machine (cfg (some (.headerFill i)) v (List.replicate w false) [] [] [] raw rev out)=
 some (clean (some (headerAt K (i.val+1))) none w raw rev out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,clean]
theorem fillRun (i:Fin K) (w B:ℕ) (raw rev out:List Bool) (v:Register):
 Ticks (TM2.step machine) (B+1)
 (cfg (some (.headerFill i)) v (List.replicate w false) [] (List.replicate B true) [] raw rev out)
 (clean (some (headerAt K (i.val+1))) none w raw (List.replicate B false++rev) out):=by
 induction B generalizing rev v with
 | zero=>exact ticks_one (fillEnd i w raw rev out v)
 | succ B ih=>
   have h:=ticks_join (ticks_one (fillStep i w B raw rev out v)) (ih (false::rev) (some true))
   have e:List.replicate B false++false::rev=List.replicate (B+1) false++rev:=by rw [List.replicate_succ',List.append_assoc];rfl
   rw [e] at h
   simpa [List.replicate_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

theorem headerFieldRun (i:Fin K) (w:ℕ) (xs raw rev out:List Bool) (h:xs.length≤w) (v:Register):
 ∃n≤4*w+5,Ticks (TM2.step machine) n
 (clean (some (.reset (.header i) false)) v w (FieldParse.wire xs++raw) rev out)
 (clean (some (headerAt K (i.val+1))) none w raw ((FieldParse.wire (fill w xs)).reverse++rev) out):=by
 let pre:=false::(List.replicate w true++rev)
 have h1:=resetRun (.header i) w (FieldParse.wire xs++raw) rev out v
 have e:prefixRev (.header i) (List.replicate w true++[false]) rev=pre:=by simp [prefixRev,pre,List.reverse_append]
 rw [e] at h1
 simp only [FieldParse.wire,List.append_assoc,List.cons_append] at h1
 have h2:=countRun i w xs.length [] (xs++raw) pre out none
 simp only [List.append_nil] at h2
 have h3:=readRun i w w xs raw pre out h (some false)
 have h4:=fillRun i w (w-xs.length) raw (xs.reverse++pre) out none
 have e2:List.replicate (w-xs.length) false++(xs.reverse++pre)=(FieldParse.wire (fill w xs)).reverse++rev:=by
   have hlen:(fill w xs).length=w:=by simp [fill];omega
   unfold FieldParse.wire
   rw [hlen]
   simp [fill,pre,List.reverse_append,List.reverse_cons,List.append_assoc]
 rw [e2] at h4
 have H:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
 refine ⟨2*w+2+(xs.length+1)+(xs.length+1)+(w-xs.length+1),?_,?_⟩
 · omega
 · simpa only [FieldParse.wire,List.append_assoc,List.cons_append] using H
end SharpSparseBases.Algorithm.Binary.CompactPad

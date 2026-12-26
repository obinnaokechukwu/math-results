module
public import SharpSparseBases.AlgorithmMachineCompactPadHeader
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CompactPad
open Turing ConditionalTM2
variable {K:ℕ}
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false in
theorem markerStep (q yes no:Phase K) (h:machine q=copyMarker yes no) (w:ℕ) (b:Bool) (raw rev out:List Bool) (v:Register):
 TM2.step machine (clean (some q) v w (b::raw) rev out)=
 some (clean (some (if b then yes else no)) (some b) w raw (b::rev) out):=by
 cases b <;> simp [h,copyMarker,TM2.step,TM2.stepAux,go,clean,cfg,owners,Function.update]
 all_goals funext j;cases j <;> rfl

def payload (xs:List Bool):List Bool:=xs.flatMap (fun b=>[true,b])
set_option linter.unusedSimpArgs false in
theorem bitField_eq (xs:List Bool):CoeffLoad.bitField xs=payload xs++[false]:=by
 induction xs with
 | nil=>rfl
 | cons b xs ih=>simp [CoeffLoad.bitField,payload,List.flatMap_cons,ih,List.append_assoc]
theorem payload_append (xs ys:List Bool):payload (xs++ys)=payload xs++payload ys:=List.flatMap_append
set_option linter.unusedSimpArgs false in
theorem bitMarkerStep (w B:ℕ) (b:Bool) (raw rev out:List Bool) (v:Register):
 TM2.step machine (cfg (K:=K) (some .bitMarker) v (List.replicate w false) [] (List.replicate B true) [] (b::raw) rev out)=
 some (cfg (some (if b then .bit else .bitFill)) (some b) (List.replicate w false) [] (List.replicate B true) [] raw rev out):=by
 cases b <;> simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
 all_goals funext j;cases j <;> rfl

set_option linter.unusedSimpArgs false in
theorem bitStep (w B:ℕ) (b:Bool) (raw rev out:List Bool) (v:Register):
 TM2.step machine (cfg (K:=K) (some .bit) v (List.replicate w false) [] (true::List.replicate B true) [] (b::raw) rev out)=
 some (cfg (some .bitMarker) (some b) (List.replicate w false) [] (List.replicate B true) [] raw (b::true::rev) out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
 all_goals funext j;cases j <;> rfl

theorem bitsRun (w B:ℕ) (xs raw rev out:List Bool) (h:xs.length≤B) (v:Register):
 Ticks (TM2.step machine) (2*xs.length+1)
 (cfg (K:=K) (some .bitMarker) v (List.replicate w false) [] (List.replicate B true) [] (CoeffLoad.bitField xs++raw) rev out)
 (cfg (some .bitFill) (some false) (List.replicate w false) [] (List.replicate (B-xs.length) true) [] raw ((payload xs).reverse++rev) out):=by
 induction xs generalizing B rev v with
 | nil=>simpa [CoeffLoad.bitField,payload] using ticks_one (bitMarkerStep (K:=K) w B false raw rev out v)
 | cons b xs ih=>
   obtain ⟨B,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by simp at h;omega : B≠0)
   have h1:=bitMarkerStep (K:=K) w (B+1) true (b::(CoeffLoad.bitField xs++raw)) rev out v
   have h2:=bitStep (K:=K) w B b (CoeffLoad.bitField xs++raw) rev out (some true)
   have h3:=ih B (b::true::rev) (by simp at h;omega) (some b)
   simpa [CoeffLoad.bitField,payload,List.reverse_append,List.replicate_succ,List.append_assoc,Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
      using ticks_join (ticks_join (ticks_one h1) (ticks_one h2)) h3

set_option linter.unusedSimpArgs false in
theorem bitFillStep (w B:ℕ) (raw rev out:List Bool) (v:Register):
 TM2.step machine (cfg (K:=K) (some .bitFill) v (List.replicate w false) [] (true::List.replicate B true) [] raw rev out)=
 some (cfg (some .bitFill) (some true) (List.replicate w false) [] (List.replicate B true) [] raw (false::true::rev) out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
 all_goals funext j;cases j <;> rfl
set_option linter.unusedSimpArgs false in
theorem bitFillEnd (w:ℕ) (raw rev out:List Bool) (v:Register):
 TM2.step machine (cfg (K:=K) (some .bitFill) v (List.replicate w false) [] [] [] raw rev out)=
 some (clean (some .coord) none w raw (false::rev) out):=by
 simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,clean,Function.update]
 all_goals funext j;cases j <;> rfl
theorem bitFillRun (w B:ℕ) (raw rev out:List Bool) (v:Register):
 Ticks (TM2.step machine) (B+1)
 (cfg (K:=K) (some .bitFill) v (List.replicate w false) [] (List.replicate B true) [] raw rev out)
 (clean (some .coord) none w raw ((CoeffLoad.bitField (List.replicate B false)).reverse++rev) out):=by
 induction B generalizing rev v with
 | zero=>simpa [CoeffLoad.bitField] using ticks_one (bitFillEnd (K:=K) w raw rev out v)
 | succ B ih=>
   have h:=ticks_join (ticks_one (bitFillStep (K:=K) w B raw rev out v)) (ih (false::true::rev) (some true))
   simpa [CoeffLoad.bitField,List.reverse_cons,List.replicate_succ,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem coordRun (w:ℕ) (xs raw rev out:List Bool) (h:xs.length≤w) (v:Register):
 ∃n≤4*w+6,Ticks (TM2.step machine) n (clean (K:=K) (some .coord) v w (true::(CoeffLoad.bitField xs++raw)) rev out)
 (clean (some .coord) none w raw ((true::CoeffLoad.bitField (fill w xs)).reverse++rev) out):=by
 have h1:=ticks_one (markerStep (K:=K) .coord (.reset .sparse false) .cell rfl w true (CoeffLoad.bitField xs++raw) rev out v)
 have h2:=resetRun (K:=K) .sparse w (CoeffLoad.bitField xs++raw) (true::rev) out (some true)
 have h3:=bitsRun (K:=K) w w xs raw (true::rev) out h none
 have h4:=bitFillRun (K:=K) w (w-xs.length) raw ((payload xs).reverse++true::rev) out (some false)
 have e:(CoeffLoad.bitField (List.replicate (w-xs.length) false)).reverse++((payload xs).reverse++true::rev)=
    (true::CoeffLoad.bitField (fill w xs)).reverse++rev:=by
    rw [bitField_eq,bitField_eq,fill,payload_append]
    simp [List.reverse_append,List.reverse_cons,List.append_assoc]
 rw [e] at h4
 have H:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
 refine ⟨_,?_,H⟩
 omega

end SharpSparseBases.Algorithm.Binary.CompactPad

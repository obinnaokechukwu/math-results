module
public import SharpSparseBases.AlgorithmMachineTwoCompletionCompare

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoCompletionCompare
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
set_option linter.unusedSimpArgs false
theorem old_count (old new flag:List Bool):
    Ticks (TM2.step machine) (2*old.length+3)
      (cfg (some (.count false (.read false))) none old new [] [] flag [])
      (cfg (some (.count true (.read false))) none old new (List.replicate (ResidualUnary.ones old) true) [] flag []):=by
  apply stage (countLayout false) (Phase.count false) (.count true (.read false)) ResidualUnary.machine (fun _=>rfl)
    (ResidualUnary.encoded_count old)
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,countLayout,countSlot,cfg,owners,ResidualUnary.cfg,MaskCount.cfg,MaskCount.owners]
  · funext j;cases j <;> simp [project,countLayout,countSlot,owners,MaskCount.owners]
  · intro j hj;cases j with
    | count b=>cases b <;> first | rfl | exact (hj .count rfl).elim
    | mask b=>cases b <;> rfl
    | _=>rfl
theorem new_count (old new cOld flag:List Bool):
    Ticks (TM2.step machine) (2*new.length+3)
      (cfg (some (.count true (.read false))) none old new cOld [] flag [])
      (cfg (some .compare) none old new cOld (List.replicate (ResidualUnary.ones new) true) flag []):=by
  apply stage (countLayout true) (Phase.count true) .compare ResidualUnary.machine (fun _=>rfl)
    (ResidualUnary.encoded_count new)
  · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> simp [project,countLayout,countSlot,cfg,owners,ResidualUnary.cfg,MaskCount.cfg,MaskCount.owners]
  · funext j;cases j <;> simp [project,countLayout,countSlot,owners,MaskCount.owners]
  · intro j hj;cases j with
    | count b=>cases b <;> first | rfl | exact (hj .count rfl).elim
    | mask b=>cases b <;> rfl
    | _=>rfl
def remaining (new:Bool) (cs:List Bool):List Bool×List Bool:=
  if new then ([],cs) else (cs,[])
theorem drain_run (sel win:Bool) (cs old new flag:List Bool) (v:Register):
    Ticks (TM2.step machine) (cs.length+1)
      (cfg (some (.drain sel win)) v old new (remaining sel cs).1 (remaining sel cs).2 flag [])
      (cfg (some (.choose win)) none old new [] [] flag []):=by
  induction cs generalizing v with
  | nil=>
    cases sel <;> apply ticks_one <;> simp [remaining,machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
  | cons c cs ih=>
    have h:TM2.step machine
        (cfg (some (.drain sel win)) v old new (remaining sel (c::cs)).1 (remaining sel (c::cs)).2 flag [])=
      some (cfg (some (.drain sel win)) (some c) old new (remaining sel cs).1 (remaining sel cs).2 flag []):=by
      cases sel <;> simp [remaining,machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update] <;>
        (funext j;cases j <;> first | rfl | cases ‹Bool› <;> rfl)
    exact Ticks.cons h (ih (some c))
theorem compare_run (a b:ℕ) (old new flag:List Bool) (v:Register):
    ∃ n≤a+b+2,Ticks (TM2.step machine) n
      (cfg (some .compare) v old new (List.replicate a true) (List.replicate b true) flag [])
      (cfg (some (.choose (decide (b<a)))) none old new [] [] flag []):=by
  induction a generalizing b v with
  | zero=>
    cases b with
    | zero=>
      refine ⟨1,by omega,?_⟩
      apply ticks_one
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update]
      funext j;cases j <;> first | rfl | cases ‹Bool› <;> rfl
    | succ b=>
      have h:TM2.step machine (cfg (some .compare) v old new [] (List.replicate (b+1) true) flag [])=
        some (cfg (some (.drain true false)) (some true) old new [] (List.replicate b true) flag []):=by
        simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,List.replicate_succ]
        funext j;cases j <;> first | rfl | cases ‹Bool› <;> rfl
      have h2:=drain_run true false (List.replicate b true) old new flag (some true)
      refine ⟨1+b+1,by omega,?_⟩
      simpa [remaining,Nat.add_assoc] using ticks_join (ticks_one h) h2
  | succ a ih=>
    cases b with
    | zero=>
      have h:TM2.step machine (cfg (some .compare) v old new (List.replicate (a+1) true) [] flag [])=
        some (cfg (some (.drain false true)) none old new (List.replicate a true) [] flag []):=by
        simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,List.replicate_succ]
        funext j;cases j <;> first | rfl | cases ‹Bool› <;> rfl
      have h2:=drain_run false true (List.replicate a true) old new flag none
      refine ⟨1+a+1,by omega,?_⟩
      simpa [remaining,Nat.add_assoc] using ticks_join (ticks_one h) h2
    | succ b=>
      have h:TM2.step machine (cfg (some .compare) v old new (List.replicate (a+1) true) (List.replicate (b+1) true) flag [])=
        some (cfg (some .compare) (some true) old new (List.replicate a true) (List.replicate b true) flag []):=by
        simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,List.replicate_succ]
        funext j;cases j <;> first | rfl | cases ‹Bool› <;> rfl
      obtain ⟨n,hn,h2⟩:=ih b (some true)
      exact ⟨1+n,by omega,by simpa using ticks_join (ticks_one h) h2⟩
theorem pick_stage (cheaper valid:Bool) (old new:List Bool):
    let win:=cheaper || !valid
    let chosen:=if win then new else old
    Ticks (TM2.step machine) (2*chosen.length+5)
      (cfg (some (.choose cheaper)) none old new [] [] [valid] [])
      (cfg none none old new [] [] [] chosen):=by
  intro win chosen
  have h1:TM2.step machine (cfg (some (.choose cheaper)) none old new [] [] [valid] [])=
      some (cfg (some (.copy win .take)) (some valid) old new [] [] [] []):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners,go,Function.update,win]
    funext j;cases j <;> first | rfl | cases ‹Bool› <;> rfl
  have h2:=CompactCopy.encoded_copy chosen [] (some valid)
  simp only [List.append_nil] at h2
  have h3:Ticks (TM2.step machine) (2*chosen.length+3)
      (cfg (some (.copy win .take)) (some valid) old new [] [] [] [])
      (cfg (some .done) none old new [] [] [] chosen):=by
    apply stage (copyLayout win) (Phase.copy win) .done CompactCopy.machine (fun _=>rfl) h2
    · refine ⟨rfl,rfl,?_⟩;funext j;cases j <;> cases hw:win <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,chosen,hw]
    · funext j;cases j <;> cases hw:win <;> simp [project,copyLayout,copySlot,owners,CompactCopy.owners,chosen,hw]
    · intro j hj;cases j with
    | output=>exact (hj .out rfl).elim
    | mask b=>cases b <;> rfl
    | count b=>cases b <;> rfl
    | _=>rfl
  have h4:Ticks (TM2.step machine) 1 (cfg (some .done) none old new [] [] [] chosen)
      (cfg none none old new [] [] [] chosen):=ticks_one rfl
  convert ticks_join (ticks_join (ticks_one h1) h3) h4 using 1
  omega
def choose (valid:Bool) (old new:List Bool):List Bool:=
  if valid && decide (ResidualUnary.ones old≤ResidualUnary.ones new) then old else new
theorem ones_le_length (xs:List Bool):ResidualUnary.ones xs≤xs.length:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases x <;> simp [ResidualUnary.ones,MaskCount.ones_cons] at * <;> omega
theorem encoded (valid:Bool) (old new:List Bool):
    ∃ n≤5*(old.length+new.length)+13,Ticks (TM2.step machine) n
      (cfg (some (.count false (.read false))) none old new [] [] [valid] [])
      (cfg none none old new [] [] [] (choose valid old new)):=by
  have h1:=old_count old new [valid]
  have h2:=new_count old new (List.replicate (ResidualUnary.ones old) true) [valid]
  obtain ⟨n,hn,h3⟩:=compare_run (ResidualUnary.ones old) (ResidualUnary.ones new) old new [valid] none
  have h4:=pick_stage (decide (ResidualUnary.ones new<ResidualUnary.ones old)) valid old new
  have e:(if decide (ResidualUnary.ones new<ResidualUnary.ones old) || !valid then new else old)=choose valid old new:=by
    cases valid
    · simp [choose]
    · by_cases h:ResidualUnary.ones new<ResidualUnary.ones old
      · simp [choose,h,not_le.mpr h]
      · simp [choose,h,le_of_not_gt h]
  simp only at h4
  rw [e] at h4
  refine ⟨(2*old.length+3)+(2*new.length+3)+n+(2*(choose valid old new).length+5),?_,?_⟩
  · have ha:=ones_le_length old
    have hb:=ones_le_length new
    have hc:(choose valid old new).length≤old.length+new.length:=by unfold choose;split <;> omega
    omega
  · exact ticks_join (ticks_join (ticks_join h1 h2) h3) h4
end SharpSparseBases.Algorithm.Binary.TwoCompletionCompare

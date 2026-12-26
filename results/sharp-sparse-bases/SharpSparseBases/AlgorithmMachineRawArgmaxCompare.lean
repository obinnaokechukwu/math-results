module
public import SharpSparseBases.AlgorithmMachineRawArgmaxStages

/-! Actual stable comparison and losing token retirement, preserving the
winning pair and token in its original slot. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawArgmax
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
set_option synthInstance.maxSize 1000

def compareNext (side:Bool) (r:Register):Phase:=.retire side (r.getD false)
theorem compare_stage (side:Bool) (w np nn op on:ℕ) (den stream nt ot:List Bool)
    (h₁:np+on<2^w) (h₂:op+nn<2^w):
    let keepOld:=decide (np+on≤op+nn)
    ∃ n≤38*w+45,Ticks (TM2.step machine) n
      (active (.compareReset side) (some false)
        (paired side (bits w 0) den stream (bits w np) (bits w nn) (bits w op) (bits w on) nt ot))
      (active (.retire side keepOld) (some keepOld)
        (paired side (bits w 0) den stream
          (if keepOld then [] else bits w np) (if keepOld then [] else bits w nn)
          (if keepOld then bits w op else []) (if keepOld then bits w on else []) nt ot)) := by
  intro keepOld
  let s:=paired side (bits w 0) den stream (bits w np) (bits w nn) (bits w op) (bits w on) nt ot
  have hreset:TM2.step machine (active (.compareReset side) (some false) s)=
      some (active (.compare side (.compare (.copy .a (.read false)))) none s):=rfl
  obtain ⟨n,hn,ht⟩:=CrossSumChoose.encoded_choose_halt w np nn op on h₁ h₂
  have hrel:Related (cmpLayout side) (Phase.compare side) (compareNext side)
      (CrossSumChoose.input w np nn op on)
      (active (.compare side (.compare (.copy .a (.read false)))) none s) := by
    exact ⟨rfl,rfl,paired_cmp _ _ _ _ _ _ _ _ _ _⟩
  obtain ⟨u,hu,hv,hf⟩:=halt_to_next (cmpLayout side) (Phase.compare side) (compareNext side)
    CrossSumChoose.machine machine (fun _=>rfl) ht hrel
  have he:=paired_cmp_frame side (bits w 0) den stream (bits w np) (bits w nn) (bits w op) (bits w on) nt ot
    (if keepOld then [] else bits w np) (if keepOld then [] else bits w nn)
    (if keepOld then bits w op else []) (if keepOld then bits w on else []) u hv hf
  rw [he] at hu
  exact ⟨1+n,by omega,ticks_join (ticks_one hreset) hu⟩

def loserToken (side keepOld:Bool):Bank:=.token (if keepOld then side else !side)
set_option linter.unusedSimpArgs false in
theorem retire_word (side keepOld:Bool) (s:∀ k:Bank,List (Alphabet k)) (r:Register):
    Ticks (TM2.step machine) ((s (loserToken side keepOld)).length+1)
      (active (.retire side keepOld) r s)
      (active (.next (nextSide side keepOld) true) none (Function.update s (loserToken side keepOld) [])) := by
  generalize hL:s (loserToken side keepOld)=L
  induction L generalizing s r with
  | nil=>
    have he:Function.update s (loserToken side keepOld) []=s:=by
      funext j;by_cases h:j=loserToken side keepOld
      · subst j;simp [hL]
      · exact Function.update_of_ne h _ _
    rw [he]
    exact ticks_one (by simp [machine,go,active,TM2.step,TM2.stepAux,loserToken,(show s (.token (if keepOld then side else !side)) = [] from hL),show Function.update s (.token (if keepOld then side else !side)) []=s from he])
  | cons x xs ih=>
    have h₁:TM2.step machine (active (.retire side keepOld) r s)=
      some (active (.retire side keepOld) (some x) (Function.update s (loserToken side keepOld) xs)):=by
      simp [machine,go,active,TM2.step,TM2.stepAux,loserToken,(show s (.token (if keepOld then side else !side)) = x::xs from hL)]
    have h₂:=ih (Function.update s (loserToken side keepOld) xs) (some x) (by simp)
    simpa [Function.update_idem] using Ticks.cons h₁ h₂
theorem retire_stage (side keepOld:Bool) (z den stream np nn op on nt ot:List Bool):
    Ticks (TM2.step machine) ((if keepOld then nt.length else ot.length)+1)
      (active (.retire side keepOld) (some keepOld)
        (paired side z den stream (if keepOld then [] else np) (if keepOld then [] else nn)
          (if keepOld then op else []) (if keepOld then on else []) nt ot))
      (active (.next (nextSide side keepOld) true) none
        (paired (nextSide side keepOld) z den stream [] []
          (if keepOld then op else np) (if keepOld then on else nn) [] (if keepOld then ot else nt))) := by
  let s:=paired side z den stream (if keepOld then [] else np) (if keepOld then [] else nn)
    (if keepOld then op else []) (if keepOld then on else []) nt ot
  have hs := retire_word side keepOld s (some keepOld)
  have hl:(s (loserToken side keepOld)).length=(if keepOld then nt.length else ot.length):=by
    cases side <;> cases keepOld <;> rfl
  rw [hl] at hs
  have he:Function.update s (loserToken side keepOld) []=
      paired (nextSide side keepOld) z den stream [] []
        (if keepOld then op else np) (if keepOld then on else nn) [] (if keepOld then ot else nt):=by
    funext k
    cases side <;> cases keepOld <;> cases k with
    | token b=>cases b <;> rfl
    | _=>rfl
  rw [he] at hs
  exact hs

end SharpSparseBases.Algorithm.Binary.RawArgmax

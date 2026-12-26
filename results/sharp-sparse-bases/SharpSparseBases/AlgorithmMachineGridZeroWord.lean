module
public import SharpSparseBases.AlgorithmMachineReverseMove
public import SharpSparseBases.AlgorithmMachineBinaryWord

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridZeroWord
open Turing ConditionalTM2 CountedStackCompiler
inductive Bank | word | work deriving DecidableEq,Fintype,Repr
inductive Phase | scan (ok:Bool) | restore (ok:Bool) | done (ok:Bool)
deriving DecidableEq,Fintype,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def machine:Phase→Stmt
  | .scan ok=>.pop .word (fun _ x=>x) (.branch Option.isSome
      (.push .work (fun r=>r.getD false) (.goto fun r=>.scan (ok && !(r.getD false))))
      (.goto fun _=>.restore ok))
  | .restore ok=>.pop .work (fun _ x=>x) (.branch Option.isSome
      (.push .word (fun r=>r.getD false) (.goto fun _=>.restore ok)) (.goto fun _=>.done ok))
  | .done ok=>.load (fun _=>some ok) .halt
def owners (xs ys:List Bool):Bank→List Bool
  | .word=>xs | .work=>ys
def cfg (p:Option Phase) (r:Reg) (xs ys:List Bool):Cfg:=⟨p,r,owners xs ys⟩

theorem scan_run (xs ys:List Bool) (ok:Bool) (r:Reg):
    Ticks (TM2.step machine) (xs.length+1) (cfg (some (.scan ok)) r xs ys)
      (cfg (some (.restore (ok && xs.all (! ·)))) none [] (xs.reverse++ys)):=by
  induction xs generalizing ys ok r with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners]
  | cons a xs ih=>
    have hh:TM2.step machine (cfg (some (.scan ok)) r (a::xs) ys)=
      some (cfg (some (.scan (ok && !a))) (some a) xs (a::ys)):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners]
      funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Bool.and_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using
      ticks_join (ticks_one hh) (ih (a::ys) (ok && !a) (some a))

theorem restore_run (xs ys:List Bool) (ok:Bool) (r:Reg):
    Ticks (TM2.step machine) (ys.length+2) (cfg (some (.restore ok)) r xs ys)
      (cfg none (some ok) (ys.reverse++xs) []):=by
  induction ys generalizing xs r with
  | nil=>
    have hh:TM2.step machine (cfg (some (.restore ok)) r xs [])=some (cfg (some (.done ok)) none xs []):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners]
    have hh':TM2.step machine (cfg (some (.done ok)) none xs [])=some (cfg none (some ok) xs []):=rfl
    simpa using ticks_join (ticks_one hh) (ticks_one hh')
  | cons a ys ih=>
    have hh:TM2.step machine (cfg (some (.restore ok)) r xs (a::ys))=
      some (cfg (some (.restore ok)) (some a) (a::xs) ys):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners]
      funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ticks_join (ticks_one hh) (ih (a::xs) (some a))

theorem all_zero_value (xs:List Bool):xs.all (! ·)=decide (value xs=0):=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>cases a <;> simp [value,ih]

theorem encoded (w n:ℕ) (h:n<2^w) (r:Reg):
    Ticks (TM2.step machine) (2*w+3)
      (cfg (some (.scan true)) r (bits w n) [])
      (cfg none (some (decide (n=0))) (bits w n) []):=by
  have h₁:=scan_run (bits w n) [] true r
  simp only [bits_length,Bool.true_and,List.append_nil,all_zero_value,value_bits h] at h₁
  have h₂:=restore_run [] (bits w n).reverse (decide (n=0)) none
  simp only [List.length_reverse,bits_length,List.reverse_reverse,List.append_nil] at h₂
  convert ticks_join h₁ h₂ using 1
  omega
end SharpSparseBases.Algorithm.Binary.GridZeroWord

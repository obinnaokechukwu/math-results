module
public import SharpSparseBases.AlgorithmMachinePrefixMask

/-! Actual row/target cover: OR of literal selected-column, row and
marked-column memberships. Paid scans consume the two extracted row
copies, restore the original selected mask, emit a finite truth bit. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RowCoverIntersect
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | selected | row | mark | saved deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | selected (hit:Bool) | row (hit a:Bool) | mark (hit a b:Bool)
  | restore (hit:Bool) | emit (hit:Bool) | done | error deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .selected h=>.pop .selected (fun _ x=>x) (.branch Option.isSome
      (.push .saved (fun x=>x.getD false) (.goto fun x=>.row h (x.getD false))) (go (.restore h)))
  | .row h a=>.pop .row (fun _ x=>x) (.goto fun | some b=>.mark h a b | none=>.error)
  | .mark h a b=>.pop .mark (fun _ x=>x) (.goto fun | some c=>.selected (h || (a && b && c)) | none=>.error)
  | .restore h=>.pop .saved (fun _ x=>x) (.branch Option.isSome
      (.push .selected (fun x=>x.getD false) (go (.restore h))) (go (.emit h)))
  | .emit h=>.load (fun _=>some h) (go .done)
  | .done | .error=>.halt
def owners (s r m saved:List Bool):∀ k:Bank,List (Alphabet k)
  | .selected=>s | .row=>r | .mark=>m | .saved=>saved
def cfg (p:Option Phase) (v:Register) (s r m saved:List Bool):Cfg:=⟨p,v,owners s r m saved⟩
def hit (s r m:List Bool):Bool:=
  (List.zipWith (fun a b=>a && b) (List.zipWith (·&&·) s r) m).any id
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by cases p <;> decide +revert
set_option linter.unusedSimpArgs false in
theorem scan (s row mark saved:List Bool) (h:Bool) (r:Register)
    (hr:s.length=row.length) (hm:s.length=mark.length):
    ∃ v,Ticks (TM2.step machine) (3*s.length)
      (cfg (some (.selected h)) r s row mark saved)
      (cfg (some (.selected (h||hit s row mark))) v [] [] [] (s.reverse++saved)) := by
  induction s generalizing row mark saved h r with
  | nil=>
    cases row <;> cases mark <;> simp_all [hit]
    exact ⟨r,.nil _⟩
  | cons a s ih=>
    cases row with
    | nil=>simp at hr
    | cons b row=>
      cases mark with
      | nil=>simp at hm
      | cons c mark=>
        have hR:s.length=row.length:=by simpa using hr
        have hM:s.length=mark.length:=by simpa using hm
        have h₁:TM2.step machine (cfg (some (.selected h)) r (a::s) (b::row) (c::mark) saved)=
          some (cfg (some (.row h a)) (some a) s (b::row) (c::mark) (a::saved)):=by
          simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,Function.update]
          funext k;cases k <;> rfl
        have h₂:TM2.step machine (cfg (some (.row h a)) (some a) s (b::row) (c::mark) (a::saved))=
          some (cfg (some (.mark h a b)) (some b) s row (c::mark) (a::saved)):=by
          simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,Function.update]
          funext k;cases k <;> rfl
        have h₃:TM2.step machine (cfg (some (.mark h a b)) (some b) s row (c::mark) (a::saved))=
          some (cfg (some (.selected (h||(a&&b&&c)))) (some c) s row mark (a::saved)):=by
          simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,Function.update]
          funext k;cases k <;> rfl
        obtain ⟨v,ht⟩:=ih row mark (a::saved) (h||(a&&b&&c)) (some c) hR hM
        refine ⟨v,?_⟩
        simpa [hit,List.reverse_cons,List.append_assoc,Bool.or_assoc,Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
          ticks_join (ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) (ticks_one h₃)) ht
set_option linter.unusedSimpArgs false in
theorem restore (saved s:List Bool) (h:Bool) (r:Register):
    Ticks (TM2.step machine) (saved.length+3) (cfg (some (.restore h)) r s [] [] saved)
      (cfg none (some h) (saved.reverse++s) [] [] []) := by
  induction saved generalizing s r with
  | nil=>
    have h₁:TM2.step machine (cfg (some (.restore h)) r s [] [] [])=some (cfg (some (.emit h)) none s [] [] []):=by
      simp [machine,cfg,owners,go,TM2.step,TM2.stepAux]
    have h₂:TM2.step machine (cfg (some (.emit h)) none s [] [] [])=some (cfg (some .done) (some h) s [] [] []):=rfl
    exact Ticks.cons h₁ (Ticks.cons h₂ (ticks_one (by rfl)))
  | cons a saved ih=>
    have h₁:TM2.step machine (cfg (some (.restore h)) r s [] [] (a::saved))=
      some (cfg (some (.restore h)) (some a) (a::s) [] [] saved):=by
      simp [machine,cfg,owners,go,TM2.step,TM2.stepAux,Function.update]
      funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      Ticks.cons h₁ (ih (a::s) (some a))
theorem encoded (s row mark:List Bool) (r:Register) (hr:s.length=row.length) (hm:s.length=mark.length):
    Ticks (TM2.step machine) (4*s.length+4) (cfg (some (.selected false)) r s row mark [])
      (cfg none (some (hit s row mark)) s [] [] []) := by
  obtain ⟨v,ht⟩:=scan s row mark [] false r hr hm
  simp only [Bool.false_or,List.append_nil] at ht
  have h₁:TM2.step machine (cfg (some (.selected (hit s row mark))) v [] [] [] s.reverse)=
    some (cfg (some (.restore (hit s row mark))) none [] [] [] s.reverse):=by
      simp [machine,cfg,owners,go,TM2.step,TM2.stepAux]
  have h₂:=restore s.reverse [] (hit s row mark) none
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₂
  have hh:=ticks_join (ticks_join ht (ticks_one h₁)) h₂
  convert hh using 1;omega

end SharpSparseBases.Algorithm.Binary.RowCoverIntersect

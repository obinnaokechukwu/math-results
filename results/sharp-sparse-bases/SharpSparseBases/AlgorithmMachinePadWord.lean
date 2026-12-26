module
public import SharpSparseBases.AlgorithmMachineBaseRow

/-! # Paid zero extension of an actual binary word.
Low-endian input word is reversed into a scratch stack; unary padding
tokens emit high-order zero bits; the word is restored onto those bits.
The original input and padding owners are consumed, no free copying. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PadWord
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

theorem bits_pad (w p x : ℕ) (hx : x<2^w) :
    bits (w+p) x=bits w x++List.replicate p false := by
  induction w generalizing x with
  | zero=>
    have h : x=0 := by simp at hx;omega
    subst x
    simp [bits,RowLoop.bits_zero,RowLoop.zeroWord]
  | succ w ih=>
    rw [show w+1+p=(w+p)+1 by omega]
    have hx' : x/2<2^w := by rw [pow_succ] at hx;omega
    simp only [bits,List.cons_append,List.cons.injEq,true_and]
    exact ih _ hx'

inductive Bank | word | count | temp | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | take | zeros | restore | done
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .take=>.pop .word (fun _ x=>x) (.branch Option.isSome
      (.push .temp (fun x=>x.getD false) (go .take)) (go .zeros))
  | .zeros=>.pop .count (fun _ x=>x) (.branch Option.isSome
      (.push .out (fun _=>false) (go .zeros)) (go .restore))
  | .restore=>.pop .temp (fun _ x=>x) (.branch Option.isSome
      (.push .out (fun x=>x.getD false) (go .restore)) (go .done))
  | .done=>.halt
def owners (word count temp out : List Bool) : ∀ b,List (Alphabet b)
  | .word=>word | .count=>count | .temp=>temp | .out=>out
def cfg (p : Option Phase) (r : Register) (word count temp out : List Bool) : Cfg :=
  ⟨p,r,owners word count temp out⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by cases p <;> decide

set_option linter.unusedSimpArgs false in
theorem takeRun (word count temp out : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) word.length (cfg (some .take) r word count temp out)
      (cfg (some .take) r' [] count (word.reverse++temp) out) := by
  induction word generalizing temp r with
  | nil=>exact ⟨r, .nil _⟩
  | cons a word ih=>
    have h : TM2.step machine (cfg (some .take) r (a::word) count temp out)=
        some (cfg (some .take) (some a) word count (a::temp) out) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
      funext k
      cases k <;> rfl
    obtain ⟨r',ht⟩:=ih (a::temp) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h ht⟩

set_option linter.unusedSimpArgs false in
theorem zerosRun (n : ℕ) (temp out : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) n (cfg (some .zeros) r [] (List.replicate n false) temp out)
      (cfg (some .zeros) r' [] [] temp (List.replicate n false++out)) := by
  induction n generalizing r out with
  | zero=>exact ⟨r, .nil _⟩
  | succ n ih=>
    have h : TM2.step machine (cfg (some .zeros) r [] (false::List.replicate n false) temp out)=
        some (cfg (some .zeros) (some false) [] (List.replicate n false) temp (false::out)) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
      funext k
      cases k <;> rfl
    obtain ⟨r',ht⟩:=ih (false::out) (some false)
    have he : List.replicate n false++false::out=List.replicate (n+1) false++out := by
      change List.replicate n false++([false]++out)=_
      rw [←List.append_assoc]
      change (List.replicate n false++List.replicate 1 false)++out=_
      rw [←List.replicate_add]
    exact ⟨r',by simpa only [he,List.replicate_succ] using Ticks.cons h ht⟩

set_option linter.unusedSimpArgs false in
theorem restoreRun (temp out : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) temp.length (cfg (some .restore) r [] [] temp out)
      (cfg (some .restore) r' [] [] [] (temp.reverse++out)) := by
  induction temp generalizing out r with
  | nil=>exact ⟨r,.nil _⟩
  | cons a temp ih=>
    have h : TM2.step machine (cfg (some .restore) r [] [] (a::temp) out)=
        some (cfg (some .restore) (some a) [] [] temp (a::out)) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
      funext k
      cases k <;> rfl
    obtain ⟨r',ht⟩:=ih (a::out) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h ht⟩

set_option linter.unusedSimpArgs false in
theorem encoded (w p x : ℕ) (hx : x<2^w) (r : Register) :
    Ticks (TM2.step machine) (2*w+p+4)
      (cfg (some .take) r (bits w x) (List.replicate p false) [] [])
      (cfg none none [] [] [] (bits (w+p) x)) := by
  let word:=bits w x
  obtain ⟨r₁,h₁⟩:=takeRun word (List.replicate p false) [] [] r
  simp only [List.append_nil] at h₁
  have h₂ : TM2.step machine (cfg (some .take) r₁ [] (List.replicate p false) word.reverse [])=
      some (cfg (some .zeros) none [] (List.replicate p false) word.reverse []) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  obtain ⟨r₃,h₃⟩:=zerosRun p word.reverse [] none
  simp only [List.append_nil] at h₃
  have h₄ : TM2.step machine (cfg (some .zeros) r₃ [] [] word.reverse (List.replicate p false))=
      some (cfg (some .restore) none [] [] word.reverse (List.replicate p false)) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  obtain ⟨r₅,h₅⟩:=restoreRun word.reverse (List.replicate p false) none
  simp only [List.reverse_reverse,List.length_reverse] at h₅
  have h₆ : TM2.step machine (cfg (some .restore) r₅ [] [] [] (word++List.replicate p false))=
      some (cfg (some .done) none [] [] [] (word++List.replicate p false)) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  have h₇ : TM2.step machine (cfg (some .done) none [] [] [] (word++List.replicate p false))=
      some (cfg none none [] [] [] (word++List.replicate p false)) := rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) h₃)
    (ticks_one h₄)) h₅) (ticks_one h₆)) (ticks_one h₇)
  rw [bits_pad w p x hx]
  have hlen : word.length=w:=bits_length _ _
  rw [hlen] at ht
  rw [show 2*w+p+4=w+1+p+1+w+1+1 by omega]
  exact ht

end SharpSparseBases.Algorithm.Binary.PadWord

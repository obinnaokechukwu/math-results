module
public import SharpSparseBases.AlgorithmMachineBaseRow

/-! # Paid retirement and accumulator move after a score term.
Only physically occupied retired banks are drained. The output word
moves through scratch, then into the now-empty source running owner.
This makes the exact same banks reusable for the next coefficient term. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ScoreRetire
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | row | zero | factor | table | result | running | temp
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | clear (i : Fin 4) | take | restore | done
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def slot (i : Fin 4) : Bank := ![.row,.zero,.factor,.table] i
def next (i : Fin 4) : Phase := if h:i.val+1<4 then .clear ⟨i.val+1,h⟩ else .take
def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .clear i=>.pop (slot i) (fun _ x=>x) (.branch Option.isSome (go (.clear i)) (go (next i)))
  | .take=>.pop .result (fun _ x=>x) (.branch Option.isSome
      (.push .temp (fun x=>x.getD false) (go .take)) (go .restore))
  | .restore=>.pop .temp (fun _ x=>x) (.branch Option.isSome
      (.push .running (fun x=>x.getD false) (go .restore)) (go .done))
  | .done=>.halt
def owners (row zero factor table result running temp : List Bool) : ∀ b,List (Alphabet b)
  | .row=>row | .zero=>zero | .factor=>factor | .table=>table | .result=>result
  | .running=>running | .temp=>temp
def active (p : Phase) (r : Register) (s : ∀ b,List (Alphabet b)) : Cfg := ⟨some p,r,s⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by cases p <;> decide +revert
private theorem clearStep (i : Fin 4) (s : ∀ b,List (Alphabet b)) (x : Bool) (xs : List Bool)
    (r : Register) (h : s (slot i)=x::xs) :
    TM2.step machine (active (.clear i) r s)=
      some (active (.clear i) (some x) (Function.update s (slot i) xs)) := by
  simp [TM2.step,TM2.stepAux,machine,active,h,go]
private theorem clearEnd (i : Fin 4) (s : ∀ b,List (Alphabet b)) (r : Register)
    (h : s (slot i)=[]) :
    TM2.step machine (active (.clear i) r s)=some (active (next i) none s) := by
  simp [TM2.step,TM2.stepAux,machine,active,h,go]

theorem clear_one (i : Fin 4) (s : ∀ b,List (Alphabet b)) (r : Register) :
    Ticks (TM2.step machine) ((s (slot i)).length+1) (active (.clear i) r s)
      (active (next i) none (Function.update s (slot i) [])) := by
  generalize hL : s (slot i)=L
  induction L generalizing s r with
  | nil=>
    have hs : Function.update s (slot i) []=s := by
      funext k
      by_cases hk:k=slot i
      · subst k;simp [hL]
      · simp [Function.update_of_ne hk]
    rw [hs]
    exact ticks_one (clearEnd i s r hL)
  | cons x xs ih=>
    have h₁:=clearStep i s x xs r hL
    have h₂:=ih (Function.update s (slot i) xs) (some x) (by simp)
    simpa [Function.update_idem] using Ticks.cons h₁ h₂

theorem clear_all (row zero factor table result : List Bool) (r : Register) :
    Ticks (TM2.step machine) (row.length+zero.length+factor.length+table.length+4)
      (active (.clear 0) r (owners row zero factor table result [] []))
      (active .take none (owners [] [] [] [] result [] [])) := by
  have h₀:=clear_one 0 (owners row zero factor table result [] []) r
  have h₁:=clear_one 1 (owners [] zero factor table result [] []) none
  have h₂:=clear_one 2 (owners [] [] factor table result [] []) none
  have h₃:=clear_one 3 (owners [] [] [] table result [] []) none
  have e₀ : Function.update (owners row zero factor table result [] []) (slot 0) []=
      owners [] zero factor table result [] [] := by funext k;cases k <;> rfl
  have e₁ : Function.update (owners [] zero factor table result [] []) (slot 1) []=
      owners [] [] factor table result [] [] := by funext k;cases k <;> rfl
  have e₂ : Function.update (owners [] [] factor table result [] []) (slot 2) []=
      owners [] [] [] table result [] [] := by funext k;cases k <;> rfl
  have e₃ : Function.update (owners [] [] [] table result [] []) (slot 3) []=
      owners [] [] [] [] result [] [] := by funext k;cases k <;> rfl
  rw [e₀] at h₀
  rw [e₁] at h₁
  rw [e₂] at h₂
  rw [e₃] at h₃
  change Ticks (TM2.step machine) (row.length+1) _ (active (.clear 1) none _) at h₀
  change Ticks (TM2.step machine) (zero.length+1) _ (active (.clear 2) none _) at h₁
  change Ticks (TM2.step machine) (factor.length+1) _ (active (.clear 3) none _) at h₂
  change Ticks (TM2.step machine) (table.length+1) _ (active .take none _) at h₃
  rw [show row.length+zero.length+factor.length+table.length+4=
    (row.length+1)+(zero.length+1)+(factor.length+1)+(table.length+1) by omega]
  exact ticks_join (ticks_join (ticks_join h₀ h₁) h₂) h₃

set_option linter.unusedSimpArgs false in
theorem takeRun (result temp : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) result.length
      (active .take r (owners [] [] [] [] result [] temp))
      (active .take r' (owners [] [] [] [] [] [] (result.reverse++temp))) := by
  induction result generalizing temp r with
  | nil=>exact ⟨r,.nil _⟩
  | cons a result ih=>
    have h : TM2.step machine (active .take r (owners [] [] [] [] (a::result) [] temp))=
        some (active .take (some a) (owners [] [] [] [] result [] (a::temp))) := by
      simp [TM2.step,TM2.stepAux,machine,active,owners,go,Function.update]
      funext k
      cases k <;> rfl
    obtain ⟨r',ht⟩:=ih (a::temp) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h ht⟩

set_option linter.unusedSimpArgs false in
theorem restoreRun (temp running : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) temp.length
      (active .restore r (owners [] [] [] [] [] running temp))
      (active .restore r' (owners [] [] [] [] [] (temp.reverse++running) [])) := by
  induction temp generalizing running r with
  | nil=>exact ⟨r,.nil _⟩
  | cons a temp ih=>
    have h : TM2.step machine (active .restore r (owners [] [] [] [] [] running (a::temp)))=
        some (active .restore (some a) (owners [] [] [] [] [] (a::running) temp)) := by
      simp [TM2.step,TM2.stepAux,machine,active,owners,go,Function.update]
      funext k
      cases k <;> rfl
    obtain ⟨r',ht⟩:=ih (a::running) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h ht⟩

set_option linter.unusedSimpArgs false in
theorem encoded (row zero factor table result : List Bool) (r : Register) :
    Ticks (TM2.step machine) (row.length+zero.length+factor.length+table.length+2*result.length+7)
      (active (.clear 0) r (owners row zero factor table result [] []))
      ⟨none,none,owners [] [] [] [] [] result []⟩ := by
  have h₀:=clear_all row zero factor table result r
  obtain ⟨r₁,h₁⟩:=takeRun result [] none
  simp only [List.append_nil] at h₁
  have h₂ : TM2.step machine (active .take r₁ (owners [] [] [] [] [] [] result.reverse))=
      some (active .restore none (owners [] [] [] [] [] [] result.reverse)) := by
    simp [TM2.step,TM2.stepAux,machine,active,owners,go,Function.update]
  obtain ⟨r₃,h₃⟩:=restoreRun result.reverse [] none
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h₃
  have h₄ : TM2.step machine (active .restore r₃ (owners [] [] [] [] [] result []))=
      some (active .done none (owners [] [] [] [] [] result [])) := by
    simp [TM2.step,TM2.stepAux,machine,active,owners,go,Function.update]
  have h₅ : TM2.step machine (active .done none (owners [] [] [] [] [] result []))=
      some ⟨none,none,owners [] [] [] [] [] result []⟩ := rfl
  rw [show row.length+zero.length+factor.length+table.length+2*result.length+7=
      row.length+zero.length+factor.length+table.length+4+result.length+1+result.length+1+1 by omega]
  exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₀ h₁) (ticks_one h₂)) h₃)
    (ticks_one h₄)) (ticks_one h₅)

end SharpSparseBases.Algorithm.Binary.ScoreRetire

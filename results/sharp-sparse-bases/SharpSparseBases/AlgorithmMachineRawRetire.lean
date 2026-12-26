module
public import SharpSparseBases.AlgorithmMachineRawScore

/-! Fixed finite retirement inventory for raw source score jobs.
Each of ten actual occupied scratch/source owners is emptied by
charged physical pops. The score result is then moved twice to the
active running owner. The retained denominator table is not part
of the retiring inventory. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawRetire
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | retired (k : Fin 10) | result | running | temp
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | clear (i : Fin 10) | take | restore | done
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register
def next (i : Fin 10) : Phase := if h:i.val+1<10 then .clear ⟨i.val+1,h⟩ else .take
def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .clear i=>.pop (.retired i) (fun _ x=>x) (.branch Option.isSome (go (.clear i)) (go (next i)))
  | .take=>.pop .result (fun _ x=>x) (.branch Option.isSome
      (.push .temp (fun x=>x.getD false) (go .take)) (go .restore))
  | .restore=>.pop .temp (fun _ x=>x) (.branch Option.isSome
      (.push .running (fun x=>x.getD false) (go .restore)) (go .done))
  | .done=>.halt
def owners (fields : Fin 10→List Bool) (result running temp : List Bool) : ∀ b,List (Alphabet b)
  | .retired k=>fields k | .result=>result | .running=>running | .temp=>temp
def active (p : Phase) (r : Register) (s : ∀ b,List (Alphabet b)) : Cfg := ⟨some p,r,s⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by cases p <;> decide +revert
private theorem clear_step (i : Fin 10) (s : ∀ b,List (Alphabet b)) (x : Bool) (xs : List Bool)
    (r : Register) (h : s (.retired i)=x::xs) :
    TM2.step machine (active (.clear i) r s)=
      some (active (.clear i) (some x) (Function.update s (.retired i) xs)) := by
  simp [TM2.step,TM2.stepAux,machine,active,h,go]
private theorem clear_end (i : Fin 10) (s : ∀ b,List (Alphabet b)) (r : Register)
    (h : s (.retired i)=[]) :
    TM2.step machine (active (.clear i) r s)=some (active (next i) none s) := by
  simp [TM2.step,TM2.stepAux,machine,active,h,go]

theorem clear_one (i : Fin 10) (s : ∀ b,List (Alphabet b)) (r : Register) :
    Ticks (TM2.step machine) ((s (.retired i)).length+1) (active (.clear i) r s)
      (active (next i) none (Function.update s (.retired i) [])) := by
  generalize hL : s (.retired i)=L
  induction L generalizing s r with
  | nil=>
    have hs : Function.update s (.retired i) []=s := by
      funext k
      by_cases hk:k=.retired i
      · subst k;simp [hL]
      · simp [Function.update_of_ne hk]
    rw [hs]
    exact ticks_one (clear_end i s r hL)
  | cons x xs ih=>
    have h₁:=clear_step i s x xs r hL
    have h₂:=ih (Function.update s (.retired i) xs) (some x) (by simp)
    simpa [Function.update_idem] using Ticks.cons h₁ h₂

def cleared (fields : Fin 10→List Bool) (n : ℕ) : Fin 10→List Bool :=
  fun k=>if k.val<n then [] else fields k
theorem cleared_zero (fields : Fin 10→List Bool) : cleared fields 0=fields := by funext k;simp [cleared]
theorem cleared_full (fields : Fin 10→List Bool) : cleared fields 10=fun _=>[] := by
  funext k;simp [cleared,k.isLt]
theorem clear_next (fields : Fin 10→List Bool) (i : Fin 10) (result : List Bool) :
    Function.update (owners (cleared fields i.val) result [] []) (.retired i) [] =
    owners (cleared fields (i.val+1)) result [] [] := by
  funext k
  cases k with
  | retired k=>
    by_cases h:k=i
    · subst k;simp [owners,cleared]
    · rw [Function.update_of_ne (fun e=>h (Bank.retired.inj e))]
      change cleared fields i.val k=cleared fields (i.val+1) k
      unfold cleared
      have hn:k.val≠i.val:=fun e=>h (Fin.ext e)
      have he : k.val < i.val ↔ k.val < i.val+1:=by omega
      exact if_congr he rfl rfl
  | _=>rfl

theorem clear_all (fields : Fin 10→List Bool) (result : List Bool) (r : Register) (B : ℕ)
    (hb : ∀ k,(fields k).length≤B) :
    ∃ n≤10*(B+1),Ticks (TM2.step machine) n
      (active (.clear 0) r (owners fields result [] []))
      (active .take none (owners (fun _=>[]) result [] [])) := by
  have hlen (i : Fin 10) : (cleared fields i.val i).length≤B := by
    unfold cleared
    simp [hb]
  have H : ∀ i : Fin 10,∀ r : Register,
      ∃ n≤(10-i.val)*(B+1),Ticks (TM2.step machine) n
        (active (.clear i) r (owners (cleared fields i.val) result [] []))
        (active .take none (owners (fun _=>[]) result [] [])) := by
    intro i
    induction i using Fin.reverseInduction with
    | last=>
      intro r
      have h:=clear_one (Fin.last 9) (owners (cleared fields (Fin.last 9).val) result [] []) r
      rw [clear_next] at h
      have hn:=hlen (Fin.last 9)
      change (cleared fields 9 (Fin.last 9)).length≤B at hn
      refine ⟨(cleared fields 9 (Fin.last 9)).length+1,?_,?_⟩
      · change (cleared fields 9 (Fin.last 9)).length+1≤(10-9)*(B+1)
        omega
      · change Ticks (TM2.step machine) _ _ (active .take none (owners (cleared fields 10) result [] [])) at h
        rw [cleared_full] at h
        exact h
    | cast i ih=>
      intro r
      have h:=clear_one i.castSucc (owners (cleared fields i.castSucc.val) result [] []) r
      rw [clear_next] at h
      have hn : next i.castSucc=.clear i.succ := by
        have hi:i.val+1<10:=by omega
        simp [next,Fin.succ,Fin.castSucc,hi]
      rw [hn] at h
      obtain ⟨m,hm,ht⟩:=ih none
      refine ⟨_,?_,ticks_join h ht⟩
      have hb':=(hlen i.castSucc)
      change (cleared fields i.val i.castSucc).length≤B at hb'
      change (cleared fields i.val i.castSucc).length+1+m≤(10-i.val)*(B+1)
      simp only [Fin.val_succ] at hm
      have he : 10-i.val=(10-(i.val+1))+1:=by omega
      rw [he,Nat.add_mul,one_mul]
      omega
  obtain ⟨n,hn,ht⟩:=H 0 r
  change Ticks (TM2.step machine) n (active (.clear 0) r (owners (cleared fields 0) result [] [])) _ at ht
  rw [cleared_zero] at ht
  exact ⟨n,hn,ht⟩

set_option linter.unusedSimpArgs false in
theorem takeRun (result temp : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) result.length
      (active .take r (owners (fun _=>[]) result [] temp))
      (active .take r' (owners (fun _=>[]) [] [] (result.reverse++temp))) := by
  induction result generalizing temp r with
  | nil=>exact ⟨r,.nil _⟩
  | cons a result ih=>
    have h : TM2.step machine (active .take r (owners (fun _=>[]) (a::result) [] temp))=
        some (active .take (some a) (owners (fun _=>[]) result [] (a::temp))) := by
      simp [TM2.step,TM2.stepAux,machine,active,owners,go,Function.update]
      funext k;cases k <;> rfl
    obtain ⟨r',ht⟩:=ih (a::temp) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h ht⟩

set_option linter.unusedSimpArgs false in
theorem restoreRun (temp running : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) temp.length
      (active .restore r (owners (fun _=>[]) [] running temp))
      (active .restore r' (owners (fun _=>[]) [] (temp.reverse++running) [])) := by
  induction temp generalizing running r with
  | nil=>exact ⟨r,.nil _⟩
  | cons a temp ih=>
    have h : TM2.step machine (active .restore r (owners (fun _=>[]) [] running (a::temp)))=
        some (active .restore (some a) (owners (fun _=>[]) [] (a::running) temp)) := by
      simp [TM2.step,TM2.stepAux,machine,active,owners,go,Function.update]
      funext k;cases k <;> rfl
    obtain ⟨r',ht⟩:=ih (a::running) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h ht⟩

set_option linter.unusedSimpArgs false in
theorem encoded (fields : Fin 10→List Bool) (result : List Bool) (r : Register) (B : ℕ)
    (hb : ∀ k,(fields k).length≤B) :
    ∃ n≤10*(B+1)+2*result.length+3,Ticks (TM2.step machine) n
      (active (.clear 0) r (owners fields result [] []))
      ⟨none,none,owners (fun _=>[]) [] result []⟩ := by
  obtain ⟨n,hn,h₀⟩:=clear_all fields result r B hb
  obtain ⟨r₁,h₁⟩:=takeRun result [] none
  simp only [List.append_nil] at h₁
  have h₂ : TM2.step machine (active .take r₁ (owners (fun _=>[]) [] [] result.reverse))=
      some (active .restore none (owners (fun _=>[]) [] [] result.reverse)) := by
    simp [TM2.step,TM2.stepAux,machine,active,owners,go,Function.update]
  obtain ⟨r₃,h₃⟩:=restoreRun result.reverse [] none
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h₃
  have h₄ : TM2.step machine (active .restore r₃ (owners (fun _=>[]) [] result []))=
      some (active .done none (owners (fun _=>[]) [] result [])) := by
    simp [TM2.step,TM2.stepAux,machine,active,owners,go,Function.update]
  have h₅ : TM2.step machine (active .done none (owners (fun _=>[]) [] result []))=
      some ⟨none,none,owners (fun _=>[]) [] result []⟩ := rfl
  refine ⟨n+result.length+1+result.length+1+1,by omega,?_⟩
  exact ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₀ h₁) (ticks_one h₂)) h₃)
    (ticks_one h₄)) (ticks_one h₅)

end SharpSparseBases.Algorithm.Binary.RawRetire

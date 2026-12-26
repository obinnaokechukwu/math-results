module
public import SharpSparseBases.AlgorithmMachineGreedyMaskScan
public import SharpSparseBases.AlgorithmMachineUnaryThreshold
public import SharpSparseBases.AlgorithmMachineReverseMove

/-! A full physical greedy row decision: actual new coverage count,
actual restored unary threshold comparison, discard the losing
coverage mask, and restore chosen mask in original forward orientation.
The exact finite chosen bit is left in the register. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GreedyMaskStep
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | scan (b:GreedyMaskScan.Bank) | threshold | saved deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | scan (p:GreedyMaskScan.Phase) | test (p:UnaryThreshold.Phase)
  | discard (ok:Bool) | restore (ok:Bool) (p:ReverseMove.Phase) | emit (ok:Bool) | done
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def scanLayout:Layout GreedyMaskScan.Alphabet Alphabet:=⟨⟨Bank.scan,fun _ _ h=>Bank.scan.inj h⟩,fun _=>Equiv.refl Bool⟩
def testSlot:UnaryThreshold.Bank→Bank
  | .count=>.scan .count | .threshold=>.threshold | .saved=>.saved
def testLayout:Layout UnaryThreshold.Alphabet Alphabet:=
  ⟨⟨testSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def winner (ok:Bool):Bank:=.scan (if ok then .unionRev else .oldRev)
def loser (ok:Bool):Bank:=.scan (if ok then .oldRev else .unionRev)
def moveSlot (ok:Bool):ReverseMove.Bank→Bank
  | .word=>winner ok | .out=>.scan .covered
def moveLayout (ok:Bool):Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨moveSlot ok,by intro a b h;cases ok <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .scan p=>relocate scanLayout Phase.scan (fun _=>.test .threshold) (GreedyMaskScan.machine p)
  | .test p=>relocate testLayout Phase.test (fun v=>.discard (v.getD false)) (UnaryThreshold.machine p)
  | .discard ok=>.pop (loser ok) (fun _ x=>x) (.branch Option.isSome (go (.discard ok)) (go (.restore ok .move)))
  | .restore ok p=>relocate (moveLayout ok) (Phase.restore ok) (fun _=>.emit ok) (ReverseMove.machine p)
  | .emit ok=>.load (fun _=>some ok) (go .done)
  | .done=>.halt
def owners (r c o u n t s:List Bool):∀ k:Bank,List (Alphabet k)
  | .scan k=>GreedyMaskScan.owners r c o u n k | .threshold=>t | .saved=>s
def cfg (p:Option Phase) (v:Register) (r c o u n t s:List Bool):Cfg:=⟨p,v,owners r c o u n t s⟩
def active (p:Phase) (r:Register) (s:∀ k:Bank,List (Alphabet k)):Cfg:=⟨some p,r,s⟩
def input (row covered:List Bool) (t:ℕ) (r:Register):Cfg:=cfg (some (.scan .row)) r row covered [] [] [] (UnaryThreshold.z t) []
def output (row covered:List Bool) (t:ℕ):Cfg:=
  let ok:=decide (t≤GreedyMaskScan.added row covered)
  cfg none (some ok) [] (if ok then GreedyMaskScan.merged row covered else covered) [] [] [] (UnaryThreshold.z t) []
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | scan p=>rw [machine,relocate_calls];exact GreedyMaskScan.stack_calls p
  | test p=>rw [machine,relocate_calls];exact (UnaryThreshold.stack_calls p).trans (by decide)
  | restore ok p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | _=>decide +revert
theorem scan_stage (row covered:List Bool) (t:ℕ) (r:Register) (h:row.length=covered.length):
    Ticks (TM2.step machine) (2*row.length+2) (input row covered t r)
      (cfg (some (.test .threshold)) none [] [] covered.reverse (GreedyMaskScan.merged row covered).reverse
        (UnaryThreshold.z (GreedyMaskScan.added row covered)) (UnaryThreshold.z t) []) := by
  have hr:Related scanLayout Phase.scan (fun _=>.test .threshold) (GreedyMaskScan.cfg (some .row) r row covered [] [] [])
      (input row covered t r):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change List.map id _=GreedyMaskScan.owners row covered [] [] [] k
    simp only [List.map_id_fun,id_eq]
    cases k <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next scanLayout Phase.scan (fun _=>.test .threshold)
    GreedyMaskScan.machine machine (fun _=>rfl) (GreedyMaskScan.encoded row covered r h) hr
  have he:u=owners [] [] covered.reverse (GreedyMaskScan.merged row covered).reverse
    (UnaryThreshold.z (GreedyMaskScan.added row covered)) (UnaryThreshold.z t) []:=by
    funext k
    cases k with
    | scan k=>
      have h:=congrFun hp k
      change (u (.scan k)).map id=_ at h
      simp only [List.map_id_fun,id_eq] at h
      exact h
    | threshold=>exact hf _ (by intro j e;cases e)
    | saved=>exact hf _ (by intro j e;cases e)
  rw [he] at hu
  exact hu
theorem test_stage (o u:List Bool) (n t:ℕ):
    ∃ m≤3*t+n+7,Ticks (TM2.step machine) m
      (cfg (some (.test .threshold)) none [] [] o u (UnaryThreshold.z n) (UnaryThreshold.z t) [])
      (cfg (some (.discard (decide (t≤n)))) (some (decide (t≤n))) [] [] o u [] (UnaryThreshold.z t) []) := by
  let s:=owners [] [] o u (UnaryThreshold.z n) (UnaryThreshold.z t) []
  have hr:Related testLayout Phase.test (fun v=>.discard (v.getD false))
      (UnaryThreshold.cfg (some .threshold) none (UnaryThreshold.z n) (UnaryThreshold.z t) [])
      (active (.test .threshold) none s):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change List.map id _=UnaryThreshold.owners (UnaryThreshold.z n) (UnaryThreshold.z t) [] k
    simp only [List.map_id_fun,id_eq]
    cases k <;> rfl
  obtain ⟨m,hm,ht⟩:=UnaryThreshold.encoded n t none
  obtain ⟨v,hv,hp,hf⟩:=halt_to_next testLayout Phase.test (fun v=>.discard (v.getD false))
    UnaryThreshold.machine machine (fun _=>rfl) ht hr
  have he:v=owners [] [] o u [] (UnaryThreshold.z t) []:=by
    funext k
    cases k with
    | threshold=>
      have h:=congrFun hp UnaryThreshold.Bank.threshold
      change (v .threshold).map id=UnaryThreshold.z t at h
      simpa only [List.map_id_fun,id_eq,owners] using h
    | saved=>
      have h:=congrFun hp UnaryThreshold.Bank.saved
      change (v .saved).map id=[] at h
      simpa only [List.map_id_fun,id_eq,owners] using h
    | scan k=>
      cases k with
      | count=>
        have h:=congrFun hp UnaryThreshold.Bank.count
        change (v (.scan .count)).map id=[] at h
        simpa only [List.map_id_fun,id_eq,owners,GreedyMaskScan.owners] using h
      | _=>exact hf _ (by intro b e;cases b <;> cases e)
  rw [he] at hv
  exact ⟨m,hm,hv⟩
set_option linter.unusedSimpArgs false in
theorem discard (ok:Bool) (s:∀ k:Bank,List (Alphabet k)) (r:Register):
    Ticks (TM2.step machine) ((s (loser ok)).length+1) (active (.discard ok) r s)
      (active (.restore ok .move) none (Function.update s (loser ok) [])) := by
  generalize hL:s (loser ok)=L
  induction L generalizing s r with
  | nil=>
    have he:Function.update s (loser ok) []=s:=by
      funext k;by_cases h:k=loser ok
      · subst k;simp [hL]
      · exact Function.update_of_ne h _ _
    rw [he]
    exact ticks_one (by simp [machine,active,go,TM2.step,TM2.stepAux,hL])
  | cons x xs ih=>
    have h₁:TM2.step machine (active (.discard ok) r s)=
      some (active (.discard ok) (some x) (Function.update s (loser ok) xs)):=by
      simp [machine,active,go,TM2.step,TM2.stepAux,hL]
    have h₂:=ih (Function.update s (loser ok) xs) (some x) (by simp)
    simpa [Function.update_idem] using Ticks.cons h₁ h₂
theorem restore_stage (ok:Bool) (p t:List Bool):
    Ticks (TM2.step machine) (p.length+2)
      (cfg (some (.restore ok .move)) none [] [] (if ok then [] else p) (if ok then p else []) [] t [])
      (cfg (some (.emit ok)) none [] p.reverse [] [] [] t []) := by
  let s:=owners [] [] (if ok then [] else p) (if ok then p else []) [] t []
  have hr:Related (moveLayout ok) (Phase.restore ok) (fun _=>.emit ok)
      (ReverseMove.cfg (some .move) none p []) (active (.restore ok .move) none s):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change List.map id _=ReverseMove.owners p [] k
    simp only [List.map_id_fun,id_eq]
    cases ok <;> cases k <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next (moveLayout ok) (Phase.restore ok) (fun _=>.emit ok)
    ReverseMove.machine machine (fun _=>rfl) (ReverseMove.encoded p [] none) hr
  have he:u=owners [] p.reverse [] [] [] t []:=by
    funext k
    by_cases hw:k=winner ok
    · subst k
      have h:=congrFun hp ReverseMove.Bank.word
      change (u (winner ok)).map id=[] at h
      cases ok
      · change (u (.scan .oldRev)).map id=[] at h
        change u (.scan .oldRev)=[]
        simpa only [List.map_id_fun,id_eq] using h
      · change (u (.scan .unionRev)).map id=[] at h
        change u (.scan .unionRev)=[]
        simpa only [List.map_id_fun,id_eq] using h
    · by_cases hc:k=.scan .covered
      · subst k
        have h:=congrFun hp ReverseMove.Bank.out
        change (u (.scan .covered)).map id=p.reverse++[] at h
        simpa only [List.map_id_fun,id_eq,List.append_nil,owners,GreedyMaskScan.owners] using h
      · rw [hf k (by intro b;cases b <;> assumption)]
        cases ok <;> cases k with
        | scan k=>cases k <;> first | rfl | exact False.elim (hw rfl) | exact False.elim (hc rfl)
        | _=>rfl
  rw [he] at hu
  exact hu

theorem loser_length (ok:Bool) (o u T:List Bool) (L:ℕ) (ho:o.length=L) (hu:u.length=L):
    (owners [] [] o u [] T [] (loser ok)).length=L := by
  cases ok
  · exact hu
  · exact ho
theorem discard_owners (ok:Bool) (o u T:List Bool):
    Function.update (owners [] [] o u [] T []) (loser ok) []=
      owners [] [] (if ok then [] else (if ok then u else o)) (if ok then (if ok then u else o) else []) [] T [] := by
  funext k
  cases ok <;> cases k with
  | scan k=>cases k <;> rfl
  | _=>rfl

theorem encoded (row covered:List Bool) (t:ℕ) (r:Register) (h:row.length=covered.length):
    ∃ n≤5*row.length+3*t+14,Ticks (TM2.step machine) n (input row covered t r) (output row covered t) := by
  let n:=GreedyMaskScan.added row covered
  let ok:=decide (t≤n)
  let o:=covered.reverse
  let u:=(GreedyMaskScan.merged row covered).reverse
  let T:=UnaryThreshold.z t
  let s:=owners [] [] o u [] T []
  have h₁:=scan_stage row covered t r h
  obtain ⟨m,hm,h₂⟩:=test_stage o u n t
  have h₃:=discard ok s (some ok)
  have ho:o.length=row.length:=by simp [o,h]
  have hu:u.length=row.length:=by simp [u,GreedyMaskScan.merged,List.length_zipWith,h]
  have hs:(s (loser ok)).length=row.length:=loser_length ok o u T _ ho hu
  rw [hs] at h₃
  let p:=if ok then u else o
  have he:Function.update s (loser ok) []=owners [] [] (if ok then [] else p) (if ok then p else []) [] T []:=
    discard_owners ok o u T
  rw [he] at h₃
  have h₄:=restore_stage ok p T
  have hl:p.length=row.length:=by unfold p;split <;> assumption
  rw [hl] at h₄
  have h₅:TM2.step machine (cfg (some (.emit ok)) none [] p.reverse [] [] [] T [])=
    some (cfg (some .done) (some ok) [] p.reverse [] [] [] T []):=rfl
  have h₆:TM2.step machine (cfg (some .done) (some ok) [] p.reverse [] [] [] T [])=
    some (cfg none (some ok) [] p.reverse [] [] [] T []):=rfl
  have hh:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) (ticks_one h₅)) (ticks_one h₆)
  have hp:p.reverse=(if ok then GreedyMaskScan.merged row covered else covered):=by
    unfold p;split <;> simp [u,o]
  rw [hp] at hh
  have hn:n≤row.length:=by
    unfold n GreedyMaskScan.added
    have h:=List.count_le_length (a:=true) (l:=List.zipWith (fun x y=>x && !y) row covered)
    exact h.trans (by simp [List.length_zipWith])
  exact ⟨_,by omega,hh⟩
end SharpSparseBases.Algorithm.Binary.GreedyMaskStep

module
public import SharpSparseBases.AlgorithmMachineStackLinker

/-! Actual lockstep trim-mask/mark-vector gating. For each physical
site, the selected bit gates every raw mark bit of that site's fixed
length C vector. Unary C is consumed and restored at each site; raw
selection and mark data are preserved and output order is unchanged. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridMaskMarks
open Turing ConditionalTM2 CountedStackCompiler
inductive Bank | select | marks | count | used | selectSaved | marksSaved | rev | out
deriving DecidableEq, Repr, Fintype
inductive Phase | site | mark (b : Bool) | restoreCount | restoreSelect | restoreMarks | reverse | done | error
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def tokens (n:ℕ):List Bool:=List.replicate n false
def pop (k:Bank) (p:Stmt):Stmt:=.pop k (fun _ x=>x) p
def put (k:Bank) (p:Stmt):Stmt:=.push k (fun r=>r.getD false) p
def bit (k:Bank) (b:Bool) (p:Stmt):Stmt:=.push k (fun _=>b) p
def go (p:Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
 | .site=>pop .select (.branch Option.isSome (put .selectSaved (.goto fun r=>.mark (r.getD false))) (go .restoreSelect))
 | .mark b=>pop .count (.branch Option.isSome (bit .used false (pop .marks (.branch Option.isSome
      (put .marksSaved (.push .rev (fun r=>b&&r.getD false) (go (.mark b)))) (go .error)))) (go .restoreCount))
 | .restoreCount=>pop .used (.branch Option.isSome (bit .count false (go .restoreCount)) (go .site))
 | .restoreSelect=>pop .selectSaved (.branch Option.isSome (put .select (go .restoreSelect)) (go .restoreMarks))
 | .restoreMarks=>pop .marksSaved (.branch Option.isSome (put .marks (go .restoreMarks)) (go .reverse))
 | .reverse=>pop .rev (.branch Option.isSome (put .out (go .reverse)) (go .done))
 | .done | .error=>.halt
def owners (sel marks cnt used ss ms rev out:List Bool):Bank→List Bool
 | .select=>sel | .marks=>marks | .count=>cnt | .used=>used | .selectSaved=>ss | .marksSaved=>ms | .rev=>rev | .out=>out
def cfg (p:Phase) (r:Reg) (sel marks cnt used ss ms rev out:List Bool):Cfg:=⟨some p,r,owners sel marks cnt used ss ms rev out⟩
def masked (sites:List (Bool×List Bool)):List Bool:=sites.flatMap (fun s=>s.2.map (fun z=>s.1&&z))
theorem stack_calls (p:Phase):stackCalls (machine p)≤5:=by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
theorem mark_step (b z:Bool) (s zs cnt used ss ms rev:List Bool) (r:Reg):
    TM2.step machine (cfg (.mark b) r s (z::zs) (false::cnt) used ss ms rev [])=
      some (cfg (.mark b) (some z) s zs cnt (false::used) ss (z::ms) ((b&&z)::rev) []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,bit,go,Function.update];funext k;cases k <;> rfl

theorem mark_run (b:Bool) (s zs tail used ss ms rev:List Bool) (r:Reg):
    ∃ v,Ticks (TM2.step machine) zs.length
      (cfg (.mark b) r s (zs++tail) (tokens zs.length) used ss ms rev [])
      (cfg (.mark b) v s tail [] (tokens zs.length++used) ss (zs.reverse++ms) ((zs.map (fun z=>b&&z)).reverse++rev) []) := by
  induction zs generalizing used ms rev r with
  | nil=>exact ⟨r,by simp [tokens];exact .nil _⟩
  | cons z zs ih=>
    obtain ⟨v,h⟩:=ih (false::used) (z::ms) ((b&&z)::rev) (some z)
    have h1:=ticks_one (mark_step b z s (zs++tail) (tokens zs.length) used ss ms rev r)
    refine ⟨v,?_⟩
    have he:tokens zs.length++false::used=tokens (zs.length+1)++used:=by simp [tokens,List.replicate_succ',List.append_assoc]
    rw [he] at h
    simpa [tokens,List.replicate_succ,List.reverse_cons,List.append_assoc,Nat.add_comm] using ticks_join h1 h

set_option linter.unusedSimpArgs false in
theorem restore_count (s marks cnt used ss ms rev:List Bool) (r:Reg):
    Ticks (TM2.step machine) (used.length+1)
      (cfg .restoreCount r s marks cnt used ss ms rev [])
      (cfg .site none s marks (tokens used.length++cnt) [] ss ms rev []) := by
  induction used generalizing cnt r with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,bit,go,tokens]
  | cons z zs ih=>
    have h:TM2.step machine (cfg .restoreCount r s marks cnt (z::zs) ss ms rev [])=
      some (cfg .restoreCount (some z) s marks (false::cnt) zs ss ms rev []) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,bit,go,Function.update];funext k;cases k <;> rfl
    simpa [tokens,List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_comm] using Ticks.cons h (ih (false::cnt) (some z))

set_option linter.unusedSimpArgs false in
theorem site_run (b:Bool) (s zs tail ss ms rev : List Bool) (r:Reg):
    Ticks (TM2.step machine) (2*zs.length+3)
      (cfg .site r (b::s) (zs++tail) (tokens zs.length) [] ss ms rev [])
      (cfg .site none s tail (tokens zs.length) [] (b::ss) (zs.reverse++ms) ((zs.map (fun z=>b&&z)).reverse++rev) []) := by
  have h1:TM2.step machine (cfg .site r (b::s) (zs++tail) (tokens zs.length) [] ss ms rev [])=
    some (cfg (.mark b) (some b) s (zs++tail) (tokens zs.length) [] (b::ss) ms rev []) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
  obtain ⟨v,h2⟩:=mark_run b s zs tail [] (b::ss) ms rev (some b)
  simp only [List.append_nil] at h2
  have h3:TM2.step machine (cfg (.mark b) v s tail [] (tokens zs.length) (b::ss) (zs.reverse++ms) ((zs.map (fun z=>b&&z)).reverse++rev) [])=
    some (cfg .restoreCount none s tail [] (tokens zs.length) (b::ss) (zs.reverse++ms) ((zs.map (fun z=>b&&z)).reverse++rev) []):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,bit,go]
  have h4:=restore_count s tail [] (tokens zs.length) (b::ss) (zs.reverse++ms) ((zs.map (fun z=>b&&z)).reverse++rev) none
  simp only [tokens,List.length_replicate,List.append_nil] at h4
  have hh:=ticks_join (ticks_join (ticks_join (ticks_one h1) h2) (ticks_one h3)) h4
  have ht:1+zs.length+1+(zs.length+1)=2*zs.length+3:=by omega
  rw [ht] at hh
  exact hh

theorem sites_run (C:ℕ) (sites:List (Bool×List Bool)) (s tail ss ms rev:List Bool) (r:Reg)
    (h:∀ v∈sites,v.2.length=C):
    ∃ v,Ticks (TM2.step machine) (sites.length*(2*C+3))
      (cfg .site r (sites.map Prod.fst++s) ((sites.flatMap Prod.snd)++tail) (tokens C) [] ss ms rev [])
      (cfg .site v s tail (tokens C) [] ((sites.map Prod.fst).reverse++ss) ((sites.flatMap Prod.snd).reverse++ms) ((masked sites).reverse++rev) []) := by
  induction sites generalizing ss ms rev r with
  | nil=>exact ⟨r,by simp [masked];exact .nil _⟩
  | cons pair rest ih=>
    obtain ⟨b,zs⟩:=pair
    have hlen:=h (b,zs) (by simp)
    have h1:=site_run b (rest.map Prod.fst++s) zs (rest.flatMap Prod.snd++tail) ss ms rev r
    rw [hlen] at h1
    obtain ⟨v,h2⟩:=ih (b::ss) (zs.reverse++ms) ((zs.map (fun z => b&&z)).reverse++rev) none (fun q hq=>h q (by simp [hq]))
    refine ⟨v,?_⟩
    simpa [List.map_cons,List.flatMap_cons,masked,List.reverse_append,List.reverse_cons,List.append_assoc,Nat.add_mul,Nat.add_comm,Nat.add_assoc] using ticks_join h1 h2

-- Charged final reverse moves each original input back; the gated
-- vector is emitted in the same forward order.
set_option linter.unusedSimpArgs false in
theorem restore_sel (s marks cnt ss ms rev : List Bool) (r:Reg):
    Ticks (TM2.step machine) (ss.length+1)
      (cfg .restoreSelect r s marks cnt [] ss ms rev [])
      (cfg .restoreMarks none (ss.reverse++s) marks cnt [] [] ms rev []) := by
  induction ss generalizing s r with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go]
  | cons x xs ih=>
    have h:TM2.step machine (cfg .restoreSelect r s marks cnt [] (x::xs) ms rev [])=
      some (cfg .restoreSelect (some x) (x::s) marks cnt [] xs ms rev []):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm] using Ticks.cons h (ih (x::s) (some x))

set_option linter.unusedSimpArgs false in
theorem restore_marks (s marks cnt ms rev : List Bool) (r:Reg):
    Ticks (TM2.step machine) (ms.length+1)
      (cfg .restoreMarks r s marks cnt [] [] ms rev [])
      (cfg .reverse none s (ms.reverse++marks) cnt [] [] [] rev []) := by
  induction ms generalizing marks r with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go]
  | cons x xs ih=>
    have h:TM2.step machine (cfg .restoreMarks r s marks cnt [] [] (x::xs) rev [])=
      some (cfg .restoreMarks (some x) s (x::marks) cnt [] [] xs rev []):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm] using Ticks.cons h (ih (x::marks) (some x))

set_option linter.unusedSimpArgs false in
theorem emit (s marks cnt rev out : List Bool) (r:Reg):
    Ticks (TM2.step machine) (rev.length+2)
      (cfg .reverse r s marks cnt [] [] [] rev out)
      ⟨none,none,owners s marks cnt [] [] [] [] (rev.reverse++out)⟩ := by
  induction rev generalizing out r with
  | nil=>
    have h:TM2.step machine (cfg .reverse r s marks cnt [] [] [] [] out)=some (cfg .done none s marks cnt [] [] [] [] out):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go]
    exact .cons h (.cons rfl (.nil _))
  | cons x xs ih=>
    have h:TM2.step machine (cfg .reverse r s marks cnt [] [] [] (x::xs) out)=
      some (cfg .reverse (some x) s marks cnt [] [] [] xs (x::out)) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,Function.update];funext k;cases k <;> rfl
    simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h (ih (x::out) (some x))

theorem encoded (C:ℕ) (sites:List (Bool×List Bool)) (h:∀ v∈sites,v.2.length=C):
    ∃ n≤sites.length*(2*C+4)+(sites.flatMap Prod.snd).length+(masked sites).length+5,
    Ticks (TM2.step machine) n
      (cfg .site none (sites.map Prod.fst) (sites.flatMap Prod.snd) (tokens C) [] [] [] [] [])
      ⟨none,none,owners (sites.map Prod.fst) (sites.flatMap Prod.snd) (tokens C) [] [] [] [] (masked sites)⟩ := by
  obtain ⟨v,h1⟩:=sites_run C sites [] [] [] [] [] none h
  simp only [List.append_nil] at h1
  have h2:TM2.step machine (cfg .site v [] [] (tokens C) [] (sites.map Prod.fst).reverse (sites.flatMap Prod.snd).reverse (masked sites).reverse [])=
      some (cfg .restoreSelect none [] [] (tokens C) [] (sites.map Prod.fst).reverse (sites.flatMap Prod.snd).reverse (masked sites).reverse []):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go]
  have h3:=restore_sel [] [] (tokens C) (sites.map Prod.fst).reverse (sites.flatMap Prod.snd).reverse (masked sites).reverse none
  have h4:=restore_marks (sites.map Prod.fst) [] (tokens C) (sites.flatMap Prod.snd).reverse (masked sites).reverse none
  have h5:=emit (sites.map Prod.fst) (sites.flatMap Prod.snd) (tokens C) (masked sites).reverse [] none
  simp only [List.length_reverse,List.length_map,List.reverse_reverse,List.append_nil] at h3 h4 h5
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join (ticks_join h1 (ticks_one h2)) h3) h4) h5⟩
  simp only [Nat.mul_add];omega
end SharpSparseBases.Algorithm.Binary.GridMaskMarks

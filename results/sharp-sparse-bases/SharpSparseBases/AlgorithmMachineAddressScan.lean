module
public import SharpSparseBases.AlgorithmMachineLookup

/-! Sequential physical first-match lookup of fixed-size marked degree records.
The query and table are restored, the unary coefficient stride is retained,
and each rejected record appends its stride to the unary offset. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddressScan
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | table | query | stride | saved | qwork | swork | offset
deriving DecidableEq, Repr, Fintype
inductive Phase
  | row | compare (eq : Bool) | data (eq bit : Bool) | restoreQ (eq : Bool)
  | count | restoreS | restoreTable (found : Bool) | done (found : Bool) | error
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def go (p : Phase) : Stmt := .goto fun _ => p
def pop (b : Bank) (p : Stmt) : Stmt := .pop b (fun _ x => x) p
def push (b : Bank) (p : Stmt) : Stmt := .push b (fun x => x.getD false) p
def machine : Phase → Stmt
  | .row => pop .table (.branch Option.isSome
      (push .saved (.goto fun x => if x.getD false then .compare true else .restoreTable false))
      (go .error))
  | .compare eq => pop .query (.branch Option.isSome
      (push .qwork (.goto fun x => .data eq (x.getD false)))
      (go (.restoreQ eq)))
  | .data eq bit => pop .table (.branch Option.isSome
      (push .saved (.goto fun x => .compare (eq && (bit == x.getD false))))
      (go .error))
  | .restoreQ eq => pop .qwork (.branch Option.isSome (push .query (go (.restoreQ eq)))
      (if eq then go (.restoreTable true) else go .count))
  | .count => pop .stride (.branch Option.isSome
      (push .swork (.push .offset (fun _ => false) (go .count)))
      (go .restoreS))
  | .restoreS => pop .swork (.branch Option.isSome (push .stride (go .restoreS)) (go .row))
  | .restoreTable b => pop .saved (.branch Option.isSome (push .table (go (.restoreTable b))) (go (.done b)))
  | .done b => .load (fun _ => some b) .halt
  | .error => .halt

def owners (t q s work qw sw o : List Bool) : Bank → List Bool
  | .table => t | .query => q | .stride => s | .saved => work
  | .qwork => qw | .swork => sw | .offset => o

def cfg (p : Phase) (r : Reg) (t q s work qw sw o : List Bool) : Cfg :=
  ⟨some p,r,owners t q s work qw sw o⟩

def stride (w : ℕ) : List Bool := List.replicate w false

theorem stack_calls (p : Phase) : stackCalls (machine p) ≤ 3 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
private theorem compareStep (e x y : Bool) (t q s work qw sw o : List Bool) (r : Reg) :
    Ticks (TM2.step machine) 2
      (cfg (.compare e) r (y::t) (x::q) s work qw sw o)
      (cfg (.compare (e && (x==y))) (some y) t q s (y::work) (x::qw) sw o) := by
  refine .cons (b := cfg (.data e x) (some x) (y::t) q s work (x::qw) sw o) ?_ (.cons ?_ (.nil _))
  · show TM2.step machine _=some (cfg (.data e x) (some x) (y::t) q s work (x::qw) sw o)
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,push,go,Function.update]
    funext k;cases k <;> rfl
  · simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,push,go,Function.update]
    funext k;cases k <;> rfl

private theorem compareRun (q t tail s work qw sw o : List Bool) (e : Bool) (r : Reg)
    (h : q.length=t.length) :
    ∃ r', Ticks (TM2.step machine) (2*q.length)
      (cfg (.compare e) r (t++tail) q s work qw sw o)
      (cfg (.compare (e && (q==t))) r' tail [] s (t.reverse++work) (q.reverse++qw) sw o) := by
  induction q generalizing t e r work qw with
  | nil =>
    cases t with
    | nil => exact ⟨r,by simp; exact .nil _⟩
    | cons => simp at h
  | cons x q ih =>
    cases t with
    | nil => simp at h
    | cons y t =>
      have hl : q.length=t.length := by simpa using h
      obtain ⟨z,hz⟩ := ih t (y::work) (x::qw) (e && (x==y)) (some y) hl
      refine ⟨z,?_⟩
      have ht := ticks_join (compareStep e x y (t++tail) q s work qw sw o r) hz
      simpa [List.reverse_cons,List.append_assoc,List.beq, Bool.and_assoc, Nat.mul_succ, Nat.add_comm] using ht

set_option linter.unusedSimpArgs false in
private theorem restoreQStep (e x : Bool) (t q s work qw sw o : List Bool) (r : Reg) :
    TM2.step machine (cfg (.restoreQ e) r t q s work (x::qw) sw o)=
      some (cfg (.restoreQ e) (some x) t (x::q) s work qw sw o) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,push,go,Function.update]
  funext k;cases k <;> rfl

private theorem restoreQRun (e : Bool) (t q s work qw sw o : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) qw.length
      (cfg (.restoreQ e) r t q s work qw sw o)
      (cfg (.restoreQ e) z t (qw.reverse++q) s work [] sw o) := by
  induction qw generalizing q r with
  | nil => exact ⟨r,by simp; exact .nil _⟩
  | cons x xs ih =>
    obtain ⟨z,hz⟩:=ih (x::q) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using
      Ticks.cons (restoreQStep e x t q s work xs sw o r) hz⟩


set_option linter.unusedSimpArgs false in
private theorem rowStep (b : Bool) (t q s work o : List Bool) (r : Reg) :
    TM2.step machine (cfg .row r (b::t) q s work [] [] o)=
      some (cfg (if b then .compare true else .restoreTable false) (some b)
        t q s (b::work) [] [] o) := by
  cases b <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,push,go,Function.update]
  all_goals funext k; cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem compareEnd (e : Bool) (t s work qw o : List Bool) (r : Reg) :
    TM2.step machine (cfg (.compare e) r t [] s work qw [] o)=
      some (cfg (.restoreQ e) none t [] s work qw [] o) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,push,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem restoreQEnd (e : Bool) (t q s work o : List Bool) (r : Reg) :
    TM2.step machine (cfg (.restoreQ e) r t q s work [] [] o)=
      some (cfg (if e then .restoreTable true else .count) none t q s work [] [] o) := by
  cases e <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,push,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem countStep (t q s work sw o : List Bool) (r : Reg) :
    TM2.step machine (cfg .count r t q (false::s) work [] sw o)=
      some (cfg .count (some false) t q s work [] (false::sw) (false::o)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,push,go,Function.update]
  funext k;cases k <;> rfl

private theorem countRun (n : ℕ) (t q work sw o : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) n
      (cfg .count r t q (stride n) work [] sw o)
      (cfg .count z t q [] work [] (stride n++sw) (stride n++o)) := by
  induction n generalizing sw o r with
  | zero => exact ⟨r,.nil _⟩
  | succ n ih =>
    obtain ⟨z,hz⟩:=ih (false::sw) (false::o) (some false)
    refine ⟨z,?_⟩
    have ht:=Ticks.cons (countStep t q (stride n) work sw o r) hz
    have hleft : stride (n+1)=false::stride n := by simp [stride,List.replicate_succ]
    have hright : stride (n+1)=stride n++[false] := by simp [stride,List.replicate_succ']
    have he : stride (n+1) ++ sw = stride n ++ false::sw := by rw [hright,List.append_assoc]; rfl
    have hf : stride (n+1) ++ o = stride n ++ false::o := by rw [hright,List.append_assoc]; rfl
    rw [he,hf,hleft]
    exact ht

set_option linter.unusedSimpArgs false in
private theorem countEnd (t q work sw o : List Bool) (r : Reg) :
    TM2.step machine (cfg .count r t q [] work [] sw o)=
      some (cfg .restoreS none t q [] work [] sw o) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,push,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem restoreSStep (t q s work sw o : List Bool) (x : Bool) (r : Reg) :
    TM2.step machine (cfg .restoreS r t q s work [] (x::sw) o)=
      some (cfg .restoreS (some x) t q (x::s) work [] sw o) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,push,go,Function.update]
  funext k;cases k <;> rfl

private theorem restoreSRun (t q s work sw o : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) sw.length
      (cfg .restoreS r t q s work [] sw o)
      (cfg .restoreS z t q (sw.reverse++s) work [] [] o) := by
  induction sw generalizing s r with
  | nil => exact ⟨r,by simp; exact .nil _⟩
  | cons x xs ih =>
    obtain ⟨z,hz⟩:=ih (x::s) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using
      Ticks.cons (restoreSStep t q s work xs o x r) hz⟩

set_option linter.unusedSimpArgs false in
private theorem restoreSEnd (t q s work o : List Bool) (r : Reg) :
    TM2.step machine (cfg .restoreS r t q s work [] [] o)=
      some (cfg .row none t q s work [] [] o) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,push,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem restoreTStep (b x : Bool) (t q s work o : List Bool) (r : Reg) :
    TM2.step machine (cfg (.restoreTable b) r t q s (x::work) [] [] o)=
      some (cfg (.restoreTable b) (some x) (x::t) q s work [] [] o) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,push,go,Function.update]
  funext k;cases k <;> rfl

private theorem restoreTRun (b : Bool) (t q s work o : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) work.length
      (cfg (.restoreTable b) r t q s work [] [] o)
      (cfg (.restoreTable b) z (work.reverse++t) q s [] [] [] o) := by
  induction work generalizing t r with
  | nil => exact ⟨r,by simp; exact .nil _⟩
  | cons x xs ih =>
    obtain ⟨z,hz⟩:=ih (x::t) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using
      Ticks.cons (restoreTStep b x t q s xs o r) hz⟩

set_option linter.unusedSimpArgs false in
private theorem restoreTEnd (b : Bool) (t q s o : List Bool) (r : Reg) :
    TM2.step machine (cfg (.restoreTable b) r t q s [] [] [] o)=
      some (cfg (.done b) none t q s [] [] [] o) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,push,go,Function.update]


def records (xs : List (List Bool)) : List Bool :=
  xs.flatMap (fun x => true::x) ++ [false]

def first (q : List Bool) : List (List Bool) → Bool × ℕ
  | [] => (false,0)
  | x::xs => if q=x then (true,0) else
    let z:=first q xs
    (z.1,z.2+1)

theorem compare_record (q x tail work o : List Bool) (w : ℕ) (r : Reg)
    (h : q.length=x.length) :
    Ticks (TM2.step machine) (3*q.length+3)
      (cfg .row r (true::x++tail) q (stride w) work [] [] o)
      (cfg (if q=x then .restoreTable true else .count) none tail q (stride w)
        (x.reverse++true::work) [] [] o) := by
  obtain ⟨r₂,h₂⟩:=compareRun q x tail (stride w) (true::work) [] [] o true (some true) h
  simp only [Bool.true_and,List.append_nil] at h₂
  obtain ⟨r₄,h₄⟩:=restoreQRun (q==x) tail [] (stride w)
    (x.reverse++true::work) q.reverse [] o none
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h₄
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join
    (ticks_one (rowStep true (x++tail) q (stride w) work o r)) h₂)
    (ticks_one (compareEnd (q==x) tail (stride w) (x.reverse++true::work) q.reverse o r₂))) h₄)
    (ticks_one (restoreQEnd (q==x) tail q (stride w) (x.reverse++true::work) o r₄))
  by_cases he : q=x
  · subst x
    simpa [Nat.mul_succ,show 1+2*q.length+1+q.length+1=3*q.length+3 by omega] using ht
  · have hb : (q==x)=false := by simpa using he
    simpa [he,hb,show 1+2*q.length+1+q.length+1=3*q.length+3 by omega] using ht

theorem reject_record (q x tail work o : List Bool) (w : ℕ) (r : Reg)
    (h : q.length=x.length) (hne : q≠x) :
    Ticks (TM2.step machine) (3*q.length+2*w+5)
      (cfg .row r (true::x++tail) q (stride w) work [] [] o)
      (cfg .row none tail q (stride w) (x.reverse++true::work) [] [] (stride w++o)) := by
  have ht:=compare_record q x tail work o w r h
  simp only [hne,ite_false] at ht
  obtain ⟨r₂,h₂⟩:=countRun w tail q (x.reverse++true::work) [] o none
  simp only [List.append_nil] at h₂
  obtain ⟨r₄,h₄⟩:=restoreSRun tail q [] (x.reverse++true::work) (stride w) (stride w++o) none
  simp only [stride,List.length_replicate,List.reverse_replicate,List.append_nil] at h₄
  have h₅:=ticks_one (restoreSEnd tail q (stride w) (x.reverse++true::work) (stride w++o) r₄)
  have hh:=ticks_join (ticks_join (ticks_join (ticks_join ht h₂)
    (ticks_one (countEnd tail q (x.reverse++true::work) (stride w) (stride w++o) r₂))) h₄) h₅
  simpa [stride,show 3*q.length+3+w+1+w+1=3*q.length+2*w+5 by omega] using hh

theorem scan (q : List Bool) (xs : List (List Bool)) (work o : List Bool)
    (w : ℕ) (r : Reg) (h : ∀ x∈xs,x.length=q.length) :
    ∃ n ≤ xs.length*(4*q.length+2*w+7)+work.length+3,
      Ticks (TM2.step machine) n
        (cfg .row r (records xs) q (stride w) work [] [] o)
        (cfg (.done (first q xs).1) none (work.reverse++records xs) q (stride w)
          [] [] [] (stride ((first q xs).2*w)++o)) := by
  induction xs generalizing work o r with
  | nil =>
    have h₁:=ticks_one (rowStep false [] q (stride w) work o r)
    obtain ⟨z,h₂⟩:=restoreTRun false [] q (stride w) (false::work) o (some false)
    have h₃:=ticks_one (restoreTEnd false ((false::work).reverse++[]) q (stride w) o z)
    refine ⟨1+(false::work).length+1,by simp; omega,?_⟩
    simpa [records,first,stride,List.reverse_cons,List.append_assoc] using
      ticks_join (ticks_join h₁ h₂) h₃
  | cons x xs ih =>
    have hl:= (h x (by simp)).symm
    have hs : ∀ y∈xs,y.length=q.length := fun y hy=>h y (by simp [hy])
    have he : records (x::xs)=true::x++records xs := by simp [records,List.append_assoc]
    by_cases hq : q=x
    · have h₁:=compare_record q x (records xs) work o w r hl
      simp only [hq,ite_true] at h₁
      obtain ⟨z,h₂⟩:=restoreTRun true (records xs) q (stride w) (x.reverse++true::work) o none
      have h₃:=ticks_one (restoreTEnd true ((x.reverse++true::work).reverse++records xs) q (stride w) o z)
      refine ⟨3*q.length+3+(x.reverse++true::work).length+1,?_ ,?_⟩
      · simp only [List.length_cons,List.length_append,List.length_reverse]
        rw [←hl]
        simp only [Nat.add_mul,Nat.one_mul]
        omega
      · subst x
        simpa [first,stride,he,List.reverse_append,List.reverse_cons,List.reverse_reverse,List.append_assoc] using
          ticks_join (ticks_join h₁ h₂) h₃
    · have h₁:=reject_record q x (records xs) work o w r hl hq
      obtain ⟨n,hn,h₂⟩:=ih (x.reverse++true::work) (stride w++o) none hs
      refine ⟨3*q.length+2*w+5+n,?_ ,?_⟩
      · simp only [List.length_cons,List.length_append,List.length_reverse] at hn ⊢
        rw [←hl] at hn
        simp only [Nat.add_mul,Nat.one_mul]
        omega
      · rw [first,ite_eq_right hq,he]
        simpa only [stride,Nat.add_mul,Nat.one_mul,List.cons_append,List.nil_append,List.replicate_add,List.reverse_append,List.reverse_cons,
          List.reverse_reverse,List.append_assoc] using ticks_join h₁ h₂

end SharpSparseBases.Algorithm.Binary.AddressScan

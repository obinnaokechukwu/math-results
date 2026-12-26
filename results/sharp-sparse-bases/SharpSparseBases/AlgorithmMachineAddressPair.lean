module
public import SharpSparseBases.AlgorithmMachineAddressSubtract
public import SharpSparseBases.AlgorithmMachineAddressPacket
public import SharpSparseBases.AlgorithmMachineCoeffLoad

/-! Physically pair two separately stored raw exponent records. Each
source is marked per coordinate and per bit; both are restored exactly.
The reversed marked interleave is produced for the queue's raw field.
All data bits and delimiters are moved through actual finite stack I/O. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AddressPair
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Bank | q | e | sq | se | rev deriving DecidableEq, Repr, Fintype
inductive Phase | outerQ | outerE (b : Bool) | markQ | markE (b : Bool) | dataQ | dataE
  | restoreQ | restoreE | done | error deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
def go (p : Phase) : Stmt := .goto fun _=>p
def get (k : Bank) (p : Stmt) : Stmt := .pop k (fun _ x=>x) p
def put (k : Bank) (p : Stmt) : Stmt := .push k (fun x=>x.getD false) p
def machine : Phase→Stmt
  | .outerQ=>get .q (.branch Option.isSome (put .sq (.goto fun x=>.outerE (x.getD false))) (go .error))
  | .outerE b=>get .e (.branch (fun x=>x==some b)
      (put .se (put .rev (go (if b then .markQ else .restoreQ)))) (go .error))
  | .markQ=>get .q (.branch Option.isSome (put .sq (.goto fun x=>.markE (x.getD false))) (go .error))
  | .markE b=>get .e (.branch (fun x=>x==some b)
      (put .se (put .rev (go (if b then .dataQ else .outerQ)))) (go .error))
  | .dataQ=>get .q (.branch Option.isSome (put .sq (put .rev (go .dataE))) (go .error))
  | .dataE=>get .e (.branch Option.isSome (put .se (put .rev (go .markQ))) (go .error))
  | .restoreQ=>get .sq (.branch Option.isSome (put .q (go .restoreQ)) (go .restoreE))
  | .restoreE=>get .se (.branch Option.isSome (put .e (go .restoreE)) (go .done))
  | .done | .error=>.halt

def owners (q e sq se rev : List Bool) : Bank→List Bool
  | .q=>q | .e=>e | .sq=>sq | .se=>se | .rev=>rev

def cfg (p : Phase) (r : Reg) (q e sq se rev : List Bool) : Cfg :=
  ⟨some p,r,owners q e sq se rev⟩

def degreeSingle (b : ℕ) (q : Degree) : List Bool :=
  q.flatMap (fun x=>true::CoeffLoad.bitField (bits b x))++[false]

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
private theorem outerStep (b : Bool) (q e sq se rev : List Bool) (r : Reg) :
    Ticks (TM2.step machine) 2
      (cfg .outerQ r (b::q) (b::e) sq se rev)
      (cfg (if b then .markQ else .restoreQ) (some b) q e (b::sq) (b::se) (b::rev)) := by
  refine .cons (b:=cfg (.outerE b) (some b) q (b::e) (b::sq) se rev) ?_ (.cons ?_ (.nil _))
  all_goals
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
    funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem markStep (b : Bool) (q e sq se rev : List Bool) (r : Reg) :
    Ticks (TM2.step machine) 2
      (cfg .markQ r (b::q) (b::e) sq se rev)
      (cfg (if b then .dataQ else .outerQ) (some b) q e (b::sq) (b::se) (b::rev)) := by
  refine .cons (b:=cfg (.markE b) (some b) q (b::e) (b::sq) se rev) ?_ (.cons ?_ (.nil _))
  all_goals
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
    funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
private theorem dataStep (x y : Bool) (q e sq se rev : List Bool) (r : Reg) :
    Ticks (TM2.step machine) 2
      (cfg .dataQ r (x::q) (y::e) sq se rev)
      (cfg .markQ (some y) q e (x::sq) (y::se) (y::x::rev)) := by
  refine .cons (b:=cfg .dataE (some x) q (y::e) (x::sq) se (x::rev)) ?_ (.cons ?_ (.nil _))
  all_goals
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
    funext k;cases k <;> rfl

theorem coordinate_run (q e tq te sq se rev : List Bool) (r : Reg) (h : q.length=e.length) :
    Ticks (TM2.step machine) (4*q.length+2)
      (cfg .markQ r (CoeffLoad.bitField q++tq) (CoeffLoad.bitField e++te) sq se rev)
      (cfg .outerQ (some false) tq te ((CoeffLoad.bitField q).reverse++sq)
        ((CoeffLoad.bitField e).reverse++se) ((AddressSubtract.pairBits q e).reverse++rev)) := by
  induction q generalizing e sq se rev r with
  | nil=>
    cases e with
    | nil=>exact markStep false tq te sq se rev r
    | cons=>simp at h
  | cons x xs ih=>
    cases e with
    | nil=>simp at h
    | cons y ys=>
      have h₁:=markStep true (x::(CoeffLoad.bitField xs++tq)) (y::(CoeffLoad.bitField ys++te)) sq se rev r
      have h₂:=dataStep x y (CoeffLoad.bitField xs++tq) (CoeffLoad.bitField ys++te)
        (true::sq) (true::se) (true::rev) (some true)
      have h₃:=ih ys (x::true::sq) (y::true::se) (y::x::true::rev) (some y) (by simpa using h)
      have ht:=ticks_join (ticks_join h₁ h₂) h₃
      simpa [CoeffLoad.bitField,AddressSubtract.pairBits,List.reverse_cons,List.append_assoc,Nat.mul_succ,
        show 2+2+(4*xs.length+2)=4*xs.length+4+2 by omega] using ht

theorem degree_run (b : ℕ) (q e : Degree) (sq se rev : List Bool) (r : Reg) (h : q.length=e.length) :
    Ticks (TM2.step machine) ((4*b+4)*q.length+2)
      (cfg .outerQ r (degreeSingle b q) (degreeSingle b e) sq se rev)
      (cfg .restoreQ (some false) [] [] ((degreeSingle b q).reverse++sq)
        ((degreeSingle b e).reverse++se) ((AddressSubtract.degreePairs b q e).reverse++rev)) := by
  induction q generalizing e sq se rev r with
  | nil=>
    cases e with
    | nil=>exact outerStep false [] [] sq se rev r
    | cons=>simp at h
  | cons x xs ih=>
    cases e with
    | nil=>simp at h
    | cons y ys=>
      have h₁:=outerStep true (CoeffLoad.bitField (bits b x)++degreeSingle b xs)
        (CoeffLoad.bitField (bits b y)++degreeSingle b ys) sq se rev r
      have h₂:=coordinate_run (bits b x) (bits b y) (degreeSingle b xs) (degreeSingle b ys)
        (true::sq) (true::se) (true::rev) (some true) (by simp [bits_length])
      have h₃:=ih ys ((CoeffLoad.bitField (bits b x)).reverse++true::sq)
        ((CoeffLoad.bitField (bits b y)).reverse++true::se)
        ((AddressSubtract.pairBits (bits b x) (bits b y)).reverse++true::rev) (some false) (by simpa using h)
      have ht:=ticks_join (ticks_join h₁ h₂) h₃
      simpa [degreeSingle,AddressSubtract.degreePairs,bits_length,List.reverse_cons,List.reverse_append,
        List.append_assoc,Nat.mul_succ,show 2+(4*b+2)+((4*b+4)*xs.length+2)=(4*b+4)*xs.length+(4*b+4)+2 by omega] using ht

set_option linter.unusedSimpArgs false in
private theorem restoreQStep (x : Bool) (q e sq se rev : List Bool) (r : Reg) :
    TM2.step machine (cfg .restoreQ r q e (x::sq) se rev)=
      some (cfg .restoreQ (some x) (x::q) e sq se rev) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

theorem restoreQRun (q e sq se rev : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) sq.length (cfg .restoreQ r q e sq se rev)
      (cfg .restoreQ z (sq.reverse++q) e [] se rev) := by
  induction sq generalizing q r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::q) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restoreQStep x q e xs se rev r) hz⟩

set_option linter.unusedSimpArgs false in
private theorem restoreEStep (x : Bool) (q e se rev : List Bool) (r : Reg) :
    TM2.step machine (cfg .restoreE r q e [] (x::se) rev)=
      some (cfg .restoreE (some x) q (x::e) [] se rev) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,Function.update]
  funext k;cases k <;> rfl

theorem restoreERun (q e se rev : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) se.length (cfg .restoreE r q e [] se rev)
      (cfg .restoreE z q (se.reverse++e) [] [] rev) := by
  induction se generalizing e r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x xs ih=>
    obtain ⟨z,hz⟩:=ih (x::e) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (restoreEStep x q e xs rev r) hz⟩

theorem degreeSingle_length (b : ℕ) (q : Degree) : (degreeSingle b q).length=(2*b+2)*q.length+1 := by
  induction q with
  | nil=>simp [degreeSingle]
  | cons x xs ih=>
    have h : degreeSingle b (x::xs)=true::CoeffLoad.bitField (bits b x)++degreeSingle b xs := by simp [degreeSingle,List.append_assoc]
    rw [h]
    simp [AddressPacket.bitField_length,bits_length,ih,Nat.mul_succ]
    omega

theorem encoded_pair (b : ℕ) (q e : Degree) (r : Reg) (h : q.length=e.length) :
    Ticks (TM2.step machine) ((8*b+8)*q.length+7)
      (cfg .outerQ r (degreeSingle b q) (degreeSingle b e) [] [] [])
      ⟨none,none,owners (degreeSingle b q) (degreeSingle b e) [] [] (AddressSubtract.degreePairs b q e).reverse⟩ := by
  let qword:=degreeSingle b q
  let eword:=degreeSingle b e
  let rev:=(AddressSubtract.degreePairs b q e).reverse
  have h₁:=degree_run b q e [] [] [] r h
  simp only [List.append_nil] at h₁
  obtain ⟨r₂,h₂⟩:=restoreQRun [] [] qword.reverse eword.reverse rev (some false)
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at h₂
  have h₃ : TM2.step machine (cfg .restoreQ r₂ qword [] [] eword.reverse rev)=
      some (cfg .restoreE none qword [] [] eword.reverse rev):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go]
  obtain ⟨r₄,h₄⟩:=restoreERun qword [] eword.reverse rev none
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at h₄
  have h₅ : TM2.step machine (cfg .restoreE r₄ qword eword [] [] rev)=
      some (cfg .done none qword eword [] [] rev):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go]
  have h₆ : TM2.step machine (cfg .done none qword eword [] [] rev)=
      some ⟨none,none,owners qword eword [] [] rev⟩:=rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) (ticks_one h₃)) h₄) (ticks_one h₅)) (ticks_one h₆)
  dsimp [qword,eword] at ht
  rw [degreeSingle_length,degreeSingle_length,←h] at ht
  convert ht using 1
  ring

end SharpSparseBases.Algorithm.Binary.AddressPair

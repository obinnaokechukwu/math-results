module
public import SharpSparseBases.AlgorithmMachineUnaryBinary
public import SharpSparseBases.AlgorithmMachineStackLinker
public import SharpSparseBases.AlgorithmMachineBitmap
public import SharpSparseBases.AlgorithmMachineProductTape
import Mathlib.Tactic

/-! Actual mask popcount preserving the literal input mask. Each selected
bit contributes one paid unary token; the fixed-width binary result is
computed by the verified physical ripple-carry unary conversion. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MaskCount
open Turing Turing.TM2to1 StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | mask | rev | count | word | work | flag
deriving DecidableEq, Repr, Fintype
inductive Phase
  | read (seen:Bool) | restore (seen:Bool) | convert (seen:Bool) (p:UnaryBinary.Phase)
  | emit (seen:Bool) | done
deriving DecidableEq, Repr
instance : Inhabited Phase:=⟨.read false⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
abbrev Cfg:=TM2.Cfg Alphabet Phase Register

def slot : UnaryBinary.Bank→Bank
  | .count=>.count | .word=>.word | .work=>.work
def layout:Layout UnaryBinary.Alphabet Alphabet:=
  ⟨⟨slot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
  | .read seen=>.pop .mask (fun _ b=>b) (.branch Option.isSome
      (.push .rev (fun b=>b.getD false) (.branch (·=some true)
        (.push .count (fun _=>true) (go (.read true))) (go (.read seen))))
      (go (.restore seen)))
  | .restore seen=>.pop .rev (fun _ b=>b) (.branch Option.isSome
      (.push .mask (fun b=>b.getD false) (go (.restore seen))) (go (.convert seen .next)))
  | .convert seen p=>relocate layout (Phase.convert seen) (fun _=>.emit seen) (UnaryBinary.machine p)
  | .emit seen=>.push .flag (fun _=>seen) (go .done)
  | .done=>.halt

def owners (mask rev count word work flag:List Bool):Bank→List Bool
  | .mask=>mask | .rev=>rev | .count=>count | .word=>word | .work=>work | .flag=>flag
def cfg (p:Option Phase) (r:Register) (mask rev count word work flag:List Bool):Cfg:=
  ⟨p,r,owners mask rev count word work flag⟩

def ones (xs:List Bool):ℕ:=xs.count true

theorem ones_le_length (xs:List Bool):ones xs≤xs.length:=by
  unfold ones
  exact List.count_le_length

theorem ones_cons (x:Bool) (xs:List Bool):ones (x::xs)=ones xs+x.toNat:=by
  cases x <;> simp [ones]

theorem any_eq_positive (xs:List Bool):xs.any id=decide (0<ones xs) := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>cases x <;> simp [ones_cons,ih]

theorem stack_calls (p:Phase):stackCalls (machine p)≤3 := by
  cases p with
  | read s=>cases s <;> decide
  | restore s=>cases s <;> decide
  | convert s p=>rw [machine,relocate_calls];exact (UnaryBinary.stack_calls p).trans (by decide)
  | emit s=>cases s <;> decide
  | done=>decide

set_option linter.unusedSimpArgs false in
theorem readStep (seen x:Bool) (xs rev count word:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.read seen)) r (x::xs) rev count word [] [])=
      some (cfg (some (.read (seen||x))) (some x) xs (x::rev) (List.replicate x.toNat true++count) word [] []) := by
  cases x <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  all_goals funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem readEnd (seen:Bool) (rev count word:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.read seen)) r [] rev count word [] [])=
      some (cfg (some (.restore seen)) none [] rev count word [] []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem readRun (seen:Bool) (xs rev count word:List Bool) (r:Register) :
    Ticks (TM2.step machine) (xs.length+1)
      (cfg (some (.read seen)) r xs rev count word [] [])
      (cfg (some (.restore (seen||xs.any id))) none [] (xs.reverse++rev)
         (List.replicate (ones xs) true++count) word [] []) := by
  induction xs generalizing seen rev count r with
  | nil=>simpa [ones] using ticks_one (readEnd seen rev count word r)
  | cons x xs ih=>
    have h1:=ticks_one (readStep seen x xs rev count word r)
    have h2:=ih (seen||x) (x::rev) (List.replicate x.toNat true++count) (some x)
    have H:=ticks_join h1 h2
    have he:List.replicate (ones xs) true++(List.replicate x.toNat true++count)=List.replicate (ones (x::xs)) true++count:=by
      rw [ones_cons,List.replicate_add,List.append_assoc]
    rw [he] at H
    simpa [List.reverse_cons,List.append_assoc,Bool.or_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using H

set_option linter.unusedSimpArgs false in
theorem restoreStep (seen x:Bool) (mask rev count word:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.restore seen)) r mask (x::rev) count word [] [])=
      some (cfg (some (.restore seen)) (some x) (x::mask) rev count word [] []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext k;cases k <;> rfl

set_option linter.unusedSimpArgs false in
theorem restoreEnd (seen:Bool) (mask count word:List Bool) (r:Register) :
    TM2.step machine (cfg (some (.restore seen)) r mask [] count word [] [])=
      some (cfg (some (.convert seen .next)) none mask [] count word [] []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

theorem restoreRun (seen:Bool) (mask rev count word:List Bool) (r:Register) :
    Ticks (TM2.step machine) (rev.length+1)
      (cfg (some (.restore seen)) r mask rev count word [] [])
      (cfg (some (.convert seen .next)) none (rev.reverse++mask) [] count word [] []) := by
  induction rev generalizing mask r with
  | nil=>simpa using ticks_one (restoreEnd seen mask count word r)
  | cons x xs ih=>
    simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ticks_join (ticks_one (restoreStep seen x mask xs count word r)) (ih (x::mask) (some x))

theorem convertRun (seen:Bool) (mask:List Bool) (w n:ℕ) (h:n<2^w) :
    Ticks (TM2.step machine) (n*(2*w+3)+2)
      (cfg (some (.convert seen .next)) none mask [] (List.replicate n true) (bits w 0) [] [])
      (cfg (some (.emit seen)) none mask [] [] (bits w n) [] []) := by
  have ht:=UnaryBinary.encoded_convert w n none h
  have hrel:Related layout (Phase.convert seen) (fun _=>.emit seen)
      (UnaryBinary.cfg .next none (List.replicate n true) (bits w 0) [])
      (cfg (some (.convert seen .next)) none mask [] (List.replicate n true) (bits w 0) [] []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> change List.map id _ = _ <;> rw [List.map_id] <;> rfl
  obtain ⟨t,ht,he,hf⟩:=halt_to_next layout (Phase.convert seen) (fun _=>.emit seen) UnaryBinary.machine machine (fun _=>rfl) ht hrel
  have H:t=owners mask [] [] (bits w n) [] []:=by
    funext k
    cases k with
    | count=>have h:=congrFun he UnaryBinary.Bank.count;change List.map id _ = _ at h;rw [List.map_id] at h;exact h
    | word=>have h:=congrFun he UnaryBinary.Bank.word;change List.map id _ = _ at h;rw [List.map_id] at h;exact h
    | work=>have h:=congrFun he UnaryBinary.Bank.work;change List.map id _ = _ at h;rw [List.map_id] at h;exact h
    | mask=>exact hf _ (by intro k;cases k <;> decide)
    | rev=>exact hf _ (by intro k;cases k <;> decide)
    | flag=>exact hf _ (by intro k;cases k <;> decide)
  rw [H] at ht
  exact ht

theorem emitStep (seen:Bool) (mask word:List Bool) :
    TM2.step machine (cfg (some (.emit seen)) none mask [] [] word [] [])=
      some (cfg (some .done) none mask [] [] word [] [seen]) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go]
  funext k;cases k <;> rfl

def clock (w n:ℕ):ℕ:=2*n+2+n*(2*w+3)+4

theorem encoded_count (w:ℕ) (xs:List Bool) (h:xs.length<2^w) :
    ∃n≤clock w xs.length,Ticks (TM2.step machine) n
      (cfg (some (.read false)) none xs [] [] (bits w 0) [] [])
      (cfg none none xs [] [] (bits w (ones xs)) [] [decide (0<ones xs)]) := by
  have h1:=readRun false xs [] [] (bits w 0) none
  simp only [Bool.false_or,List.append_nil] at h1
  have h2:=restoreRun (xs.any id) [] xs.reverse (List.replicate (ones xs) true) (bits w 0) none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h2
  have h3:=convertRun (xs.any id) xs w (ones xs) ((ones_le_length xs).trans_lt h)
  have h4:=ticks_one (emitStep (xs.any id) xs (bits w (ones xs)))
  have h5:TM2.step machine (cfg (some .done) none xs [] [] (bits w (ones xs)) [] [xs.any id])=
      some (cfg none none xs [] [] (bits w (ones xs)) [] [xs.any id]):=rfl
  have H:=ticks_join (ticks_join (ticks_join (ticks_join h1 h2) h3) h4) (ticks_one h5)
  rw [any_eq_positive] at H
  refine ⟨_,?_,H⟩
  unfold clock
  have hb:=Nat.mul_le_mul_right (2*w+3) (ones_le_length xs)
  omega


theorem ones_mask {K:ℕ} (S:Finset (Fin K)):ones (Bitmap.mask S)=S.card := by
  rw [ones,List.count_eq_countP,Bitmap.mask,List.countP_ofFn]
  simp

theorem encoded_cardinality {K:ℕ} (w:ℕ) (S:Finset (Fin K)) (h:K<2^w) :
    ∃ n≤clock w K,Ticks (TM2.step machine) n
      (cfg (some (.read false)) none (Bitmap.mask S) [] [] (bits w 0) [] [])
      (cfg none none (Bitmap.mask S) [] [] (bits w S.card) [] [decide (0<S.card)]) := by
  simpa [Bitmap.mask_length,ones_mask] using encoded_count w (Bitmap.mask S) (by simpa [Bitmap.mask_length] using h)

def inputSize (w n:ℕ):ℕ:=w+n

theorem input_bound (w:ℕ) (xs:List Bool) :
    Bounded (cfg (some (.read false)) none xs [] [] (bits w 0) [] []).stk (inputSize w xs.length) := by
  intro k
  cases k <;> simp [cfg,owners,inputSize,bits_length]

def ordinaryClock (w n:ℕ):ℕ:=
  let t:=clock w n
  t*(1+3*(2*(inputSize w n+3*t)+3))

theorem encoded_cardinality_one_tape {K:ℕ} (w:ℕ) (S:Finset (Fin K)) (h:K<2^w) :
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock w K,
      TrCfg (cfg none none (Bitmap.mask S) [] [] (bits w S.card) [] [decide (0<S.card)]) z ∧
      Ticks (TM1.step (tr machine)) t
        (packedTape (inputSize w K) (cfg (some (.read false)) none (Bitmap.mask S) [] [] (bits w 0) [] [])) z := by
  obtain ⟨n,hn,ht⟩:=encoded_cardinality w S h
  have hb:Bounded (cfg (some (.read false)) none (Bitmap.mask S) [] [] (bits w 0) [] []).stk (inputSize w K):=by
    simpa [Bitmap.mask_length] using input_bound w (Bitmap.mask S)
  obtain ⟨z,t,hclock,hrel,hrun⟩:=translate_run machine ht (packedTape_related _ _ hb) _ 3 hb stack_calls
  refine ⟨z,t,hclock.trans ?_,hrel,hrun⟩
  unfold ordinaryClock
  exact Nat.mul_le_mul hn (by omega)

end SharpSparseBases.Algorithm.Binary.MaskCount

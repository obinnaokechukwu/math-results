module
public import SharpSparseBases.AlgorithmMachineWordCompare
public import SharpSparseBases.AlgorithmMachineBinaryLog
public import SharpSparseBases.AlgorithmMachineStackLinker
import Mathlib.Tactic

/-! Actual integer floor-log ratio by repeated physical doubling and
preserving comparisons; unary answer max(1, floor log₂(A/B)). -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RatioLog
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler
inductive Bank | cmp (k:WordCompare.Bank) | count
deriving DecidableEq,Repr,Fintype
inductive Phase | cmp (first:Bool) (q:WordCompare.Phase) | decision (first:Bool) |
  shiftRead | dropHigh | shiftBack | pushZero | ensure | done | error
deriving DecidableEq,Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def layout:Layout WordCompare.Alphabet Alphabet:=⟨⟨Bank.cmp,fun _ _ h=>Bank.cmp.inj h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
  | .cmp first q=>relocate layout (Phase.cmp first) (fun _=>.decision first) (WordCompare.machine q)
  | .decision first=>.branch (·=some true)
      (if first then go .shiftRead else .push .count (fun _=>false) (go .shiftRead)) (go .ensure)
  | .shiftRead=>.pop (.cmp .right) (fun _ b=>b) (.branch Option.isSome
      (.push (.cmp .saveRight) (fun b=>b.getD false) (go .shiftRead)) (go .dropHigh))
  | .dropHigh=>.pop (.cmp .saveRight) (fun _ b=>b) (.branch (·=some false) (go .shiftBack) (go .error))
  | .shiftBack=>.pop (.cmp .saveRight) (fun _ b=>b) (.branch Option.isSome
      (.push (.cmp .right) (fun b=>b.getD false) (go .shiftBack)) (go .pushZero))
  | .pushZero=>.push (.cmp .right) (fun _=>false) (.load (fun _=>none) (go (.cmp false (.left false))))
  | .ensure=>.peek .count (fun _ b=>b) (.branch Option.isSome (go .done) (.push .count (fun _=>false) (go .done)))
  | .done=>.load (fun _=>none) .halt
  | .error=>.halt

def owners (a b s c:List Bool):Bank→List Bool
  | .cmp k=>WordCompare.owners a b [] s k
  | .count=>c
def cfg (p:Option Phase) (r:Register) (a b s c:List Bool):Cfg:=⟨p,r,owners a b s c⟩

theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by
  cases p with
  | cmp first q=>rw [machine,relocate_calls];exact WordCompare.stack_calls q
  | decision first=>cases first <;> decide
  | _=>decide

theorem compareRun (first:Bool) (w A B:ℕ) (ha:A<2^w) (hb:B<2^w) (c:List Bool):
    Ticks (TM2.step machine) (4*w+4)
      (cfg (some (.cmp first (.left false))) none (bits w A) (bits w B) [] c)
      (cfg (some (.decision first)) (some (decide (B≤A))) (bits w A) (bits w B) [] c) := by
  have h:=WordCompare.encoded_compare w A B ha hb
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next layout (Phase.cmp first) (fun _=>.decision first)
    WordCompare.machine machine (fun _=>rfl) h (b:=cfg (some (.cmp first (.left false))) none (bits w A) (bits w B) [] c) (by
      refine ⟨rfl,rfl,?_⟩
      funext k
      change List.map id _ = _
      rw [List.map_id]
      cases k <;> rfl)
  have he:t=owners (bits w A) (bits w B) [] c:=by
    funext k
    cases k with
    | cmp j=>
      have hh:=congrFun hp j
      change List.map id (t (.cmp j))=_ at hh
      rw [List.map_id] at hh
      exact hh
    | count=>exact hf _ (fun j h=>by cases h)
  rw [he] at ht
  exact ht

set_option linter.unusedSimpArgs false in
private theorem decisionTrue (first:Bool) (a b c:List Bool):
    TM2.step machine (cfg (some (.decision first)) (some true) a b [] c)=
      some (cfg (some .shiftRead) (some true) a b [] (if first then c else false::c)) := by
  cases first <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,WordCompare.owners,go,Function.update]
  funext k;cases k with | cmp k=>cases k <;> rfl | _=>rfl

private theorem decisionFalse (first:Bool) (a b c:List Bool):
    TM2.step machine (cfg (some (.decision first)) (some false) a b [] c)=
      some (cfg (some .ensure) (some false) a b [] c) := by
  cases first <;> rfl

set_option linter.unusedSimpArgs false in
private theorem shiftReadStep (b:Bool) (a x s c:List Bool) (reg:Register) :
    TM2.step machine (cfg (some .shiftRead) reg a (b::x) s c)=
      some (cfg (some .shiftRead) (some b) a x (b::s) c) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,WordCompare.owners,go,Function.update]
  funext k;cases k with | cmp k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem shiftReadEnd (a s c:List Bool) (reg:Register):
    TM2.step machine (cfg (some .shiftRead) reg a [] s c)=
      some (cfg (some .dropHigh) none a [] s c) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,WordCompare.owners,go,Function.update]

theorem shiftReadRun (a b s c:List Bool) (reg:Register):
    Ticks (TM2.step machine) (b.length+1)
      (cfg (some .shiftRead) reg a b s c)
      (cfg (some .dropHigh) none a [] (b.reverse++s) c):=by
  induction b generalizing s reg with
  | nil=>exact ticks_one (shiftReadEnd a s c reg)
  | cons b x ih=>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm] using
      Ticks.cons (shiftReadStep b a x s c reg) (ih (b::s) (some b))

set_option linter.unusedSimpArgs false in
private theorem dropHighStep (a s c:List Bool):
    TM2.step machine (cfg (some .dropHigh) none a [] (false::s) c)=
      some (cfg (some .shiftBack) (some false) a [] s c):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,WordCompare.owners,go,Function.update]
  funext k;cases k with | cmp k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem shiftBackStep (b:Bool) (a x s c:List Bool) (reg:Register):
    TM2.step machine (cfg (some .shiftBack) reg a x (b::s) c)=
      some (cfg (some .shiftBack) (some b) a (b::x) s c):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,WordCompare.owners,go,Function.update]
  funext k;cases k with | cmp k=>cases k <;> rfl | _=>rfl

set_option linter.unusedSimpArgs false in
private theorem shiftBackEnd (a x c:List Bool) (reg:Register):
    TM2.step machine (cfg (some .shiftBack) reg a x [] c)=
      some (cfg (some .pushZero) none a x [] c):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,WordCompare.owners,go,Function.update]

theorem shiftBackRun (a x s c:List Bool) (reg:Register):
    Ticks (TM2.step machine) (s.length+1)
      (cfg (some .shiftBack) reg a x s c)
      (cfg (some .pushZero) none a (s.reverse++x) [] c):=by
  induction s generalizing x reg with
  | nil=>exact ticks_one (shiftBackEnd a x c reg)
  | cons b s ih=>
    simpa [List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm] using
      Ticks.cons (shiftBackStep b a x s c reg) (ih (b::x) (some b))

set_option linter.unusedSimpArgs false in
private theorem pushZeroStep (a x c:List Bool):
    TM2.step machine (cfg (some .pushZero) none a x [] c)=
      some (cfg (some (.cmp false (.left false))) none a (false::x) [] c):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,WordCompare.owners,go,Function.update]
  funext k;cases k with | cmp k=>cases k <;> rfl | _=>rfl

theorem bits_append_zero (w B:ℕ) (h:B<2^w):
    bits (w+1) B=bits w B++[false]:=by
  apply ConditionalMachine.value_word_inj
  · simp [bits_length]
  · rw [value_bits (h.trans (by rw [pow_succ];omega)),BinaryLog.value_append_bit,value_bits h]
    simp

theorem doubleRun (w A B:ℕ) (h:2*B<2^w) (hw:0<w) (c:List Bool):
    Ticks (TM2.step machine) (2*w+3)
      (cfg (some .shiftRead) (some true) (bits w A) (bits w B) [] c)
      (cfg (some (.cmp false (.left false))) none (bits w A) (bits w (2*B)) [] c):=by
  obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : w≠0)
  have hb:B<2^v:=by rw [pow_succ] at h;omega
  have h1:=shiftReadRun (bits (v+1) A) (bits (v+1) B) [] c (some true)
  simp only [bits_length,List.append_nil] at h1
  rw [bits_append_zero v B hb] at h1
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.singleton_append,List.nil_append] at h1
  have h2:=ticks_one (dropHighStep (bits (v+1) A) (bits v B).reverse c)
  have h3:=shiftBackRun (bits (v+1) A) [] (bits v B).reverse c (some false)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse,bits_length] at h3
  have h4:=ticks_one (pushZeroStep (bits (v+1) A) (bits v B) c)
  have ht:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
  have he:bits (v+1) (2*B)=false::bits v B:=by simp [bits,Nat.mul_comm]
  rw [he,bits_append_zero v B hb]
  convert ht using 1 ; omega

def hitClock (w:ℕ):ℕ:=6*w+8

theorem hitRun (first:Bool) (w A B:ℕ) (ha:2*A<2^w) (hb:B≤A) (hw:0<w) (c:List Bool):
    Ticks (TM2.step machine) (hitClock w)
      (cfg (some (.cmp first (.left false))) none (bits w A) (bits w B) [] c)
      (cfg (some (.cmp false (.left false))) none (bits w A) (bits w (2*B)) [] (if first then c else false::c)):=by
  have h1:=compareRun first w A B (by omega : A<2^w) (by omega : B<2^w) c
  rw [decide_eq_true hb] at h1
  have h2:=ticks_one (decisionTrue first (bits w A) (bits w B) c)
  have h3:=doubleRun w A B (by omega) hw (if first then c else false::c)
  convert ticks_join (ticks_join h1 h2) h3 using 1 ; unfold hitClock; omega

def adjusted (first:Bool) (n:ℕ):ℕ:=if first then n-1 else n

theorem hitsRun (first:Bool) (w A B n:ℕ) (hn:0<n) (ha:2*A<2^w)
    (hb:B*2^(n-1)≤A) (hw:0<w) (c:List Bool):
    Ticks (TM2.step machine) (n*hitClock w)
      (cfg (some (.cmp first (.left false))) none (bits w A) (bits w B) [] c)
      (cfg (some (.cmp false (.left false))) none (bits w A) (bits w (B*2^n)) [] (List.replicate (adjusted first n) false++c)):=by
  induction n generalizing first B c with
  | zero=>omega
  | succ n ih=>
    have hb0:B≤A:=(Nat.le_mul_of_pos_right B (pow_pos (by decide : 0<(2:ℕ)) n)).trans (by simpa using hb)
    have h1:=hitRun first w A B ha hb0 hw c
    by_cases hz:n=0
    · subst n
      cases first <;> simpa [adjusted,Nat.mul_comm] using h1
    · have hn:0<n:=by omega
      have hp:2*B*2^(n-1)≤A:=by
        have hh:n-1+1=n:=by omega
        change B*2^n≤A at hb
        rw [←hh,pow_succ'] at hb
        simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using hb
      have h2:=ih false (2*B) hn hp (if first then c else false::c)
      have h:=ticks_join h1 h2
      have hpow:2*B*2^n=B*2^(n+1):=by rw [pow_succ'];ring
      rw [hpow] at h
      cases first <;> simpa [adjusted,List.replicate_succ',List.append_assoc,Nat.succ_mul,Nat.add_comm] using h

set_option linter.unusedSimpArgs false in
private theorem ensureEmpty (a b:List Bool):
    TM2.step machine (cfg (some .ensure) (some false) a b [] [])=
      some (cfg (some .done) none a b [] [false]):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,WordCompare.owners,go,Function.update]
  funext k;cases k with | cmp k=>cases k <;> rfl | _=>rfl

private theorem ensureNonempty (a b c:List Bool) (x:Bool):
    TM2.step machine (cfg (some .ensure) (some false) a b [] (x::c))=
      some (cfg (some .done) (some x) a b [] (x::c)):=rfl

theorem stopRun (first:Bool) (w A B:ℕ) (ha:A<2^w) (hb:B<2^w) (hstop:A<B) (n:ℕ):
    Ticks (TM2.step machine) (4*w+7)
      (cfg (some (.cmp first (.left false))) none (bits w A) (bits w B) [] (List.replicate n false))
      (cfg none none (bits w A) (bits w B) [] (List.replicate (max 1 n) false)):=by
  have h1:=compareRun first w A B ha hb (List.replicate n false)
  rw [decide_eq_false_iff_not.mpr (not_le_of_gt hstop)] at h1
  have h2:=ticks_one (decisionFalse first (bits w A) (bits w B) (List.replicate n false))
  cases n with
  | zero=>
    have h3:=ticks_one (ensureEmpty (bits w A) (bits w B))
    have h4:TM2.step machine (cfg (some .done) none (bits w A) (bits w B) [] [false])=some (cfg none none (bits w A) (bits w B) [] [false]):=rfl
    simpa [Nat.add_assoc] using ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one h4)
  | succ n=>
    have h3:=ticks_one (ensureNonempty (bits w A) (bits w B) (List.replicate n false) false)
    have h4:TM2.step machine (cfg (some .done) (some false) (bits w A) (bits w B) [] (List.replicate (n+1) false))=some (cfg none none (bits w A) (bits w B) [] (List.replicate (n+1) false)):=rfl
    have h:=ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one h4)
    simpa [List.replicate_succ,max_eq_right (by omega : 1≤n+1),Nat.add_assoc] using h

theorem encoded_ratio_log (w A B:ℕ) (ha:2*A<2^w) (hb:B<2^w) (hB:0<B) (hw:0<w):
    ∃ n≤(w+1)*hitClock w+4*w+7,
      Ticks (TM2.step machine) n
        (cfg (some (.cmp true (.left false))) none (bits w A) (bits w B) [] [])
        (cfg none none (bits w A) (bits w (if B≤A then B*2^(Nat.log 2 (A/B)+1) else B)) []
          (List.replicate (max 1 (Nat.log 2 (A/B))) false)):=by
  by_cases h:B≤A
  · let k:=Nat.log 2 (A/B)
    have hq:0<A/B:=Nat.div_pos h hB
    have hklo:2^k≤A/B:=Nat.pow_log_le_self 2 (by omega)
    have hkhi:A/B<2^(k+1):=Nat.lt_pow_succ_log_self (by decide) _
    have hlow:B*2^k≤A:=by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hB).mp hklo
    have hhigh:A<B*2^(k+1):=by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hB).mp hkhi
    have hfit:B*2^(k+1)<2^w:=by rw [pow_succ,←Nat.mul_assoc];omega
    have hk:k<w:=Nat.log_lt_of_lt_pow' (by omega) ((Nat.div_le_self A B).trans_lt (by omega))
    have h1:=hitsRun true w A B (k+1) (by omega) ha (by simpa using hlow) hw []
    simp only [adjusted,List.append_nil,Nat.add_sub_cancel] at h1
    have h2:=stopRun false w A (B*2^(k+1)) (by omega) hfit hhigh k
    refine ⟨(k+1)*hitClock w+(4*w+7),?_,?_⟩
    · have hh:=Nat.mul_le_mul_right (hitClock w) (show k+1≤w+1 by omega);omega
    · simpa [h,k,adjusted] using ticks_join h1 h2
  · have hq:A/B=0:=Nat.div_eq_of_lt (lt_of_not_ge h)
    exact ⟨4*w+7,by omega,by simpa [h,hq] using stopRun true w A B (by omega) hb (lt_of_not_ge h) 0⟩

end SharpSparseBases.Algorithm.Binary.RatioLog

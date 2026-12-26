module
public import SharpSparseBases.AlgorithmMachineCountedStackCompiler

/-! Actual signed magnitude from a pair of nonnegative accumulator
words. Two parallel literal ripple-borrow subtractions consume the
words, the final borrow chooses the nonnegative difference, and the
losing word is physically drained. The fixed output owner is high-first
for the raw score numerator field. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SignedMagnitude
open Turing ConditionalTM2 CountedStackCompiler
inductive Bank | pos | neg | forward | backward | work | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase
 | left (p n : Bool) | right (p n x : Bool) | drain (a : Bool)
 | reverse (a : Bool) | emit (a : Bool) | done (a : Bool) | error
deriving DecidableEq, Repr, Fintype
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def win (a : Bool) : Bank:=if a then .forward else .backward
def lose (a : Bool) : Bank:=if a then .backward else .forward
def machine : Phase→Stmt
 | .left p n=>.pop .pos (fun _ x=>x) (.goto fun r=>r.elim (.drain !p) (Phase.right p n))
 | .right p n x=>.pop .neg (fun _ y=>y) (.branch Option.isSome
    (.push .forward (fun r=>(cell x (r.getD false) p).1)
      (.push .backward (fun r=>(cell (r.getD false) x n).1)
        (.goto fun r=>.left (cell x (r.getD false) p).2 (cell (r.getD false) x n).2))) (.goto fun _=>.error))
 | .drain a=>.pop (lose a) (fun _ x=>x) (.goto fun r=>if r.isSome then .drain a else .reverse a)
 | .reverse a=>.pop (win a) (fun _ x=>x) (.branch Option.isSome
      (.push .work (fun r=>r.getD false) (.goto fun _=>.reverse a)) (.goto fun _=>.emit a))
 | .emit a=>.pop .work (fun _ x=>x) (.branch Option.isSome
      (.push .out (fun r=>r.getD false) (.goto fun _=>.emit a)) (.goto fun _=>.done a))
 | .done a=>.load (fun _=>some a) .halt
 | .error=>.halt
def owners (pos neg fw bw work out : List Bool) : Bank→List Bool
 | .pos=>pos | .neg=>neg | .forward=>fw | .backward=>bw | .work=>work | .out=>out
def cfg (p : Phase) (r : Reg) (pos neg fw bw work out : List Bool) : Cfg:=
  ⟨some p,r,owners pos neg fw bw work out⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide +revert

set_option linter.unusedSimpArgs false in
theorem pair_step (p n x y : Bool) (xs ys fw bw : List Bool) (r : Reg) :
    Ticks (TM2.step machine) 2 (cfg (.left p n) r (x::xs) (y::ys) fw bw [] [])
      (cfg (.left (cell x y p).2 (cell y x n).2) (some y) xs ys
        ((cell x y p).1::fw) ((cell y x n).1::bw) [] []) := by
  refine .cons (b:=cfg (.right p n x) (some x) xs (y::ys) fw bw [] []) ?_ (.cons ?_ (.nil _))
  all_goals
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,Function.update]
    funext k;cases k <;> rfl

theorem pair_run (p n : Bool) (xs ys fw bw : List Bool) (r : Reg) (h : xs.length=ys.length) :
    ∃ z,Ticks (TM2.step machine) (2*xs.length)
      (cfg (.left p n) r xs ys fw bw [] [])
      (cfg (.left (subtract xs ys p).2 (subtract ys xs n).2) z [] []
        ((subtract xs ys p).1.reverse++fw) ((subtract ys xs n).1.reverse++bw) [] []) := by
  induction xs generalizing ys p n fw bw r with
  | nil=>cases ys with
    | nil=>exact ⟨r,.nil _⟩
    | cons y ys=>simp at h
  | cons x xs ih=>cases ys with
    | nil=>simp at h
    | cons y ys=>
      have hlen:xs.length=ys.length:=by simpa using h
      have h1:=pair_step p n x y xs ys fw bw r
      obtain ⟨z,h2⟩:=ih (cell x y p).2 (cell y x n).2 ys ((cell x y p).1::fw) ((cell y x n).1::bw) (some y) hlen
      refine ⟨z,?_⟩
      simpa [subtract,List.reverse_cons,List.append_assoc,Nat.mul_succ,Nat.add_comm] using ticks_join h1 h2

def phaseCfg (p : Phase) (a : Bool) (r : Reg) (good bad work out : List Bool) : Cfg:=
  cfg p r [] [] (if a then good else bad) (if a then bad else good) work out
set_option linter.unusedSimpArgs false in
theorem drain_step (a x : Bool) (good bad : List Bool) (r : Reg) :
    TM2.step machine (phaseCfg (.drain a) a r good (x::bad) [] [])=
      some (phaseCfg (.drain a) a (some x) good bad [] []) := by
  cases a <;> simp [TM2.step,TM2.stepAux,machine,phaseCfg,cfg,owners,lose,Function.update] <;> funext k <;> cases k <;> rfl
theorem drain_run (a : Bool) (good bad : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) bad.length
      (phaseCfg (.drain a) a r good bad [] []) (phaseCfg (.drain a) a z good [] [] []) := by
  induction bad generalizing r with
  | nil=>exact ⟨r,.nil _⟩
  | cons x bad ih=>obtain ⟨z,h⟩:=ih (some x);exact ⟨z,Ticks.cons (drain_step a x good bad r) h⟩
set_option linter.unusedSimpArgs false in
theorem reverse_step (a x : Bool) (good work : List Bool) (r : Reg) :
    TM2.step machine (phaseCfg (.reverse a) a r (x::good) [] work [])=
      some (phaseCfg (.reverse a) a (some x) good [] (x::work) []) := by
  cases a <;> simp [TM2.step,TM2.stepAux,machine,phaseCfg,cfg,owners,win,Function.update] <;> funext k <;> cases k <;> rfl
theorem reverse_run (a : Bool) (good work : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) good.length
      (phaseCfg (.reverse a) a r good [] work []) (phaseCfg (.reverse a) a z [] [] (good.reverse++work) []) := by
  induction good generalizing work r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x good ih=>
    obtain ⟨z,h⟩:=ih (x::work) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (reverse_step a x good work r) h⟩
set_option linter.unusedSimpArgs false in
theorem emit_step (a x : Bool) (work out : List Bool) (r : Reg) :
    TM2.step machine (phaseCfg (.emit a) a r [] [] (x::work) out)=
      some (phaseCfg (.emit a) a (some x) [] [] work (x::out)) := by
  cases a <;> simp [TM2.step,TM2.stepAux,machine,phaseCfg,cfg,owners,Function.update] <;> funext k <;> cases k <;> rfl
theorem emit_run (a : Bool) (work out : List Bool) (r : Reg) :
    ∃ z,Ticks (TM2.step machine) work.length
      (phaseCfg (.emit a) a r [] [] work out) (phaseCfg (.emit a) a z [] [] [] (work.reverse++out)) := by
  induction work generalizing out r with
  | nil=>exact ⟨r,by simp;exact .nil _⟩
  | cons x work ih=>
    obtain ⟨z,h⟩:=ih (x::out) (some x)
    exact ⟨z,by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons (emit_step a x work out r) h⟩

set_option linter.unusedSimpArgs false in
theorem select_run (a : Bool) (good bad : List Bool) (r : Reg) :
    Ticks (TM2.step machine) (bad.length+2*good.length+4)
      (phaseCfg (.drain a) a r good bad [] [])
      ⟨none,some a,owners [] [] [] [] [] good⟩ := by
  obtain ⟨r1,h1⟩:=drain_run a good bad r
  have h2 : TM2.step machine (phaseCfg (.drain a) a r1 good [] [] [])=
      some (phaseCfg (.reverse a) a none good [] [] []) := by
    cases a <;> simp [TM2.step,TM2.stepAux,machine,phaseCfg,cfg,owners,lose,Function.update]
  obtain ⟨r2,h3⟩:=reverse_run a good [] none
  simp only [List.append_nil] at h3
  have h4 : TM2.step machine (phaseCfg (.reverse a) a r2 [] [] good.reverse [])=
      some (phaseCfg (.emit a) a none [] [] good.reverse []) := by
    cases a <;> simp [TM2.step,TM2.stepAux,machine,phaseCfg,cfg,owners,win,Function.update]
  obtain ⟨r3,h5⟩:=emit_run a good.reverse [] none
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at h5
  have h6 : TM2.step machine (phaseCfg (.emit a) a r3 [] [] [] good)=
      some (phaseCfg (.done a) a none [] [] [] good) := by
    cases a <;> simp [TM2.step,TM2.stepAux,machine,phaseCfg,cfg,owners,Function.update]
  have h7 : TM2.step machine (phaseCfg (.done a) a none [] [] [] good)=
      some ⟨none,some a,owners [] [] [] [] [] good⟩ := by cases a <;> rfl
  have hfin:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h1 (ticks_one h2)) h3) (ticks_one h4)) h5) (ticks_one h6)) (ticks_one h7)
  convert hfin using 1;omega

def input (w p n : ℕ) : Cfg:=cfg (.left false false) none (bits w p) (bits w n) [] [] [] []
def output (w p n : ℕ) : Cfg:=⟨none,some (decide (n≤p)),owners [] [] [] [] [] (bits w ((p:ℤ)-(n:ℤ)).natAbs).reverse⟩
theorem borrow_spec (w p n : ℕ) (hp : p<2^w) (hn : n<2^w) :
    (subtract (bits w p) (bits w n) false).2=decide (p<n) := by
  have h:=subtract_spec (bits w p) (bits w n) (by simp [bits_length]) false
  have hl:=subtract_length (bits w p) (bits w n) (by simp [bits_length]) false
  have hv:=value_lt (subtract (bits w p) (bits w n) false).1
  rw [hl,bits_length] at hv
  simp [value_bits hp,value_bits hn,bits_length] at h
  cases hb:(subtract (bits w p) (bits w n) false).2 <;> simp [hb] at h ⊢ <;> omega
theorem difference_word (w p n : ℕ) (hp : p<2^w) (hn : n<2^w) (h : n≤p) :
    (subtract (bits w p) (bits w n) false).1=bits w (p-n) := by
  have hb:=borrow_spec w p n hp hn
  have hs:=subtract_spec (bits w p) (bits w n) (by simp [bits_length]) false
  rw [hb] at hs
  simp [value_bits hp,value_bits hn,bits_length,not_lt.mpr h] at hs
  apply ConditionalMachine.value_word_inj
  · rw [subtract_length _ _ (by simp [bits_length]) false,bits_length,bits_length]
  · rw [value_bits (by omega : p-n<2^w)];omega
theorem encoded_magnitude (w p n : ℕ) (hp : p<2^w) (hn : n<2^w) :
    Ticks (TM2.step machine) (5*w+5) (input w p n) (output w p n) := by
  obtain ⟨z,h⟩:=pair_run false false (bits w p) (bits w n) [] [] none (by simp [bits_length])
  simp only [bits_length,List.append_nil] at h
  let fw:=(subtract (bits w p) (bits w n) false).1.reverse
  let bw:=(subtract (bits w n) (bits w p) false).1.reverse
  let a:=decide (n≤p)
  have hb:=borrow_spec w p n hp hn
  have hsg : (!(subtract (bits w p) (bits w n) false).2)=a := by rw [hb];by_cases hh:n≤p <;> simp [a,hh]; omega
  have hnext : TM2.step machine (cfg (.left (subtract (bits w p) (bits w n) false).2
      (subtract (bits w n) (bits w p) false).2) z [] [] fw bw [] [])=
      some (cfg (.drain a) none [] [] fw bw [] []) := by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,hsg]
  have hs:=select_run a (if a then fw else bw) (if a then bw else fw) none
  have he : phaseCfg (.drain a) a none (if a then fw else bw) (if a then bw else fw) [] []=
      cfg (.drain a) none [] [] fw bw [] [] := by cases a <;> rfl
  rw [he] at hs
  have hf : fw.length=w:=by unfold fw; rw [List.length_reverse,subtract_length _ _ (by simp [bits_length]) false,bits_length]
  have hbw : bw.length=w:=by unfold bw; rw [List.length_reverse,subtract_length _ _ (by simp [bits_length]) false,bits_length]
  have hp' : (if a then fw else bw)= (bits w ((p:ℤ)-(n:ℤ)).natAbs).reverse := by
    by_cases hh:n≤p
    · simp [a,hh,fw,difference_word w p n hp hn hh]
      congr 2;omega
    · have hh':p≤n:=by omega
      simp [a,hh,bw,difference_word w n p hn hp hh']
      congr 2;omega
  have hlen : (if a then fw else bw).length=w:=by cases a <;> simp [hf,hbw]
  have hlen' : (if a then bw else fw).length=w:=by cases a <;> simp [hf,hbw]
  rw [hlen,hlen',hp'] at hs
  have hfin:=ticks_join (ticks_join h (ticks_one hnext)) hs
  rw [show (2*w+1)+(w+2*w+4)=5*w+5 by omega] at hfin
  exact hfin
end SharpSparseBases.Algorithm.Binary.SignedMagnitude

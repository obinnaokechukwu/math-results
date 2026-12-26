module
public import SharpSparseBases.AlgorithmMachineProductTape
public import SharpSparseBases.AlgorithmMachineCoeffLoad

/-! # Literal repeated product of fixed-width input words
This machine computes a cleared multiplier magnitude from its actual
numerator and denominator factors. The product owner is reversed into
the next schoolbook multiplier owner, and the retained previous factor
is drained bit by bit. The factors are read from the physical stream,
not supplied numeric products. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MultiplierProduct
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open StackLinker CountedStackCompiler

abbrev Bank := MultiplicationTM2.Bank ⊕ Bool
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | next | marker | bit | reset | mul (p : MultiplicationTM2.Phase) |
  drop | reverse | finish | done | error
deriving DecidableEq, Repr
abbrev Cfg := TM2.Cfg Alphabet Phase Register
abbrev Stmt := TM2.Stmt Alphabet Phase Register
def stream : Bank := .inr false
def result : Bank := .inr true
def layout : Layout MultiplicationTM2.Alphabet Alphabet :=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .next=>.pop stream (fun _ x=>x) (.goto fun
      | some true=>.marker | some false=>.finish | none=>.error)
  | .marker=>.pop stream (fun _ x=>x) (.goto fun
      | some true=>.bit | some false=>.reset | none=>.error)
  | .bit=>.pop stream (fun _ x=>x) (.branch Option.isSome
      (.push (.inl .factor) (fun x=>x.getD false) (go .marker)) (go .error))
  | .reset=>.load (fun _=>none) (go (.mul (.initRead,.done)))
  | .mul p=>relocate layout Phase.mul (fun _=>.drop) (MultiplicationTM2.machine p)
  | .drop=>.pop (.inl .factor) (fun _ x=>x) (.branch Option.isSome (go .drop) (go .reverse))
  | .reverse=>.pop (.inl .accumulator) (fun _ x=>x) (.branch Option.isSome
      (.push (.inl .multiplier) (fun x=>x.getD false) (go .reverse))
      (.load (fun _=>none) (go .next)))
  | .finish=>.pop (.inl .multiplier) (fun _ x=>x) (.branch Option.isSome
      (.push result (fun x=>x.getD false) (go .finish)) (go .done))
  | .done | .error=>.halt
def owners (x y p wire out : List Bool) : ∀ b,List (Alphabet b)
  | .inl .multiplier=>x | .inl .factor=>y | .inl .accumulator=>p
  | .inl _=>[] | .inr false=>wire | .inr true=>out
def cfg (p : Option Phase) (r : Register) (x y a wire out : List Bool) : Cfg :=
  ⟨p,r,owners x y a wire out⟩

def wire (w : ℕ) (ys : List ℕ) : List Bool :=
  ys.flatMap (fun y=>true::CoeffLoad.bitField (bits w y).reverse)++[false]
def input (w x : ℕ) (ys : List ℕ) : Cfg :=
  cfg (some .next) none (bits w x).reverse [] [] (wire w ys) []
def output (w x : ℕ) : Cfg := cfg none none [] [] [] [] (bits w x)

theorem stack_calls (p : Phase) : stackCalls (machine p)≤2 := by
  cases p with
  | mul p=>rw [machine,relocate_calls];exact (MultiplicationTM2.stack_calls p).trans (by decide)
  | _=>decide

set_option linter.unusedSimpArgs false in
private theorem next_step (x wire : List Bool) :
    TM2.step machine (cfg (some .next) none x [] [] (true::wire) [])=
      some (cfg (some .marker) (some true) x [] [] wire []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,stream,Function.update]
  funext b
  cases b with
  | inl b=>rw [Function.update_of_ne (by intro e;cases e)];cases b <;> rfl
  | inr b=>cases b <;> rfl

set_option linter.unusedSimpArgs false in
private theorem marker_step (x y wire : List Bool) (r : Register) :
    TM2.step machine (cfg (some .marker) r x y [] (true::wire) [])=
      some (cfg (some .bit) (some true) x y [] wire []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,stream,Function.update]
  funext b
  cases b with
  | inl b=>rw [Function.update_of_ne (by intro e;cases e)];cases b <;> rfl
  | inr b=>cases b <;> rfl

set_option linter.unusedSimpArgs false in
private theorem bit_step (x y wire : List Bool) (a : Bool) :
    TM2.step machine (cfg (some .bit) (some true) x y [] (a::wire) [])=
      some (cfg (some .marker) (some a) x (a::y) [] wire []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,stream,Function.update,go]
  funext b
  cases b with
  | inl b=>cases b <;> rfl
  | inr b=>cases b <;> rfl

set_option linter.unusedSimpArgs false in
private theorem marker_end (x y wire : List Bool) (r : Register) :
    TM2.step machine (cfg (some .marker) r x y [] (false::wire) [])=
      some (cfg (some .reset) (some false) x y [] wire []) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,stream,Function.update]
  funext b
  cases b with
  | inl b=>rw [Function.update_of_ne (by intro e;cases e)];cases b <;> rfl
  | inr b=>cases b <;> rfl

theorem field_run (x word y tail : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) (2*word.length)
      (cfg (some .marker) r x y [] (CoeffLoad.bitField word++tail) [])
      (cfg (some .marker) r' x (word.reverse++y) [] (false::tail) []) := by
  induction word generalizing r y with
  | nil=>exact ⟨r,.nil _⟩
  | cons a word ih=>
    obtain ⟨r',ht⟩:=ih (a::y) (some a)
    have hs:=Ticks.cons (marker_step x y (a::(CoeffLoad.bitField word++tail)) r)
      (Ticks.cons (bit_step x y (CoeffLoad.bitField word++tail) a) ht)
    refine ⟨r',?_⟩
    rw [show 2*(a::word).length=2*word.length+1+1 by simp;omega]
    simpa [CoeffLoad.bitField,List.reverse_cons,List.append_assoc] using hs

set_option linter.unusedSimpArgs false in
theorem drop_run (y prod tail : List Bool) (r : Register) :
    Ticks (TM2.step machine) (y.length+1)
      (cfg (some .drop) r [] y prod tail []) (cfg (some .reverse) none [] [] prod tail []) := by
  induction y generalizing r with
  | nil=>
    apply ticks_one
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  | cons a y ih=>
    have h : TM2.step machine (cfg (some .drop) r [] (a::y) prod tail [])=
        some (cfg (some .drop) (some a) [] y prod tail []) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
      funext b
      cases b with
      | inl b=>cases b <;> rfl
      | inr b=>cases b <;> rfl
    exact Ticks.cons h (ih (some a))

set_option linter.unusedSimpArgs false in
theorem reverse_run (prod x tail : List Bool) (r : Register) :
    Ticks (TM2.step machine) (prod.length+1)
      (cfg (some .reverse) r x [] prod tail [])
      (cfg (some .next) none (prod.reverse++x) [] [] tail []) := by
  induction prod generalizing x r with
  | nil=>
    apply ticks_one
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  | cons a prod ih=>
    have h : TM2.step machine (cfg (some .reverse) r x [] (a::prod) tail [])=
        some (cfg (some .reverse) (some a) (a::x) [] prod tail []) := by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
      funext b
      cases b with
      | inl b=>cases b <;> rfl
      | inr b=>cases b <;> rfl
    exact (by simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h (ih (a::x) (some a)))

theorem one_factor (w x y : ℕ) (ys : List ℕ) (hx : x<2^w) (hy : y<2^w)
    (hxy : x*y<2^w) :
    ∃ n≤20*w^2+21*w+9,Ticks (TM2.step machine) n (input w x (y::ys)) (input w (x*y) ys) := by
  let a:=(bits w x).reverse
  let b:=bits w y
  let tail:=wire w ys
  have h₁:=ticks_one (next_step a (CoeffLoad.bitField b.reverse++tail))
  obtain ⟨r,h₂⟩:=field_run a b.reverse [] tail (some true)
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,bits_length,b] at h₂
  have h₃:=ticks_one (marker_end a b tail r)
  have hreset : TM2.step machine (cfg (some .reset) (some false) a b [] tail [])=
      some (cfg (some (.mul (.initRead,.done))) none a b [] tail []) := rfl
  obtain ⟨n,hn,r',ht⟩:=MultiplicationTM2.encoded_product w x y hx hy hxy none
  have hr : Related layout Phase.mul (fun _=>.drop) (MultiplicationTM2.encodedInput w x y)
      (cfg (some (.mul (.initRead,.done))) none a b [] tail []) := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change ((owners a b [] tail []) (.inl k)).map id=_
    rw [List.map_id_fun]
    cases k <;> first | rfl | (rename_i j;cases j <;> rfl)
  obtain ⟨s,hs,hsv,hframe⟩:=halt_to_next layout Phase.mul (fun _=>.drop)
    MultiplicationTM2.machine machine (fun _=>rfl) ht hr
  have he : s=owners [] b (bits w (x*y)) tail [] := by
    funext k
    cases k with
    | inl k=>
      have h:=congrFun hsv k
      change (s (.inl k)).map id=_ at h
      rw [List.map_id_fun] at h
      exact (by cases k <;> first | exact h | (rename_i j;cases j <;> exact h))
    | inr k=>
      rw [hframe (.inr k) (by intro b e;cases e)]
      cases k <;> rfl
  rw [he] at hs
  have hd:=drop_run b (bits w (x*y)) tail r'
  have hm:=reverse_run (bits w (x*y)) [] tail none
  simp only [List.append_nil,bits_length,b] at hd hm
  have hAll:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join
    (ticks_join h₁ h₂) h₃) (ticks_one hreset)) hs) hd) hm
  refine ⟨1+2*w+1+1+n+(w+1)+(w+1),by omega,?_⟩
  simpa [input,wire,List.append_assoc,a,b,tail] using hAll

end SharpSparseBases.Algorithm.Binary.MultiplierProduct

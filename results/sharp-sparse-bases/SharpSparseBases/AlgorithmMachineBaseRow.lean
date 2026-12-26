module
public import SharpSparseBases.AlgorithmMachineFactorTape
import Mathlib.Tactic

/-! # Actual source base-table initialization
The canonical degree enumeration places the unique zero vector first.
Thus the base row is one in the first word and zero in every other
word. A physical unary cardinality/width program builds it without
a free array initialization, preserving the zero template. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BaseRow
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

theorem baseValues (caps : Degree) :
    (degrees caps).map zeroCoeff=1::List.replicate ((degrees caps).length-1) 0 := by
  induction caps with
  | nil=>rfl
  | cons c cs ih=>
    let ds:=degrees cs
    let tail := ((List.range c).map Nat.succ).flatMap (fun i=>ds.map (i::·))
    have hlen : 0<ds.length := by
      apply List.length_pos_iff.mpr
      intro he
      have he' : degrees cs=[] := he
      rw [he'] at ih
      simp at ih
    have htail : tail.map zeroCoeff=List.replicate tail.length 0 := by
      apply List.map_eq_replicate_iff.mpr
      intro q hq
      obtain ⟨i,hi,hj⟩:=List.mem_flatMap.mp hq
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp hi
      obtain ⟨z,_,rfl⟩:=List.mem_map.mp hj
      simp [zeroCoeff]
    have hzero : (ds.map (0::·)).map zeroCoeff=ds.map zeroCoeff := by
      rw [List.map_map]
      apply List.map_congr_left
      intro z _
      simp [zeroCoeff]
    have he : degrees (c::cs)=ds.map (0::·)++tail := by
      rw [degrees,List.range_succ_eq_map,List.flatMap_cons]
    rw [he,List.map_append,hzero,ih,htail]
    simp only [List.length_append,List.length_map,List.cons_append,List.cons.injEq,true_and]
    rw [←List.replicate_add]
    congr 1
    have hd : ds.length=(degrees cs).length := rfl
    omega

theorem baseRow_bits (caps : Degree) (w : ℕ) (hw : 0<w) :
    encodeRow w (baseTable caps)=true::List.replicate ((degrees caps).length*w-1) false := by
  have hd : 0<(degrees caps).length := by
    have h:=congrArg List.length (baseValues caps)
    simp at h
    omega
  have hb (n : ℕ) : bits n 0=List.replicate n false := RowLoop.bits_zero n
  have ho : bits w 1=true::List.replicate (w-1) false := by
    cases w with
    | zero=>omega
    | succ w=>simp [bits,hb]
  unfold encodeRow baseTable
  rw [List.flatMap_map]
  change (degrees caps).flatMap (fun q=>bits w (zeroCoeff q))=_
  rw [←show ((degrees caps).map zeroCoeff).flatMap (bits w)=_ from List.flatMap_map zeroCoeff (bits w) (degrees caps)]
  rw [baseValues,List.flatMap_cons,ho]
  have hh : (List.replicate ((degrees caps).length-1) 0).flatMap (bits w)=
      List.replicate (((degrees caps).length-1)*w) false := by
    generalize (degrees caps).length-1 = n
    induction n with
    | zero=>simp
    | succ n ih=>
      rw [List.replicate_succ,List.flatMap_cons,hb,ih,Nat.succ_mul,List.replicate_add]
      rw [←List.replicate_add,←List.replicate_add,Nat.add_comm]
  rw [hh]
  simp only [List.cons_append,List.cons.injEq,true_and]
  rw [←List.replicate_add]
  congr 1
  cases hD : (degrees caps).length with
  | zero=>omega
  | succ n=>simp [Nat.add_mul];omega

inductive Bank | count | zero | temp | row
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Register := Option Bool
inductive Phase | next | take | restore | mark | done | error
deriving DecidableEq, Repr, Fintype, Inhabited
abbrev Stmt := TM2.Stmt Alphabet Phase Register
abbrev Cfg := TM2.Cfg Alphabet Phase Register

def go (p : Phase) : Stmt := .goto fun _=>p
def machine : Phase→Stmt
  | .next=>.pop .count (fun _ x=>x) (.branch Option.isSome (go .take) (go .mark))
  | .take=>.pop .zero (fun _ x=>x) (.branch Option.isSome
      (.push .temp (fun x=>x.getD false) (.push .row (fun _=>false) (go .take))) (go .restore))
  | .restore=>.pop .temp (fun _ x=>x) (.branch Option.isSome
      (.push .zero (fun x=>x.getD false) (go .restore)) (go .next))
  | .mark=>.pop .row (fun _ x=>x) (.branch Option.isSome
      (.push .row (fun _=>true) (go .done)) (go .error))
  | .done | .error=>.halt

def owners (count zero temp row : List Bool) : ∀ k : Bank,List (Alphabet k)
  | .count=>count | .zero=>zero | .temp=>temp | .row=>row

def cfg (p : Option Phase) (r : Register) (count zero temp row : List Bool) : Cfg :=
  ⟨p,r,owners count zero temp row⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by cases p <;> decide

set_option linter.unusedSimpArgs false in
private theorem nextStep (count zero temp row : List Bool) (r : Register) :
    TM2.step machine (cfg (some .next) r (false::count) zero temp row)=
      some (cfg (some .take) (some false) count zero temp row) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext b
  cases b <;> rfl

set_option linter.unusedSimpArgs false in
private theorem nextEnd (zero temp row : List Bool) (r : Register) :
    TM2.step machine (cfg (some .next) r [] zero temp row)=
      some (cfg (some .mark) none [] zero temp row) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem takeStep (count zero temp row : List Bool) (a : Bool) (r : Register) :
    TM2.step machine (cfg (some .take) r count (a::zero) temp row)=
      some (cfg (some .take) (some a) count zero (a::temp) (false::row)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext b
  cases b <;> rfl

set_option linter.unusedSimpArgs false in
private theorem takeEnd (count temp row : List Bool) (r : Register) :
    TM2.step machine (cfg (some .take) r count [] temp row)=
      some (cfg (some .restore) none count [] temp row) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem restoreStep (count zero temp row : List Bool) (a : Bool) (r : Register) :
    TM2.step machine (cfg (some .restore) r count zero (a::temp) row)=
      some (cfg (some .restore) (some a) count (a::zero) temp row) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext b
  cases b <;> rfl

set_option linter.unusedSimpArgs false in
private theorem restoreEnd (count zero row : List Bool) (r : Register) :
    TM2.step machine (cfg (some .restore) r count zero [] row)=
      some (cfg (some .next) none count zero [] row) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]

set_option linter.unusedSimpArgs false in
private theorem markStep (zero row : List Bool) (r : Register) :
    TM2.step machine (cfg (some .mark) r [] zero [] (false::row))=
      some (cfg (some .done) (some false) [] zero [] (true::row)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,go,Function.update]
  funext b
  cases b <;> rfl

private theorem haltStep (zero row : List Bool) (r : Register) :
    TM2.step machine (cfg (some .done) r [] zero [] row)=
      some (cfg none r [] zero [] row) := rfl

private theorem replicateFalse_cons (n : ℕ) (l : List Bool) :
    List.replicate n false++false::l=false::(List.replicate n false++l) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [List.replicate_succ,List.cons_append,ih]

theorem takeRun (count zero temp row : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) zero.length
      (cfg (some .take) r count zero temp row)
      (cfg (some .take) r' count [] (zero.reverse++temp) (List.replicate zero.length false++row)) := by
  induction zero generalizing r temp row with
  | nil=>exact ⟨r,.nil _⟩
  | cons a zero ih=>
    obtain ⟨r',ht⟩:=ih (a::temp) (false::row) (some a)
    have hs:=Ticks.cons (takeStep count zero temp row a r) ht
    rw [replicateFalse_cons] at hs
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc,List.replicate_succ] using hs⟩

theorem restoreRun (count zero temp row : List Bool) (r : Register) :
    ∃ r',Ticks (TM2.step machine) temp.length
      (cfg (some .restore) r count zero temp row)
      (cfg (some .restore) r' count (temp.reverse++zero) [] row) := by
  induction temp generalizing r zero with
  | nil=>exact ⟨r,.nil _⟩
  | cons a temp ih=>
    obtain ⟨r',ht⟩:=ih (a::zero) (some a)
    exact ⟨r',by simpa [List.reverse_cons,List.append_assoc] using
      (Ticks.cons (restoreStep count zero temp row a r) ht)⟩

theorem append_word (count zero row : List Bool) (r : Register) :
    Ticks (TM2.step machine) (2*zero.length+3)
      (cfg (some .next) r (false::count) zero [] row)
      (cfg (some .next) none count zero [] (List.replicate zero.length false++row)) := by
  have h₁:=ticks_one (nextStep count zero [] row r)
  obtain ⟨r₂,h₂⟩:=takeRun count zero [] row (some false)
  simp only [List.append_nil] at h₂
  have h₃:=ticks_one (takeEnd count zero.reverse (List.replicate zero.length false++row) r₂)
  obtain ⟨r₄,h₄⟩:=restoreRun count [] zero.reverse (List.replicate zero.length false++row) none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h₄
  have h₅:=ticks_one (restoreEnd count zero (List.replicate zero.length false++row) r₄)
  rw [show 2*zero.length+3=1+zero.length+1+zero.length+1 by omega]
  exact ticks_join (ticks_join (ticks_join (ticks_join h₁ h₂) h₃) h₄) h₅

theorem zero_rows (D : ℕ) (zero row : List Bool) :
    Ticks (TM2.step machine) (D*(2*zero.length+3))
      (cfg (some .next) none (List.replicate D false) zero [] row)
      (cfg (some .next) none [] zero [] (List.replicate (D*zero.length) false++row)) := by
  induction D generalizing row with
  | zero=>simpa using (Ticks.nil (cfg (some .next) none [] zero [] row))
  | succ D ih=>
    have h₁:=append_word (List.replicate D false) zero row none
    have h₂:=ih (List.replicate zero.length false++row)
    have ht:=ticks_join h₁ h₂
    rw [show (D+1)*(2*zero.length+3)=(2*zero.length+3)+D*(2*zero.length+3) by ring]
    have hr : List.replicate ((D+1)*zero.length) false =
        List.replicate (D*zero.length) false++List.replicate zero.length false := by
      rw [Nat.add_mul,one_mul,List.replicate_add]
    rw [List.replicate_succ,hr,List.append_assoc]
    exact ht

theorem build_base_row (caps : Degree) (w : ℕ) (hw : 0<w) :
    let D:=(degrees caps).length
    Ticks (TM2.step machine) (D*(2*w+3)+3)
      (cfg (some .next) none (List.replicate D false) (List.replicate w false) [] [])
      (cfg none (some false) [] (List.replicate w false) [] (encodeRow w (baseTable caps))) := by
  intro D
  have hd : 0<D := by
    have he:=congrArg List.length (baseValues caps)
    simp [D] at *
    omega
  have hprod : 0<D*w := Nat.mul_pos hd hw
  have hz:=zero_rows D (List.replicate w false) []
  simp only [List.length_replicate,List.append_nil] at hz
  have hr : List.replicate (D*w) false=false::List.replicate (D*w-1) false := by
    cases he : D*w with
    | zero=>omega
    | succ n=>simp [List.replicate_succ]
  rw [hr] at hz
  have h₁:=ticks_one (nextEnd (List.replicate w false) [] (false::List.replicate (D*w-1) false) none)
  have h₂:=ticks_one (markStep (List.replicate w false) (List.replicate (D*w-1) false) none)
  have h₃:=ticks_one (haltStep (List.replicate w false) (true::List.replicate (D*w-1) false) (some false))
  rw [baseRow_bits caps w hw,show D*(2*w+3)+3=D*(2*w+3)+1+1+1 by omega]
  exact ticks_join (ticks_join (ticks_join hz h₁) h₂) h₃

end SharpSparseBases.Algorithm.Binary.BaseRow

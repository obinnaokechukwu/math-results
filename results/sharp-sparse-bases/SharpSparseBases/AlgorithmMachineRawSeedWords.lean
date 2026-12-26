module
public import SharpSparseBases.AlgorithmMachineInitialMaskField
public import SharpSparseBases.AlgorithmMachineBinaryWord
import Mathlib.Tactic

/-! Physical width seeds from a raw nonempty binary word. Its bits are
read and restored, a zero word and a one word of the same width emitted.
The seed one is obtained by a real final push to the width-minus-one tail. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawSeedWords
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open InitialMaskField (Bank Alphabet Register)

theorem read_word (xs s m r:List Bool) (reg:Register):
    Ticks (TM2.step (InitialMaskField.machine false)) (xs.length+1)
      (InitialMaskField.cfg (some (.read false)) reg xs s m r)
      (InitialMaskField.cfg (some .restore) none [] (xs.reverse++s)
        (List.replicate xs.length false++m) (List.replicate xs.length false++r)):=by
  induction xs generalizing s m r reg with
  | nil=>exact ticks_one (InitialMaskField.readEnd false false s m r reg)
  | cons x xs ih=>
    have h1:=ticks_one (InitialMaskField.readStep false false x xs s m r reg)
    have h2:=ih (x::s) (false::m) (false::r) (some x)
    have h:=ticks_join h1 h2
    simpa [List.reverse_cons,List.replicate_succ',List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem restore_word (xs s m r:List Bool) (reg:Register):
    Ticks (TM2.step (InitialMaskField.machine false)) (s.length+1)
      (InitialMaskField.cfg (some .restore) reg xs s m r)
      (InitialMaskField.cfg (some .done) none (s.reverse++xs) [] m r):=by
  induction s generalizing xs reg with
  | nil=>exact ticks_one (InitialMaskField.restoreEnd false xs m r reg)
  | cons x s ih=>
    have h:=ticks_join (ticks_one (InitialMaskField.restoreStep false x xs s m r reg)) (ih (x::xs) (some x))
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using h

theorem field_word (x:Bool) (xs:List Bool):
    Ticks (TM2.step (InitialMaskField.machine false)) (2*(x::xs).length+3)
      (InitialMaskField.cfg (some (.read true)) none (x::xs) [] [] [])
      (InitialMaskField.cfg none none (x::xs) [] (List.replicate (x::xs).length false)
        (List.replicate xs.length false)):=by
  have h1:=ticks_one (InitialMaskField.readStep false true x xs [] [] [] none)
  have h2:=read_word xs [x] [false] [] (some x)
  simp only [List.append_nil] at h2
  have h3:=restore_word [] (xs.reverse++[x]) (List.replicate xs.length false++[false])
    (List.replicate xs.length false) none
  simp only [List.length_append,List.length_reverse,List.length_singleton,List.reverse_append,List.reverse_reverse,List.reverse_singleton,List.singleton_append,List.append_nil] at h3
  have h4:Ticks (TM2.step (InitialMaskField.machine false)) 1
      (InitialMaskField.cfg (some .done) none (x::xs) [] (List.replicate xs.length false++[false]) (List.replicate xs.length false))
      (InitialMaskField.cfg none none (x::xs) [] (List.replicate xs.length false++[false]) (List.replicate xs.length false)):=ticks_one rfl
  have h:=ticks_join (ticks_join (ticks_join h1 h2) h3) h4
  rw [List.length_cons,List.replicate_succ']
  convert h using 1
  omega

inductive Phase | field (q:InitialMaskField.Phase) | one | done
deriving DecidableEq,Repr,Fintype
instance : Inhabited Phase:=⟨.field (.read true)⟩
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def layout:Layout Alphabet Alphabet:=⟨Equiv.refl Bank |>.toEmbedding,fun _=>Equiv.refl Bool⟩
def machine :Phase→Stmt
  | .field q=>relocate layout Phase.field (fun _=>.one) (InitialMaskField.machine false q)
  | .one=>.push .radix (fun _=>true) (.goto fun _=>.done)
  | .done=>.halt

def cfg (p:Option Phase) (word zero one:List Bool):Cfg:=⟨p,none,InitialMaskField.owners word [] zero one⟩
def input (word:List Bool):Cfg:=cfg (some (.field (.read true))) word [] []
def output (word:List Bool):Cfg:=cfg none word (List.replicate word.length false) (true::List.replicate (word.length-1) false)

theorem oneStep (word zero one:List Bool):
    TM2.step machine (cfg (some .one) word zero one)=some (cfg (some .done) word zero (true::one)):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,InitialMaskField.owners]
  funext k;cases k <;> rfl

theorem encoded (word:List Bool) (hne:word≠[]):
    Ticks (TM2.step machine) (2*word.length+5) (input word) (output word):=by
  obtain ⟨x,xs,rfl⟩:=List.exists_cons_of_ne_nil hne
  have h:=field_word x xs
  obtain ⟨s,hs,hp,_⟩:=halt_to_next layout Phase.field (fun _=>.one)
    (InitialMaskField.machine false) machine (fun _=>rfl) h (b:=input (x::xs)) (by
      refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have he:s=InitialMaskField.owners (x::xs) [] (List.replicate (x::xs).length false) (List.replicate xs.length false):=by
    funext k
    have hh:=congrFun hp k
    change List.map id (s k)=_ at hh
    rw [List.map_id] at hh
    exact hh
  rw [he] at hs
  have h1:=ticks_one (oneStep (x::xs) (List.replicate (x::xs).length false) (List.replicate xs.length false))
  have h2:Ticks (TM2.step machine) 1 (cfg (some .done) (x::xs) (List.replicate (x::xs).length false)
      (true::List.replicate xs.length false)) (output (x::xs)):=ticks_one rfl
  have h3:=ticks_join (ticks_join hs h1) h2
  convert h3 using 1

theorem zero_bits (w:ℕ):bits w 0=List.replicate w false:=by
  induction w with
  | zero=>rfl
  | succ w ih=>simp [bits,ih,List.replicate_succ]
theorem one_bits (w:ℕ) (hw:0<w):bits w 1=true::List.replicate (w-1) false:=by
  cases w with
  | zero=>omega
  | succ w=>simp [bits,zero_bits]
theorem encoded_binary (w N:ℕ) (hw:0<w):
    Ticks (TM2.step machine) (2*w+5) (input (bits w N)) (cfg none (bits w N) (bits w 0) (bits w 1)):=by
  have h:=encoded (bits w N) (by intro he;have hh:=bits_length w N;rw [he] at hh;simp at hh;omega)
  simpa [bits_length,output,zero_bits,one_bits w hw] using h
end SharpSparseBases.Algorithm.Binary.RawSeedWords

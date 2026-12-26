module
public import SharpSparseBases.AlgorithmMachineMultiplicationTM2

/-! # Actual ordinary-tape schoolbook product for physically encoded inputs

The multi-track tape has a fixed finite alphabet (one Option Bool per
fixed stack bank). Each word is stored in reverse stack order, padded
only by blanks. This initial representation is explicit, rather than an
existential supplied tape or a free conversion during the computation. -/

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

def packStacks {K : Type} {Γ : K → Type} (w : ℕ)
    (S : ∀ k,List (Γ k)) : ListBlank (∀ k,Option (Γ k)) :=
  ListBlank.mk (List.ofFn fun i : Fin w => fun k => (S k).reverse[i.val]?)

theorem packStacks_proj {K : Type} {Γ : K → Type} (w : ℕ)
    (S : ∀ k,List (Γ k)) (hS : Bounded S w) (k : K) :
    (packStacks w S).map (proj k) = ListBlank.mk ((S k).map some).reverse := by
  apply ListBlank.ext
  intro i
  rw [packStacks,ListBlank.map_mk,ListBlank.nth_mk,List.getI_eq_getElem?_getD,
    List.getElem?_map,List.getElem?_ofFn,ListBlank.nth_mk,List.getI_eq_getElem?_getD,
    ←List.map_reverse,List.getElem?_map]
  by_cases hi : i<w
  · simp only [dite_eq_left hi,Option.map_some,proj,PointedMap.mk_val,Option.getD_some]
    cases hs : (S k).reverse[i]? <;> rfl
  · have hn : (S k).reverse[i]? = none := List.getElem?_eq_none_iff.mpr (by
      rw [List.length_reverse]; exact (hS k).trans (Nat.le_of_not_gt hi))
    simp [hi,hn]

def packedTape {K Λ σ : Type} {Γ : K → Type} (w : ℕ)
    (c : TM2.Cfg Γ Λ σ) : TapeCfg Γ Λ σ :=
  ⟨c.l.map Λ'.normal,c.var,Tape.mk' ∅ (addBottom (packStacks w c.stk))⟩

theorem packedTape_related {K Λ σ : Type} {Γ : K → Type}
    (w : ℕ) (c : TM2.Cfg Γ Λ σ) (h : Bounded c.stk w) :
    TrCfg c (packedTape w c) := by
  cases c
  exact TrCfg.mk _ (packStacks_proj _ _ h)

namespace MultiplicationTM2
instance : Inhabited Phase := ⟨(.done,.done)⟩

noncomputable instance phaseFintype : Fintype Phase := Fintype.ofFinite Phase

private theorem stmt_support (q : Stmt) : TM2.SupportsStmt Finset.univ q := by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih ih' => exact ⟨ih,ih'⟩
  | goto _ => exact fun _ => Finset.mem_univ _
  | halt => trivial

theorem finite_support : ∃ S, TM1.Supports (tr machine) S := by
  have h : TM2.Supports machine Finset.univ := ⟨Finset.mem_univ _,fun _ _ => stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def encodedInput (w x y : ℕ) : Cfg :=
  active (MultiplicationMachine.start (bits w x).reverse (bits w y)) none

theorem encodedInput_bound (w x y : ℕ) :
    Bounded (encodedInput w x y).stk w := by
  intro bankName
  cases bankName with
  | inner k => cases k <;> simp [encodedInput,active,bank,MultiplicationMachine.start,
      MultiplicationMachine.cleanInner,AdditionTM2.bank]
  | multiplier => simp [encodedInput,active,bank,MultiplicationMachine.start,bits_length]
  | factor => simp [encodedInput,active,bank,MultiplicationMachine.start,bits_length]
  | accumulator => simp [encodedInput,active,bank,MultiplicationMachine.start]
  | saved => simp [encodedInput,active,bank,MultiplicationMachine.start]
  | packet => simp [encodedInput,active,bank,MultiplicationMachine.start]

def productClock (w : ℕ) : ℕ :=
  let t := 20*w^2+17*w+4
  t*(2*(w+t)+4)

theorem encoded_product_one_tape (w x y : ℕ) (hx : x<2^w) (hy : y<2^w)
    (hxy : x*y<2^w) :
    ∃ z : TapeCfg Alphabet Phase Register, ∃ t≤productClock w, ∃ v,
      TrCfg (halted ⟨.done,[],bits w y,bits w (x*y),[],[],MultiplicationMachine.cleanInner⟩ v) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape w (encodedInput w x y)) z := by
  obtain ⟨n,hn,v,ht⟩ := encoded_product w x y hx hy hxy none
  obtain ⟨z,t,ht',hr,hs⟩ := translate_run machine ht
    (packedTape_related w (encodedInput w x y) (encodedInput_bound w x y))
      w 1 (encodedInput_bound w x y) stack_calls
  refine ⟨z,t,?_,v,hr,hs⟩
  apply ht'.trans
  unfold productClock
  apply Nat.mul_le_mul hn
  omega

end MultiplicationTM2
end SharpSparseBases.Algorithm.Binary

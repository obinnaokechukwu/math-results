module
public import SharpSparseBases.AlgorithmMachineCopyWord
public import SharpSparseBases.AlgorithmMachineMultiplicationTM2

/-! Physical construction of W, W*n, W*n² from actual fixed-width W
and n. The shared count is the retained schoolbook factor; each
new multiplier is a paid reverse copy of the previous coefficient. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoPowers
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
inductive Bank | weight | saved | spare | count | mul (side : Bool) (b : MultiplicationTM2.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
inductive Phase | copy (side : Bool) (p : CopyWord.Phase)
  | mul (side : Bool) (p : MultiplicationTM2.Phase) | reset (side : Bool) | done
deriving DecidableEq, Repr
abbrev Cfg := TM2.Cfg Alphabet Phase Reg
abbrev Stmt := TM2.Stmt Alphabet Phase Reg

def source : Bool→Bank | false=>.weight | true=>.mul false .accumulator
def copySlot (side : Bool) : CopyWord.Bank→Bank
  | .source=>source side | .saved=>.saved | .reverseCopy=>.mul side .multiplier | .forwardCopy=>.spare
def copyLayout (side : Bool) : Layout CopyWord.Alphabet Alphabet :=
  ⟨⟨copySlot side,by intro a b h;cases side <;> cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def mulSlot (side : Bool) : MultiplicationTM2.Bank→Bank
  | .factor=>.count | k=>.mul side k
set_option linter.unusedTactic false in
def mulLayout (side : Bool) : Layout MultiplicationTM2.Alphabet Alphabet :=
  ⟨⟨mulSlot side,by intro a b h;cases a <;> cases b <;> first | rfl | (cases h; all_goals rfl)⟩,fun _=>Equiv.refl Bool⟩
def next : Bool→Phase | false=>.copy true (.read true) | true=>.done
def machine : Phase→Stmt
  | .copy side p=>relocate (copyLayout side) (Phase.copy side) (fun _=>.mul side (.initRead,.done)) (CopyWord.machine p)
  | .mul side p=>relocate (mulLayout side) (Phase.mul side) (fun _=>.reset side) (MultiplicationTM2.machine p)
  | .reset side=>.load (fun _=>none) (.goto fun _=>next side)
  | .done=>.halt

def owners (W n a b x y : List Bool) : Bank→List Bool
  | .weight=>W | .count=>n | .mul false .accumulator=>a | .mul true .accumulator=>b
  | .mul false .multiplier=>x | .mul true .multiplier=>y | _=>[]
def input (w W n : ℕ) : Cfg :=
  ⟨some (.copy false (.read true)),none,owners (bits w W) (bits w n) [] [] [] []⟩
def output (w W n : ℕ) : Cfg :=
  ⟨none,none,owners (bits w W) (bits w n) (bits w (W*n)) (bits w (W*n*n)) [] []⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤3 := by
  cases p with
  | copy s p=>rw [machine,relocate_calls];exact CopyWord.stack_calls p
  | mul s p=>rw [machine,relocate_calls];exact (MultiplicationTM2.stack_calls p).trans (by decide)
  | reset s=>cases s <;> decide
  | done=>decide

private theorem copy_get {side : Bool} {u : Bank→List Bool} {v : CopyWord.Bank→List Bool}
    (h : project (copyLayout side) u=v) (k : CopyWord.Bank) : u (copySlot side k)=v k := by
  have h:=congrFun h k;change (u (copySlot side k)).map id=v k at h;simpa using h
private theorem mul_get {side : Bool} {u : Bank→List Bool} {v : MultiplicationTM2.Bank→List Bool}
    (h : project (mulLayout side) u=v) (k : MultiplicationTM2.Bank) : u (mulSlot side k)=v k := by
  have h:=congrFun h k;change (u (mulSlot side k)).map id=v k at h;simpa using h

theorem copy_run (side : Bool) (W n a : List Bool) :
    let src := if side then a else W
    Ticks (TM2.step machine) (2*src.length+3)
      ⟨some (.copy side (.read true)),none,owners W n a [] [] []⟩
      ⟨some (.mul side (.initRead,.done)),none,
        owners W n a [] (if side then [] else W.reverse) (if side then a.reverse else [])⟩ := by
  dsimp
  let src:=if side then a else W
  have h:=CopyWord.encoded_reverse_copy src none
  have hr : Related (copyLayout side) (Phase.copy side) (fun _=>.mul side (.initRead,.done))
      (CopyWord.cfg (some (.read true)) none src [] [] [])
      ⟨some (.copy side (.read true)),none,owners W n a [] [] []⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change ((owners W n a [] [] []) (copySlot side k)).map id=_
    rw [List.map_id];cases side <;> cases k <;> rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next (copyLayout side) (Phase.copy side) (fun _=>.mul side (.initRead,.done))
    CopyWord.machine machine (fun _=>rfl) h hr
  have heq : u=owners W n a [] (if side then [] else W.reverse) (if side then a.reverse else []) := by
    funext j
    cases side <;> cases j with
    | weight | count | saved | spare=>
      first | exact copy_get huv .source | exact copy_get huv .saved | exact copy_get huv .forwardCopy |
        (apply huf;intro k;cases k <;> simp [copyLayout,copySlot,source])
    | mul s k=>
      cases s <;> cases k <;>
        first | exact copy_get huv .source | exact copy_get huv .reverseCopy |
          (apply huf;intro j;cases j <;> simp [copyLayout,copySlot,source])
  subst u
  exact hu

theorem product_run (side : Bool) (w W n : ℕ) (hW : W<2^w) (hn : n<2^w)
    (h1 : W*n<2^w) (h2 : W*n*n<2^w) :
    ∃ t≤20*w^2+17*w+5,
      Ticks (TM2.step machine) t
        ⟨some (.mul side (.initRead,.done)),none,
          owners (bits w W) (bits w n) (if side then bits w (W*n) else []) []
            (if side then [] else (bits w W).reverse) (if side then (bits w (W*n)).reverse else [])⟩
        ⟨some (next side),none,
          owners (bits w W) (bits w n) (bits w (W*n)) (if side then bits w (W*n*n) else []) [] []⟩ := by
  let x:=if side then W*n else W
  let start:=owners (bits w W) (bits w n) (if side then bits w (W*n) else []) []
            (if side then [] else (bits w W).reverse) (if side then (bits w (W*n)).reverse else [])
  let fin:=owners (bits w W) (bits w n) (bits w (W*n)) (if side then bits w (W*n*n) else []) [] []
  have hx:x<2^w:=by cases side <;> assumption
  have hp:x*n<2^w:=by cases side <;> assumption
  obtain ⟨t,ht,v,h⟩:=MultiplicationTM2.encoded_product w x n hx hn hp none
  have hr : Related (mulLayout side) (Phase.mul side) (fun _=>.reset side)
      (MultiplicationTM2.active (MultiplicationMachine.start (bits w x).reverse (bits w n)) none) ⟨some (.mul side (.initRead,.done)),none,start⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k;change (start (mulSlot side k)).map id=_
    rw [List.map_id];cases side <;> cases k <;> first | rfl | (rename_i j;cases j <;> rfl)
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next (mulLayout side) (Phase.mul side) (fun _=>.reset side)
    MultiplicationTM2.machine machine (fun _=>rfl) h hr
  have heq : u=fin := by
    funext j
    cases j with
    | weight | saved | spare=>apply huf;intro k;cases k <;> simp [mulLayout,mulSlot]
    | count=>exact mul_get huv .factor
    | mul s k=>
      cases side <;> cases s <;> cases k with
      | inner j=>first | (have h := mul_get huv (.inner j); cases j <;> exact h) | (apply huf;intro q;cases q <;> simp [mulLayout,mulSlot])
      | _=>first | exact mul_get huv .multiplier | exact mul_get huv .accumulator |
          exact mul_get huv .saved | exact mul_get huv .packet |
          (apply huf;intro q;cases q <;> simp [mulLayout,mulSlot])
  subst u
  have he : TM2.step machine ⟨some (.reset side),v,fin⟩=some ⟨some (next side),none,fin⟩:=rfl
  exact ⟨t+1,by omega,ticks_join hu (ticks_one he)⟩

theorem encoded_powers (w W n : ℕ) (hW : W<2^w) (hn : n<2^w)
    (h1 : W*n<2^w) (h2 : W*n*n<2^w) :
    ∃ t≤40*w^2+38*w+17,Ticks (TM2.step machine) t (input w W n) (output w W n) := by
  have h0:=copy_run false (bits w W) (bits w n) []
  obtain ⟨t,ht,hp⟩:=product_run false w W n hW hn h1 h2
  have h3:=copy_run true (bits w W) (bits w n) (bits w (W*n))
  obtain ⟨s,hs,hq⟩:=product_run true w W n hW hn h1 h2
  have hf : TM2.step machine ⟨some .done,none,(output w W n).stk⟩=some (output w W n):=rfl
  have ht0:=ticks_join h0 hp
  have ht1:=ticks_join h3 hq
  have hall:=ticks_join (ticks_join ht0 ht1) (ticks_one hf)
  refine ⟨_,?_,hall⟩
  simp [bits_length];omega

end SharpSparseBases.Algorithm.Binary.TwoPowers

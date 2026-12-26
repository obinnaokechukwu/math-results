module
public import SharpSparseBases.AlgorithmMachineLocalAtomCountMeaning
public import SharpSparseBases.AlgorithmMachineUnaryBinary
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalCountBinary
open Turing CountedStackCompiler StackLinker ConditionalTM2
open LocalOdometer (State initialState iterate capacity)
inductive Extra | word (b:Bool) | work deriving DecidableEq, Fintype, Repr
abbrev Bank (L C J K:ℕ):=LocalAtomLoop.Bank L C J K ⊕ Extra
inductive Phase (L J K:ℕ)
  | atom (q:LocalAtomLoop.Phase L J K) | convert (b:Bool) (q:UnaryBinary.Phase) | done
deriving DecidableEq, Fintype, Repr
abbrev Alphabet {L C J K:ℕ} (_:Bank L C J K):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt (L C J K:ℕ):=TM2.Stmt (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) (Phase L J K) Reg
abbrev Cfg (L C J K:ℕ):=TM2.Cfg (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) (Phase L J K) Reg

def atomLayout (L C J K:ℕ):Layout (LocalAtomLoop.Alphabet (L:=L) (C:=C) (J:=J) (K:=K))
    (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) where
  slot:=⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩
  symbols:=fun _=>Equiv.refl Bool

def countSlot {L C J K:ℕ} (b:Bool):UnaryBinary.Bank→Bank L C J K
  | .count=>.inl (.inr (if b then .den else .num))
  | .word=>.inr (.word b) | .work=>.inr .work

def convertLayout (L C J K:ℕ) (b:Bool):
    Layout UnaryBinary.Alphabet (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) where
  slot:=⟨countSlot b,by intro x y h;cases b <;> cases x <;> cases y <;> simp_all [countSlot]⟩
  symbols:=fun _=>Equiv.refl Bool

def machine {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool):Phase L J K→Stmt L C J K
  | .atom q=>relocate (atomLayout L C J K) .atom (fun _=>.convert false .next) (LocalAtomLoop.machine hj hk route flag q)
  | .convert b q=>relocate (convertLayout L C J K b) (.convert b)
      (fun _=>if b then .done else .convert true .next) (UnaryBinary.machine q)
  | .done=>.halt

def owners {L C J K:ℕ} (s:State L) (constants:Fin C→ℕ) (rad:Fin K→ℕ) (data:List Bool)
    (num den w a b:ℕ):Bank L C J K→List Bool
  | .inl k=>LocalAtomLoop.owners s constants rad data num den k
  | .inr (.word false)=>bits w a
  | .inr (.word true)=>bits w b
  | .inr .work=>[]

def cfg {L C J K:ℕ} (q:Option (Phase L J K)) (v:Reg) (s:State L) (constants:Fin C→ℕ)
    (rad:Fin K→ℕ) (data:List Bool) (num den w a b:ℕ):Cfg L C J K:=
  ⟨q,v,owners (J:=J) s constants rad data num den w a b⟩

theorem stack_calls {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (q:Phase L J K):stackCalls (machine hj hk route flag q)≤4:=by
  cases q with
  | atom q=>simp only [machine,relocate_calls];exact LocalAtomLoop.stack_calls hj hk route flag q
  | convert b q=>simp only [machine,relocate_calls];exact (UnaryBinary.stack_calls q).trans (by decide)
  | done=>simp [machine,stackCalls]

theorem lift_atom {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (s z:State L) (constants:Fin C→ℕ) (rad:Fin K→ℕ) (data:List Bool) (t num den w:ℕ)
    (h:Ticks (TM2.step (LocalAtomLoop.machine hj hk route flag)) t
      (LocalAtomLoop.cfg (some (.atom (LocalAtomLoop.startAtom J K))) none s constants rad data 0 0)
      (LocalAtomLoop.cfg none none z constants rad data num den)):
    Ticks (TM2.step (machine hj hk route flag)) t
      (cfg (some (.atom (.atom (LocalAtomLoop.startAtom J K)))) none s constants rad data 0 0 w 0 0)
      (cfg (some (.convert false .next)) none z constants rad data num den w 0 0) := by
  have hb:Related (atomLayout L C J K) .atom (fun _=>.convert false .next)
      (LocalAtomLoop.cfg (some (.atom (LocalAtomLoop.startAtom J K))) none s constants rad data 0 0)
      (cfg (some (.atom (.atom (LocalAtomLoop.startAtom J K)))) none s constants rad data 0 0 w 0 0):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (LocalAtomLoop.owners s constants rad data 0 0 k).map id=LocalAtomLoop.owners s constants rad data 0 0 k
    simp
  obtain ⟨o,ho,hr,hf⟩:=relocate_run (atomLayout L C J K) .atom (fun _=>.convert false .next)
      (LocalAtomLoop.machine hj hk route flag) (machine hj hk route flag) (fun _=>rfl) h hb
  have he:o=cfg (some (.convert false .next)) none z constants rad data num den w 0 0:=by
    rcases o with ⟨q,v,st⟩
    obtain ⟨hq,hv,hproj⟩:=hr
    change q=some (.convert false .next) at hq
    change v=none at hv
    subst q;subst v
    congr 1
    funext k
    cases k with
    | inl k=>
      have hh:=congrFun hproj k
      simp [project,atomLayout,LocalAtomLoop.cfg] at hh
      exact hh
    | inr k=>
      have hh:=hf (.inr k) (fun _=>by simp [atomLayout])
      cases k with
      | work=>exact hh
      | word b=>cases b <;> exact hh
  exact he ▸ ho

theorem convert_num {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (s:State L) (constants:Fin C→ℕ) (rad:Fin K→ℕ) (data:List Bool) (num den w:ℕ)
    (h:num<2^w):
    Ticks (TM2.step (machine hj hk route flag)) (num*(2*w+3)+2)
      (cfg (some (.convert false .next)) none s constants rad data num den w 0 0)
      (cfg (some (.convert true .next)) none s constants rad data 0 den w num 0) := by
  have hc:=UnaryBinary.convert_run w 0 (List.replicate num false) none (by simpa using h)
  simp only [List.length_replicate,Nat.zero_add] at hc
  have hb:Related (convertLayout L C J K false) (.convert false) (fun _=>.convert true .next)
      (UnaryBinary.cfg .next none (List.replicate num false) (bits w 0) [])
      (cfg (some (.convert false .next)) none s constants rad data num den w 0 0):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> simp [project,convertLayout,countSlot,cfg,owners,LocalAtomLoop.owners,UnaryBinary.cfg,UnaryBinary.owners,LocalAtomLoop.tokens,LocalUnaryAddress.tokens]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (convertLayout L C J K false) (.convert false) (fun _=>.convert true .next)
      UnaryBinary.machine (machine hj hk route flag) (fun _=>rfl) hc hb
  have he:z=cfg (some (.convert true .next)) none s constants rad data 0 den w num 0:=by
    rcases z with ⟨q,v,st⟩
    obtain ⟨hq,hv,hproj⟩:=hr
    change q=some (.convert true .next) at hq
    change v=none at hv
    subst q;subst v
    congr 1
    funext k
    have hs (c:UnaryBinary.Bank):st (countSlot false c)=UnaryBinary.owners [] (bits w num) [] c:=by
      have hh:=congrFun hproj c
      simp [project,convertLayout] at hh
      exact hh
    cases k with
    | inr k=>
      cases k with
      | work=>exact hs .work
      | word b=>
        cases b
        · exact hs .word
        · exact hf (.inr (.word true)) (fun c=>by cases c <;> simp [convertLayout,countSlot])
    | inl k=>
      cases k with
      | inl k=>exact hf (.inl (.inl k)) (fun c=>by cases c <;> simp [convertLayout,countSlot])
      | inr k=>
        cases k with
        | num=>exact hs .count
        | den=>exact hf (.inl (.inr .den)) (fun c=>by cases c <;> simp [convertLayout,countSlot])
        | hi j=>exact hf (.inl (.inr (.hi j))) (fun c=>by cases c <;> simp [convertLayout,countSlot])
  exact he ▸ hz

theorem convert_den {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (s:State L) (constants:Fin C→ℕ) (rad:Fin K→ℕ) (data:List Bool) (num den w:ℕ)
    (h:den<2^w):
    Ticks (TM2.step (machine hj hk route flag)) (den*(2*w+3)+2)
      (cfg (some (.convert true .next)) none s constants rad data 0 den w num 0)
      (cfg (some .done) none s constants rad data 0 0 w num den) := by
  have hc:=UnaryBinary.convert_run w 0 (List.replicate den false) none (by simpa using h)
  simp only [List.length_replicate,Nat.zero_add] at hc
  have hb:Related (convertLayout L C J K true) (.convert true) (fun _=>.done)
      (UnaryBinary.cfg .next none (List.replicate den false) (bits w 0) [])
      (cfg (some (.convert true .next)) none s constants rad data 0 den w num 0):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> simp [project,convertLayout,countSlot,cfg,owners,LocalAtomLoop.owners,UnaryBinary.cfg,UnaryBinary.owners,LocalAtomLoop.tokens,LocalUnaryAddress.tokens]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (convertLayout L C J K true) (.convert true) (fun _=>.done)
      UnaryBinary.machine (machine hj hk route flag) (fun _=>rfl) hc hb
  have he:z=cfg (some .done) none s constants rad data 0 0 w num den:=by
    rcases z with ⟨q,v,st⟩
    obtain ⟨hq,hv,hproj⟩:=hr
    change q=some .done at hq
    change v=none at hv
    subst q;subst v
    congr 1
    funext k
    have hs (c:UnaryBinary.Bank):st (countSlot true c)=UnaryBinary.owners [] (bits w den) [] c:=by
      have hh:=congrFun hproj c
      simp [project,convertLayout] at hh
      exact hh
    cases k with
    | inr k=>
      cases k with
      | work=>exact hs .work
      | word b=>
        cases b
        · exact hf (.inr (.word false)) (fun c=>by cases c <;> simp [convertLayout,countSlot])
        · exact hs .word
    | inl k=>
      cases k with
      | inl k=>exact hf (.inl (.inl k)) (fun c=>by cases c <;> simp [convertLayout,countSlot])
      | inr k=>
        cases k with
        | den=>exact hs .count
        | num=>exact hf (.inl (.inr .num)) (fun c=>by cases c <;> simp [convertLayout,countSlot])
        | hi j=>exact hf (.inl (.inr (.hi j))) (fun c=>by cases c <;> simp [convertLayout,countSlot])
  exact he ▸ hz

theorem numerator_le_capacity {L C J K:ℕ} (hj:0<J) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (r:Fin L→ℕ) (hr:∀i,0<r i) (constants:Fin C→ℕ) (P:List ℕ→Bool):
    (∑ x:(∀j,Fin (r j)),LocalAtomLoop.bitNat (LocalAtomLoop.assignmentBit hj route flag x constants P))≤capacity (initialState r) := by
  have hc:=Fintype.card_congr (LocalAtomLoop.digitEquiv r hr)
  simp only [Fintype.card_fin] at hc
  rw [hc]
  calc
    _ ≤ ∑ _x:(∀j,Fin (r j)),1 := Finset.sum_le_sum (fun x _=>by cases LocalAtomLoop.assignmentBit hj route flag x constants P <;> simp [LocalAtomLoop.bitNat])
    _ = _ := by simp

theorem encoded_binary_count {L C J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (r:Fin L→ℕ) (hr:∀i,0<r i) (U w:ℕ) (hU:∀i,r i≤U)
    (constants:Fin C→ℕ) (rad:Fin K→ℕ) (P:List ℕ→Bool) (hC:∀i,constants i≤U) (hR:∀i,rad i≤U)
    (hw:capacity (initialState r)<2^w)
    (hvalid:∀x:(∀j,Fin (r j)),∀j,LocalDense.Valid (List.ofFn rad)
      (List.ofFn (LocalRoutedAtom.routed route (Fin.addCases (fun i=>(x i).val) constants) j))):
    let Cn:=capacity (initialState r)
    let data:=LocalDense.table P (List.ofFn rad)
    let count:=∑ x:(∀j,Fin (r j)),LocalAtomLoop.bitNat (LocalAtomLoop.assignmentBit hj route flag x constants P)
    ∃ t≤Cn*LocalAtomLoop.stepBound L J K U+2*Cn*(2*w+3)+6,Ticks (TM2.step (machine hj hk route flag)) t
      (cfg (some (.atom (.atom (LocalAtomLoop.startAtom J K)))) none (initialState r) constants rad data 0 0 w 0 0)
      (cfg none none (iterate (initialState r) Cn) constants rad data 0 0 w count Cn) := by
  dsimp only
  let Cn:=capacity (initialState r)
  let data:=LocalDense.table P (List.ofFn rad)
  let z:=iterate (initialState r) Cn
  let count:=∑ x:(∀j,Fin (r j)),LocalAtomLoop.bitNat (LocalAtomLoop.assignmentBit hj route flag x constants P)
  have hcount:count≤Cn:=numerator_le_capacity hj route flag r hr constants P
  obtain ⟨t,ht,h₁⟩:=LocalAtomLoop.encoded_local_count hj hk route flag r hr U hU constants rad P hC hR hvalid
  have h₂:=lift_atom hj hk route flag (initialState r) z constants rad data t count Cn w h₁
  have h₃:=convert_num hj hk route flag z constants rad data count Cn w (hcount.trans_lt hw)
  have h₄:=convert_den hj hk route flag z constants rad data count Cn w hw
  have h₅:TM2.step (machine hj hk route flag) (cfg (some .done) none z constants rad data 0 0 w count Cn)=
      some (cfg none none z constants rad data 0 0 w count Cn):=rfl
  refine ⟨t+(count*(2*w+3)+2)+(Cn*(2*w+3)+2)+1,?_,ticks_join (ticks_join (ticks_join h₂ h₃) h₄) (ticks_one h₅)⟩
  have hh:=Nat.mul_le_mul_right (2*w+3) hcount
  change t≤Cn*LocalAtomLoop.stepBound L J K U+1 at ht
  rw [show 2*Cn*(2*w+3)=Cn*(2*w+3)+Cn*(2*w+3) by ring]
  dsimp [Cn] at hh ht ⊢;omega

end SharpSparseBases.Algorithm.Binary.LocalCountBinary

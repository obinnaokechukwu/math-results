module
public import SharpSparseBases.AlgorithmMachineGridOccurrenceLoop
public import SharpSparseBases.AlgorithmMachineUnaryBinary
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridOccurrenceBinary
open Turing CountedStackCompiler StackLinker ConditionalTM2
open LocalOdometer (State)
inductive Extra | word (b:Bool) | work deriving DecidableEq,Fintype,Repr
abbrev Bank (L C J K:ℕ):=GridOccurrenceLoop.Bank L C J K⊕Extra
inductive Phase (L P J K:ℕ) | loop (q:GridOccurrenceLoop.Phase L P J K) | convert (b:Bool) (q:UnaryBinary.Phase) | done
deriving DecidableEq,Fintype,Repr
abbrev Alphabet {L C J K:ℕ} (_:Bank L C J K):=Bool
abbrev Reg:=Option Bool
abbrev Stmt (L C P J K:ℕ):=TM2.Stmt (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) (Phase L P J K) Reg
abbrev Cfg (L C P J K:ℕ):=TM2.Cfg (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) (Phase L P J K) Reg
def loopLayout (L C J K:ℕ):Layout (GridOccurrenceLoop.Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def countSlot {L C J K:ℕ} (b:Bool):UnaryBinary.Bank→Bank L C J K
  | .count=>.inl (.inl (.inr (if b then .den else .num)))
  | .word=>.inr (.word b)
  | .work=>.inr .work
def convertLayout (L C J K:ℕ) (b:Bool):Layout UnaryBinary.Alphabet (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)):=
  ⟨⟨countSlot b,by intro i j h;cases b <;> cases i <;> cases j <;> simp_all [countSlot]⟩,fun _=>Equiv.refl Bool⟩
def machine {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L):Phase L P J K→Stmt L C P J K
  | .loop q=>relocate (loopLayout L C J K) .loop (fun _=>.convert false .next) (GridOccurrenceLoop.machine hj hk route flag pairs q)
  | .convert b q=>relocate (convertLayout L C J K b) (.convert b) (fun _=>if b then .done else .convert true .next) (UnaryBinary.machine q)
  | .done=>.halt

def owners {L C J K:ℕ} (s:State L) (slot:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ) (data:List Bool)
    (num den w a b:ℕ):Bank L C J K→List Bool
  | .inl k=>GridOccurrenceLoop.owners s slot c rad data num den k
  | .inr (.word false)=>bits w a
  | .inr (.word true)=>bits w b
  | .inr .work=>[]
def cfg {L C P J K:ℕ} (q:Option (Phase L P J K)) (v:Reg) (s:State L) (slot:Fin L→ℕ) (c:Fin C→ℕ)
    (rad:Fin K→ℕ) (data:List Bool) (num den w a b:ℕ):Cfg L C P J K:=⟨q,v,owners s slot c rad data num den w a b⟩

theorem lift_loop {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (s z:State L) (slot:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ)
    (data:List Bool) (t num den w:ℕ)
    (h:Ticks (TM2.step (GridOccurrenceLoop.machine hj hk route flag pairs)) t
      (GridOccurrenceLoop.cfg (some (.entry (GridOccurrenceLoop.first P J K))) none s slot c rad data 0 0)
      (GridOccurrenceLoop.cfg none none z slot c rad data num den)):
    Ticks (TM2.step (machine hj hk route flag pairs)) t
      (cfg (some (.loop (.entry (GridOccurrenceLoop.first P J K)))) none s slot c rad data 0 0 w 0 0)
      (cfg (some (.convert false .next)) none z slot c rad data num den w 0 0):=by
  have hb:Related (loopLayout L C J K) .loop (fun _=>.convert false .next)
      (GridOccurrenceLoop.cfg (some (.entry (GridOccurrenceLoop.first P J K))) none s slot c rad data 0 0)
      (cfg (some (.loop (.entry (GridOccurrenceLoop.first P J K)))) none s slot c rad data 0 0 w 0 0):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (GridOccurrenceLoop.owners s slot c rad data 0 0 k).map id=_
    simp [GridOccurrenceLoop.cfg]
  obtain ⟨o,ho,hr,hf⟩:=relocate_run (loopLayout L C J K) .loop (fun _=>.convert false .next)
    (GridOccurrenceLoop.machine hj hk route flag pairs) (machine hj hk route flag pairs) (fun _=>rfl) h hb
  have he:o=cfg (P:=P) (some (.convert false .next)) none z slot c rad data num den w 0 0:=by
    rcases o with ⟨q,v,st⟩
    obtain ⟨hq,hv,hproj⟩:=hr
    change q=some (.convert false .next) at hq
    change v=none at hv
    subst q;subst v;congr 1;funext k
    cases k with
    | inl k=>have hh:=congrFun hproj k;simp [project,loopLayout,GridOccurrenceLoop.cfg] at hh;exact hh
    | inr k=>have hh:=hf (.inr k) (fun _=>by simp [loopLayout]);cases k with
      | work=>exact hh
      | word b=>cases b <;> exact hh
  exact he ▸ ho

theorem convert_count {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (b:Bool) (s:State L) (slot:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ)
    (data:List Bool) (num den w a:ℕ) (h:(if b then den else num)<2^w):
    let count:=if b then den else num
    let a0:=if b then a else 0
    Ticks (TM2.step (machine hj hk route flag pairs)) (count*(2*w+3)+2)
      (cfg (some (.convert b .next)) none s slot c rad data num den w a0 0)
      (cfg (some (if b then .done else .convert true .next)) none s slot c rad data
        (if b then num else 0) (if b then 0 else den) w (if b then a else num) (if b then den else 0)):=by
  dsimp only
  let count:=if b then den else num
  let a0:=if b then a else 0
  have hc:=UnaryBinary.convert_run w 0 (List.replicate count false) none (by simpa using h)
  simp only [List.length_replicate,Nat.zero_add] at hc
  have hb:Related (convertLayout L C J K b) (.convert b) (fun _=>if b then .done else .convert true .next)
      (UnaryBinary.cfg .next none (List.replicate count false) (bits w 0) [])
      (cfg (P:=P) (some (.convert b .next)) none s slot c rad data num den w a0 0):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases b <;> cases k <;> simp [project,convertLayout,countSlot,cfg,owners,GridOccurrenceLoop.owners,GridOccurrenceStep.owners,UnaryBinary.cfg,UnaryBinary.owners,GridOccurrenceStep.tok,LocalUnaryAddress.tokens,count,a0]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (convertLayout L C J K b) (.convert b) (fun _=>if b then .done else .convert true .next)
    UnaryBinary.machine (machine hj hk route flag pairs) (fun _=>rfl) hc hb
  have he:z=cfg (P:=P) (some (if b then .done else .convert true .next)) none s slot c rad data
        (if b then num else 0) (if b then 0 else den) w (if b then a else num) (if b then den else 0):=by
    rcases z with ⟨q,v,st⟩
    obtain ⟨hq,hv,hproj⟩:=hr
    change q=some (if b then .done else .convert true .next) at hq
    change v=none at hv
    subst q;subst v;congr 1;funext k
    have hs (j:UnaryBinary.Bank):st (countSlot b j)=UnaryBinary.owners [] (bits w count) [] j:=by
      have hh:=congrFun hproj j
      simp [project,convertLayout] at hh
      exact hh
    cases k with
    | inr k=>
      cases k with
      | work=>exact hs .work
      | word c=>
        by_cases he:c=b
        · subst c;cases b <;> exact hs .word
        · have hh:=hf (.inr (.word c)) (by intro j;cases j <;> simp [convertLayout,countSlot,he])
          cases b <;> cases c <;> simp_all [cfg,owners,a0]
    | inl k=>
      cases k with
      | inr j=>exact hf _ (by intro j;cases j <;> simp [convertLayout,countSlot])
      | inl k=>
        cases k with
        | inl k=>
          exact hf _ (by intro j;cases j <;> simp [convertLayout,countSlot])
        | inr k=>
          cases k with
          | slot i=>exact hf _ (by intro j;cases b <;> cases j <;> simp [convertLayout,countSlot])
          | scratch c=>exact hf _ (by intro j;cases b <;> cases j <;> simp [convertLayout,countSlot])
          | num=>
            cases b
            · exact hs .count
            · exact hf _ (by intro j;cases j <;> simp [convertLayout,countSlot])
          | den=>
            cases b
            · exact hf _ (by intro j;cases j <;> simp [convertLayout,countSlot])
            · exact hs .count
  exact he ▸ hz

theorem encoded_binary_of_loop {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (s z:State L) (slot:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ)
    (data:List Bool) (t num den w:ℕ)
    (h:Ticks (TM2.step (GridOccurrenceLoop.machine hj hk route flag pairs)) t
      (GridOccurrenceLoop.cfg (some (.entry (GridOccurrenceLoop.first P J K))) none s slot c rad data 0 0)
      (GridOccurrenceLoop.cfg none none z slot c rad data num den))
    (hn:num<2^w) (hd:den<2^w):
    Ticks (TM2.step (machine hj hk route flag pairs)) (t+(num+den)*(2*w+3)+5)
      (cfg (some (.loop (.entry (GridOccurrenceLoop.first P J K)))) none s slot c rad data 0 0 w 0 0)
      (cfg none none z slot c rad data 0 0 w num den):=by
  have h₁:=lift_loop hj hk route flag pairs s z slot c rad data t num den w h
  have h₂:=convert_count hj hk route flag pairs false z slot c rad data num den w 0 (by simpa using hn)
  have h₃:=convert_count hj hk route flag pairs true z slot c rad data 0 den w num (by simpa using hd)
  simp at h₂ h₃
  have h₄:TM2.step (machine hj hk route flag pairs) (cfg (some .done) none z slot c rad data 0 0 w num den)=
      some (cfg none none z slot c rad data 0 0 w num den):=rfl
  have ht:=ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one h₄)
  convert ht using 1
  ring

end SharpSparseBases.Algorithm.Binary.GridOccurrenceBinary

module
public import SharpSparseBases.AlgorithmMachineGridPairLoop
public import SharpSparseBases.AlgorithmMachineLocalRoutedAtom
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridOccurrenceStep
open Turing StackLinker CountedStackCompiler ConditionalTM2
inductive Extra (L:ℕ) | slot (i:Fin L) | scratch (b:Bool) | num | den
deriving DecidableEq,Fintype,Repr
abbrev Bank (L C J K:ℕ):=LocalRoutedAtom.Bank (L+C) J K⊕Extra L
inductive Phase (P J K:ℕ)
  | atom (q:LocalRoutedAtom.Phase J K)
  | check (good:Bool) (q:GridPairLoop.Phase P)
  | count (good consistent:Bool) | done
deriving DecidableEq,Fintype,Repr
abbrev Alphabet {L C J K:ℕ} (_:Bank L C J K):=Bool
abbrev Reg:=Option Bool
abbrev Stmt (L C P J K:ℕ):=TM2.Stmt (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) (Phase P J K) Reg
abbrev Cfg (L C P J K:ℕ):=TM2.Cfg (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)) (Phase P J K) Reg
abbrev tok:=LocalUnaryAddress.tokens
def atomLayout (L C J K:ℕ):Layout (LocalRoutedAtom.Alphabet (S:=L+C) (J:=J) (K:=K)) (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def pairSlot {L C J K:ℕ}:GridPairLoop.Bank L→Bank L C J K
  | .slot i=>.inr (.slot i)
  | .scratch b=>.inr (.scratch b)
  | .value i=>.inl (.inl (.source (Fin.castAdd C i)))
def pairLayout (L C J K:ℕ):Layout (GridPairLoop.Alphabet (L:=L)) (Alphabet (L:=L) (C:=C) (J:=J) (K:=K)):=
  ⟨⟨pairSlot,by intro i j h;cases i <;> cases j <;> simp_all [pairSlot]⟩,fun _=>Equiv.refl Bool⟩

def machine {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L):Phase P J K→Stmt L C P J K
  | .atom q=>relocate (atomLayout L C J K) .atom (fun r=>.check (r.getD false) (GridPairLoop.start true))
      (LocalRoutedAtom.machine hj hk route flag q)
  | .check good q=>relocate (pairLayout L C J K) (.check good) (fun r=>.count good (r.getD false))
      (GridPairLoop.machine pairs q)
  | .count good true=>.push (.inr .den) (fun _=>false)
      (if good then .push (.inr .num) (fun _=>false) (.load (fun _=>none) (.goto fun _=>.done))
       else .load (fun _=>none) (.goto fun _=>.done))
  | .count _ false=>.load (fun _=>none) (.goto fun _=>.done)
  | .done=>.halt

def vals {L C:ℕ} (x:Fin L→ℕ) (c:Fin C→ℕ):Fin (L+C)→ℕ:=Fin.addCases x c
def owners {L C J K:ℕ} (slot x:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ) (data:List Bool)
    (num den:ℕ):Bank L C J K→List Bool
  | .inl k=>LocalRoutedAtom.owners (fun i=>tok (vals x c i)) (fun _=>[]) rad data k
  | .inr (.slot i)=>tok (slot i)
  | .inr (.scratch _)=>[]
  | .inr .num=>tok num
  | .inr .den=>tok den
def cfg {L C P J K:ℕ} (q:Option (Phase P J K)) (reg:Reg) (slot x:Fin L→ℕ) (c:Fin C→ℕ)
    (rad:Fin K→ℕ) (data:List Bool) (num den:ℕ):Cfg L C P J K:=
  ⟨q,reg,owners slot x c rad data num den⟩
def goodBit {L C J K:ℕ} (hj:0<J) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (x:Fin L→ℕ) (c:Fin C→ℕ) (P:List ℕ→Bool):Bool:=
  LocalConjunction.andFrom ⟨0,hj⟩ flag (fun j=>P (List.ofFn (LocalRoutedAtom.routed route (vals x c) j)))

theorem atom_run {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (slot x:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ) (F:List ℕ→Bool)
    (num den:ℕ)
    (h:∀j,LocalDense.Valid (List.ofFn rad) (List.ofFn (LocalRoutedAtom.routed route (vals x c) j))):
    let data:=LocalDense.table F (List.ofFn rad)
    let good:=goodBit hj route flag x c F
    Ticks (TM2.step (machine hj hk route flag pairs)) (LocalRoutedAtom.clock hj hk route (vals x c) rad)
      (cfg (P:=P) (some (.atom (.route (LocalRouteCopy.firstPhase (J*K))))) none slot x c rad data num den)
      (cfg (P:=P) (some (.check good (GridPairLoop.start true))) (some good) slot x c rad data num den) := by
  dsimp only
  let data:=LocalDense.table F (List.ofFn rad)
  let good:=goodBit hj route flag x c F
  let src:=fun i=>tok (vals x c i)
  have hc:=LocalRoutedAtom.encoded_atom hj hk route flag (vals x c) rad F h
  dsimp only at hc
  have hb:Related (atomLayout L C J K) .atom (fun r=>.check (r.getD false) (GridPairLoop.start true))
      (LocalRoutedAtom.cfg (some (.route (LocalRouteCopy.firstPhase (J*K)))) none src (fun _=>[]) rad data)
      (cfg (P:=P) (some (.atom (.route (LocalRouteCopy.firstPhase (J*K))))) none slot x c rad data num den):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (LocalRoutedAtom.owners src (fun _=>[]) rad data k).map id=_
    simp [LocalRoutedAtom.cfg]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (atomLayout L C J K) .atom (fun r=>.check (r.getD false) (GridPairLoop.start true))
    (LocalRoutedAtom.machine hj hk route flag) (machine hj hk route flag pairs) (fun _=>rfl) hc hb
  have he:z=cfg (P:=P) (some (.check good (GridPairLoop.start true))) (some good) slot x c rad data num den:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.check good (GridPairLoop.start true)) at hq
    change r=some good at hr
    subst q;subst r;congr 1;funext k
    cases k with
    | inl k=>have hh:=congrFun hproj k;simp [project,atomLayout,LocalRoutedAtom.cfg] at hh;exact hh
    | inr k=>exact hf _ (by intro j;simp [atomLayout])
  exact he ▸ hz

theorem check_run {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (slot x:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ)
    (data:List Bool) (num den U:ℕ) (hs:∀i,slot i≤U) (hx:∀i,x i≤U) (good:Bool):
    let ok:=GridPairLoop.all pairs slot x
    ∃ t≤P*(8*U+12)+1,Ticks (TM2.step (machine hj hk route flag pairs)) t
      (cfg (P:=P) (some (.check good (GridPairLoop.start true))) (some good) slot x c rad data num den)
      (cfg (P:=P) (some (.count good ok)) (some ok) slot x c rad data num den) := by
  dsimp only
  let ok:=GridPairLoop.all pairs slot x
  obtain ⟨t,ht,hc⟩:=GridPairLoop.encoded pairs slot x U hs hx (some good)
  have hb:Related (pairLayout L C J K) (.check good) (fun r=>.count good (r.getD false))
      (GridPairLoop.cfg (some (GridPairLoop.start true)) (some good) slot x)
      (cfg (P:=P) (some (.check good (GridPairLoop.start true))) (some good) slot x c rad data num den):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> simp [project,pairLayout,pairSlot,cfg,owners,GridPairLoop.cfg,GridPairLoop.owners,LocalRoutedAtom.owners,LocalRouteCopy.owners,vals,GridPairCheck.tok,tok,LocalUnaryAddress.tokens,RowLookup.tokens]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (pairLayout L C J K) (.check good) (fun r=>.count good (r.getD false))
    (GridPairLoop.machine pairs) (machine hj hk route flag pairs) (fun _=>rfl) hc hb
  have he:z=cfg (P:=P) (some (.count good ok)) (some ok) slot x c rad data num den:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.count good ok) at hq
    change r=some ok at hr
    subst q;subst r;congr 1;funext k
    by_cases h:∃ j,pairSlot (L:=L) (C:=C) (J:=J) (K:=K) j=k
    · obtain ⟨j,rfl⟩:=h
      have hh:=congrFun hproj j
      have hstart:=congrFun hb.2.2 j
      change (st (pairSlot j)).map id=GridPairLoop.owners slot x j at hh
      change ((owners slot x c rad data num den (pairSlot j)).map id)=GridPairLoop.owners slot x j at hstart
      simpa using hh.trans hstart.symm
    · exact hf k (by intro j he;exact h ⟨j,he.symm⟩)
  exact ⟨t,ht,he ▸ hz⟩

def bitNat (b:Bool):ℕ:=if b then 1 else 0
theorem count_step {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (slot x:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ)
    (data:List Bool) (num den:ℕ) (good ok:Bool):
    TM2.step (machine hj hk route flag pairs) (cfg (P:=P) (some (.count good ok)) (some ok) slot x c rad data num den)=
      some (cfg (P:=P) (some .done) none slot x c rad data (num+bitNat (good && ok)) (den+bitNat ok)):=by
  cases good <;> cases ok <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners,bitNat,tok,LocalUnaryAddress.tokens,Function.update]
  all_goals funext k;cases k with
  | inl k=>rfl
  | inr k=>cases k <;> rfl

theorem encoded_step {L C P J K:ℕ} (hj:0<J) (hk:0<K) (route:Fin (J*K)→Fin (L+C)) (flag:Bool)
    (pairs:Fin P→GridPairLoop.Pair L) (slot x:Fin L→ℕ) (c:Fin C→ℕ) (rad:Fin K→ℕ) (F:List ℕ→Bool)
    (num den U:ℕ) (hs:∀i,slot i≤U) (hx:∀i,x i≤U)
    (h:∀j,LocalDense.Valid (List.ofFn rad) (List.ofFn (LocalRoutedAtom.routed route (vals x c) j))):
    let data:=LocalDense.table F (List.ofFn rad)
    let good:=goodBit hj route flag x c F
    let ok:=GridPairLoop.all pairs slot x
    ∃ t≤LocalRoutedAtom.clock hj hk route (vals x c) rad+P*(8*U+12)+3,
      Ticks (TM2.step (machine hj hk route flag pairs)) t
        (cfg (P:=P) (some (.atom (.route (LocalRouteCopy.firstPhase (J*K))))) none slot x c rad data num den)
        (cfg (P:=P) none none slot x c rad data (num+bitNat (good && ok)) (den+bitNat ok)):=by
  dsimp only
  let data:=LocalDense.table F (List.ofFn rad)
  let good:=goodBit hj route flag x c F
  let ok:=GridPairLoop.all pairs slot x
  have h₁:=atom_run hj hk route flag pairs slot x c rad F num den h
  obtain ⟨t,ht,h₂⟩:=check_run hj hk route flag pairs slot x c rad data num den U hs hx good
  have h₃:=count_step hj hk route flag pairs slot x c rad data num den good ok
  have h₄:TM2.step (machine hj hk route flag pairs)
      (cfg (P:=P) (some .done) none slot x c rad data (num+bitNat (good&&ok)) (den+bitNat ok))=
      some (cfg (P:=P) none none slot x c rad data (num+bitNat (good&&ok)) (den+bitNat ok)):=rfl
  exact ⟨_,by omega,ticks_join (ticks_join (ticks_join h₁ h₂) (ticks_one h₃)) (ticks_one h₄)⟩

end SharpSparseBases.Algorithm.Binary.GridOccurrenceStep

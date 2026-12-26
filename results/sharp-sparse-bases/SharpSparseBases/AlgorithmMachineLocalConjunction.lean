module
public import SharpSparseBases.AlgorithmMachineLocalAddressLookup
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalConjunction
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)

inductive Bank (J K:ℕ)
  | acc (b:Bool) | radix (k:Fin K) | digit (i:Fin J) (k:Fin K)
  | scratch | data | width | work | reversed | out
deriving DecidableEq, Fintype, Repr
inductive Phase (J K:ℕ)
  | site (i:Fin J) (flag:Bool) (q:LocalAddressLookup.Phase K)
  | after (i:Fin J) (flag:Bool)
  | done (flag:Bool)
deriving DecidableEq, Fintype, Repr
abbrev Alphabet {J K:ℕ} (_:Bank J K):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt (J K:ℕ):=TM2.Stmt (Alphabet (J:=J) (K:=K)) (Phase J K) Reg
abbrev Cfg (J K:ℕ):=TM2.Cfg (Alphabet (J:=J) (K:=K)) (Phase J K) Reg

def slot {J K:ℕ} (i:Fin J):LocalAddressLookup.Bank K→Bank J K
  | .addr (.acc b)=>.acc b
  | .addr (.radix k)=>.radix k
  | .addr (.digit k)=>.digit i k
  | .addr .scratch=>.scratch
  | .data=>.data | .width=>.width | .work=>.work | .reversed=>.reversed | .out=>.out

def inverseSlot {J K:ℕ}:Bank J K→LocalAddressLookup.Bank K
  | .acc b=>.addr (.acc b) | .radix k=>.addr (.radix k)
  | .digit _ k=>.addr (.digit k) | .scratch=>.addr .scratch
  | .data=>.data | .width=>.width | .work=>.work | .reversed=>.reversed | .out=>.out

theorem slot_inj {J K:ℕ} (i:Fin J):Function.Injective (slot (K:=K) i):=by
  apply Function.LeftInverse.injective (g:=inverseSlot (J:=J))
  intro k
  cases k with
  | addr k=>cases k <;> rfl
  | data|width|work|reversed|out=>rfl

def layout {J K:ℕ} (i:Fin J):Layout (LocalAddressLookup.Alphabet (K:=K)) (Alphabet (J:=J) (K:=K)) where
  slot:=⟨slot i,slot_inj i⟩
  symbols:=fun _=>Equiv.refl Bool

def nextPhase {J K:ℕ} (hk:0<K) (i:Fin J) (b:Bool):Phase J K :=
  if h:i.val+1<J then .site ⟨i.val+1,h⟩ b (.address (.run ⟨0,hk⟩ false .outer)) else .done b

def machine {J K:ℕ} (hk:0<K):Phase J K→Stmt J K
  | .site i flag q=>relocate (layout i) (.site i flag) (fun _=>.after i flag) (LocalAddressLookup.machine q)
  | .after i flag=>.pop .out (fun _ x=>x) (.branch (fun r=>r.getD false)
      (.load (fun _=>none) (.goto fun _=>nextPhase hk i flag))
      (.load (fun _=>none) (.goto fun _=>nextPhase hk i false)))
  | .done flag=>.load (fun _=>some flag) .halt

abbrev tokens:=LocalUnaryAddress.tokens
def owners {J K:ℕ} (rad:Fin K→ℕ) (digits:Fin J→Fin K→ℕ) (data out:List Bool):Bank J K→List Bool
  | .radix k=>tokens (rad k)
  | .digit i k=>tokens (digits i k)
  | .data=>data
  | .out=>out
  | _=>[]
def cfg {J K:ℕ} (q:Option (Phase J K)) (v:Reg) (rad:Fin K→ℕ)
    (digits:Fin J→Fin K→ℕ) (data out:List Bool):Cfg J K:=
  ⟨q,v,owners rad digits data out⟩

theorem stack_calls {J K:ℕ} (hk:0<K) (q:Phase J K):stackCalls (machine hk q)≤4:=by
  cases q with
  | site i b q=>simp only [machine,relocate_calls];exact LocalAddressLookup.stack_calls q
  | after=>simp [machine,stackCalls]
  | done=>simp [machine,stackCalls]

theorem encoded_site {J K:ℕ} (hk:0<K) (i:Fin J) (flag:Bool) (rad:Fin K→ℕ)
    (digits:Fin J→Fin K→ℕ) (P:List ℕ→Bool)
    (h:LocalDense.Valid (List.ofFn rad) (List.ofFn (digits i))) :
    let data:=LocalDense.table P (List.ofFn rad)
    let bit:=P (List.ofFn (digits i))
    let price:=LocalAddressChain.priceFrom ⟨0,hk⟩ 0 rad (digits i)+2*LocalDense.address (List.ofFn rad) (List.ofFn (digits i))+11
    Ticks (TM2.step (machine hk)) price
      (cfg (some (.site i flag (.address (.run ⟨0,hk⟩ false .outer)))) none rad digits data [])
      (cfg (some (.after i flag)) none rad digits data [bit]) := by
  dsimp only
  let data:=LocalDense.table P (List.ofFn rad)
  let bit:=P (List.ofFn (digits i))
  have hc:=LocalAddressLookup.encoded_lookup hk rad (digits i) P h
  dsimp only at hc
  have hb:Related (layout i) (.site i flag) (fun _=>.after i flag)
      (LocalAddressLookup.cfg (some (.address (.run ⟨0,hk⟩ false .outer))) none false 0 rad (digits i) data [] [])
      (cfg (some (.site i flag (.address (.run ⟨0,hk⟩ false .outer)))) none rad digits data []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k with
    | addr k=>cases k <;> simp [project,layout,slot,cfg,owners,LocalAddressLookup.cfg,LocalAddressLookup.owners,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens,tokens]
    | data|width|work|reversed|out=>simp [project,layout,slot,cfg,owners,LocalAddressLookup.cfg,LocalAddressLookup.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (layout i) (.site i flag) (fun _=>.after i flag)
      LocalAddressLookup.machine (machine hk) (fun _=>rfl) hc hb
  have he:z=cfg (some (.after i flag)) none rad digits data [bit]:=by
    rcases z with ⟨q,v,st⟩
    obtain ⟨hq,hv,hst⟩:=hr
    change q=some (.after i flag) at hq
    change v=none at hv
    subst q;subst v
    congr 1
    funext k
    have hs (k:LocalAddressLookup.Bank K):st (slot i k)=
        LocalAddressLookup.owners (LocalAddressChain.ownerFrom ⟨0,hk⟩ false) 0 rad (digits i) data [] [bit] k:=by
      have hh:=congrFun hst k
      simp [project,layout,LocalAddressLookup.cfg] at hh
      exact hh
    cases k with
    | acc b=>simpa [slot,owners,LocalAddressLookup.owners,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens] using hs (.addr (.acc b))
    | radix k=>exact hs (.addr (.radix k))
    | digit j k=>
      by_cases hj:j=i
      · subst j;exact hs (.addr (.digit k))
      · apply hf (.digit j k)
        intro c
        cases c with
        | addr c=>cases c <;> simp [layout,slot,hj]
        | data|width|work|reversed|out=>simp [layout,slot]
    | scratch=>exact hs (.addr .scratch)
    | data=>exact hs .data
    | width=>exact hs .width
    | work=>exact hs .work
    | reversed=>exact hs .reversed
    | out=>exact hs .out
  exact he ▸ hz

theorem after_step {J K:ℕ} (hk:0<K) (i:Fin J) (flag bit:Bool) (rad:Fin K→ℕ)
    (digits:Fin J→Fin K→ℕ) (data:List Bool):
    TM2.step (machine hk) (cfg (some (.after i flag)) none rad digits data [bit])=
      some (cfg (some (nextPhase hk i (flag && bit))) none rad digits data []) := by
  cases bit <;> cases flag <;> simp [TM2.step,TM2.stepAux,machine,cfg,owners]
  all_goals funext k;cases k <;> rfl

def andFrom {J:ℕ} (i:Fin J) (flag:Bool) (f:Fin J→Bool):Bool :=
  let flag':=flag && f i
  if h:i.val+1<J then andFrom ⟨i.val+1,h⟩ flag' f else flag'
termination_by J-i.val
decreasing_by omega

def priceFrom {J K:ℕ} (hk:0<K) (i:Fin J) (rad:Fin K→ℕ) (digits:Fin J→Fin K→ℕ):ℕ :=
  LocalAddressChain.priceFrom ⟨0,hk⟩ 0 rad (digits i)+
    2*LocalDense.address (List.ofFn rad) (List.ofFn (digits i))+12+
    (if h:i.val+1<J then priceFrom hk ⟨i.val+1,h⟩ rad digits else 1)
termination_by J-i.val
decreasing_by omega

theorem encoded_from {J K:ℕ} (hk:0<K) (i:Fin J) (flag:Bool) (rad:Fin K→ℕ)
    (digits:Fin J→Fin K→ℕ) (P:List ℕ→Bool)
    (h:∀j,LocalDense.Valid (List.ofFn rad) (List.ofFn (digits j))) :
    let data:=LocalDense.table P (List.ofFn rad)
    let f:=fun j=>P (List.ofFn (digits j))
    Ticks (TM2.step (machine hk)) (priceFrom hk i rad digits)
      (cfg (some (.site i flag (.address (.run ⟨0,hk⟩ false .outer)))) none rad digits data [])
      (cfg none (some (andFrom i flag f)) rad digits data []) := by
  dsimp only
  let data:=LocalDense.table P (List.ofFn rad)
  let f:=fun j=>P (List.ofFn (digits j))
  have h₁:=encoded_site hk i flag rad digits P (h i)
  dsimp only at h₁
  have h₂:=ticks_one (after_step hk i flag (f i) rad digits data)
  rw [priceFrom,andFrom]
  by_cases hi:i.val+1<J
  · rw [dite_eq_left hi,dite_eq_left hi]
    rw [nextPhase,dite_eq_left hi] at h₂
    have h₃:=encoded_from hk ⟨i.val+1,hi⟩ (flag && f i) rad digits P h
    dsimp only at h₃
    have ht:=ticks_join (ticks_join h₁ h₂) h₃
    convert ht using 1
  · rw [dite_eq_right hi,dite_eq_right hi]
    rw [nextPhase,dite_eq_right hi] at h₂
    have h₃:TM2.step (machine hk) (cfg (some (.done (flag && f i))) none rad digits data [])=
        some (cfg none (some (flag && f i)) rad digits data []):=rfl
    have ht:=ticks_join (ticks_join h₁ h₂) (ticks_one h₃)
    convert ht using 1
termination_by J-i.val
decreasing_by omega

theorem andFrom_true {J:ℕ} (i:Fin J) (flag:Bool) (f:Fin J→Bool):
    andFrom i flag f=true ↔ flag=true ∧ ∀j,i.val≤j.val→f j=true := by
  rw [andFrom]
  by_cases hi:i.val+1<J
  · rw [dite_eq_left hi,andFrom_true ⟨i.val+1,hi⟩]
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨⟨hf,hfi⟩,ht⟩
      refine ⟨hf,?_⟩
      intro j hj
      by_cases he:j=i
      · subst j;exact hfi
      · apply ht
        have hh:j.val≠i.val:=fun h=>he (Fin.ext h)
        omega
    · rintro ⟨hf,ht⟩
      exact ⟨⟨hf,ht i (Nat.le_refl _)⟩,fun j hj=>ht j (by change i.val+1≤j.val at hj;omega)⟩
  · rw [dite_eq_right hi,Bool.and_eq_true]
    constructor
    · rintro ⟨hf,hfi⟩
      refine ⟨hf,?_⟩
      intro j hj
      have he:j=i:=Fin.ext (by omega)
      subst j;exact hfi
    · rintro ⟨hf,ht⟩
      exact ⟨hf,ht i (Nat.le_refl _)⟩
termination_by J-i.val
decreasing_by omega

end SharpSparseBases.Algorithm.Binary.LocalConjunction

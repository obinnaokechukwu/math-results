module
public import SharpSparseBases.AlgorithmMachineCompactPrep
public import SharpSparseBases.AlgorithmMachineOdometerFromCaps

/-! Raw source caps preparation. Actual odometer emits the canonical
compact key list into the same physical compact-prep key owner; no
supplied key list or prepared addresses are part of the input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawCompactPrep
open Turing
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler StackLinker
inductive Bank | prep (k : CompactPrep.Bank) | odo (k : OdometerFromCaps.Bank)
deriving DecidableEq, Repr, Fintype
inductive Phase | odo (p : OdometerFromCaps.Phase) | prep (p : CompactPrep.Phase) | done
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank) := Bool
abbrev Reg := Option Bool
abbrev Stmt := TM2.Stmt Alphabet Phase Reg
abbrev Cfg := TM2.Cfg Alphabet Phase Reg

def odoSlot : OdometerFromCaps.Bank→Bank
  | .loop .final=>.prep CompactPrep.keysBank
  | k=>.odo k
def odoLayout : Layout OdometerFromCaps.Alphabet Alphabet :=
  ⟨⟨odoSlot,by decide⟩,fun _=>Equiv.refl Bool⟩
def prepLayout : Layout CompactPrep.Alphabet Alphabet :=
  ⟨⟨Bank.prep,fun _ _ h=>Bank.prep.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
  | .odo p=>relocate odoLayout Phase.odo (fun _=>.prep (.key (.read .next))) (OdometerFromCaps.machine p)
  | .prep p=>relocate prepLayout Phase.prep (fun _=>.done) (CompactPrep.machine p)
  | .done=>.halt

def owners (p : CompactPrep.Bank→List Bool) (o : OdometerFromCaps.Bank→List Bool) : Bank→List Bool
  | .prep k=>p k | .odo k=>o k

def input (b w : ℕ) (caps : Degree) (fs : List Factor) (q : Degree) : Cfg :=
  let pcfg:=CompactPrep.input b w caps fs q
  let ocfg:=OdometerFromCaps.input b caps
  ⟨some (.odo (.init .next)),none,owners
    (Function.update pcfg.stk CompactPrep.keysBank (ocfg.stk (.loop .final)))
    (Function.update ocfg.stk (.loop .final) [])⟩

def output (b w : ℕ) (caps : Degree) (fs : List Factor) (q : Degree) : Cfg :=
  let pcfg:=CompactPrep.output b w caps fs q
  let ocfg:=OdometerFromCaps.output b caps
  ⟨none,pcfg.var,owners pcfg.stk (Function.update ocfg.stk (.loop .final) [])⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | odo p=>rw [machine,relocate_calls];exact OdometerFromCaps.stack_calls p
  | prep p=>rw [machine,relocate_calls];exact CompactPrep.stack_calls p
  | done=>decide

private theorem odoGet {s : Bank→List Bool} {t : OdometerFromCaps.Bank→List Bool}
    (h : project odoLayout s=t) (k : OdometerFromCaps.Bank) : s (odoSlot k)=t k := by
  have hh:=congrFun h k;change (s (odoSlot k)).map id=t k at hh;simpa using hh
private theorem prepGet {s : Bank→List Bool} {t : CompactPrep.Bank→List Bool}
    (h : project prepLayout s=t) (k : CompactPrep.Bank) : s (.prep k)=t k := by
  have hh:=congrFun h k;change (s (.prep k)).map id=t k at hh;simpa using hh

private theorem odoFrame {s t : Bank→List Bool}
    (h : ∀ j,(∀ k,j≠odoLayout.slot k)→t j=s j)
    (k : CompactPrep.Bank) (hk : k≠CompactPrep.keysBank) : t (.prep k)=s (.prep k) := by
  apply h
  intro j
  cases j with
  | loop p=>cases p with
    | final=>intro he;exact hk (Bank.prep.inj he)
    | serial p=>intro he;cases he
    | work=>intro he;cases he
  | caps | saved | temp=>intro he;cases he

def rawPrice (b w : ℕ) (caps : Degree) (fs : List Factor) (q : Degree) : ℕ :=
  OdometerFromCaps.totalPrice b caps+CompactPrep.prepPrice b w caps fs q+1

theorem encoded_raw_prep (b w : ℕ) (caps : Degree) (fs : List Factor) (q : Degree)
    (hc : ∀ x∈caps,x<2^b)
    (hf : ∀ f∈fs,∀ m∈f,m.1.length=caps.length ∧ ∀ x∈m.1,x<2^b)
    (hq : ∀ x∈q,x<2^b)
    (hp : ∀ p∈baseTable caps,p.1.length=q.length ∧ ∀ x∈p.1,x<2^b) :
    ∃ n≤rawPrice b w caps fs q,Ticks (TM2.step machine) n (input b w caps fs q) (output b w caps fs q) := by
  let start:=input b w caps fs q
  obtain ⟨n,hn,ht⟩:=OdometerFromCaps.encoded_keys_from_caps b caps hc
  have hr : Related odoLayout Phase.odo (fun _=>.prep (.key (.read .next)))
      (OdometerFromCaps.input b caps) start := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (start.stk (odoSlot k)).map id=_
    rw [List.map_id]
    cases k with
    | loop j=>cases j <;> rfl
    | caps | saved | temp=>rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next odoLayout Phase.odo (fun _=>.prep (.key (.read .next)))
    OdometerFromCaps.machine machine (fun _=>rfl) ht hr
  let pInput:=CompactPrep.input b w caps fs q
  have hk : s (.prep CompactPrep.keysBank)=pInput.stk CompactPrep.keysBank :=
    odoGet hsv (.loop .final)
  obtain ⟨m,hm,hp'⟩:=CompactPrep.encoded_prep b w caps fs q hc hf hq hp
  have hrel' : Related prepLayout Phase.prep (fun _=>.done) pInput
      ⟨some (.prep (.key (.read .next))),none,s⟩ := by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (s (.prep k)).map id=pInput.stk k
    rw [List.map_id]
    by_cases hK : k=CompactPrep.keysBank
    · subst k;exact hk
    · rw [odoFrame hsf k hK]
      change (Function.update pInput.stk CompactPrep.keysBank _ k)=pInput.stk k
      exact Function.update_of_ne hK _ _
  obtain ⟨t,ht',htv,htf⟩:=halt_to_next prepLayout Phase.prep (fun _=>.done)
    CompactPrep.machine machine (fun _=>rfl) hp' hrel'
  have he : t=(output b w caps fs q).stk := by
    funext k
    cases k with
    | prep j=>exact prepGet htv j
    | odo j=>
      have hframe : t (.odo j)=s (.odo j) := htf _ (by intro k;cases k <;> decide +revert)
      rw [hframe]
      by_cases hJ : j=.loop .final
      · subst j
        rw [hsf (.odo (.loop .final)) (by
          intro k;cases k with
          | loop l=>cases l <;> decide +revert
          | caps | saved | temp=>decide)]
        rfl
      · have hh:=odoGet hsv j
        have hslot : odoSlot j=.odo j := by
          cases j with
          | loop k=>cases k <;> first | rfl | contradiction
          | caps | saved | temp=>rfl
        rw [hslot] at hh
        rw [hh]
        change _=Function.update (OdometerFromCaps.output b caps).stk (.loop .final) [] j
        rw [Function.update_of_ne hJ]
        rfl
  subst t
  have hlast : TM2.step machine ⟨some .done,(CompactPrep.output b w caps fs q).var,
    (output b w caps fs q).stk⟩=some (output b w caps fs q):=rfl
  exact ⟨n+m+1,by unfold rawPrice;omega,ticks_join (ticks_join hs ht') (ticks_one hlast)⟩

end SharpSparseBases.Algorithm.Binary.RawCompactPrep

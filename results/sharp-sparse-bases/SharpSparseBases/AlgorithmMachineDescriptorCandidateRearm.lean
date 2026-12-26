module
public import SharpSparseBases.AlgorithmMachineDescriptorFamiliesFinite
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory
public import SharpSparseBases.AlgorithmMachinePrefixRankAppend
import Mathlib.Tactic

/-! Charge all actual candidate-local rank scratch retirement, then
reset literal sentinel owners and copy the real original prefix and
original descending index template. The four source dimensions,
both shapes, all shared grid tables, width/remaining-slot context and
weight owners are physically framed. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorCandidateRearm
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev GBank:=DescriptorFamilyLayout.Bank
def prefixBank:GBank:=.base (.base (some (.child (.core (.raw .prefix)))))
def indexBank:GBank:=.base DescriptorFamilies.idxBank
def jobBank:GBank:=.base DescriptorFamilies.wireBank
def keep : GBank→Bool
 | .hitRank _ | .hitWork | .pairRank _ | .pairWork | .penaltyRank _ | .penaltyWork=>false
 | b=>!(b==prefixBank||b==indexBank||b==jobBank)
abbrev K:=Fintype.card (FiniteDrain.Scratch keep)
inductive Bank | gen (b:GBank) | prefix | index | work deriving DecidableEq
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | drain (p:FiniteDrain.Phase K) | seed | copy (b:Bool) (p:CompactCopy.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def drainLayout:Layout (@FiniteDrain.Alphabet GBank) Alphabet:=⟨⟨Bank.gen,fun _ _ h=>Bank.gen.inj h⟩,fun _=>Equiv.refl Bool⟩
def copySlot (b:Bool):CompactCopy.Bank→Bank
 | .source=>if b then .index else .prefix
 | .work=>.work
 | .out=>.gen (if b then indexBank else prefixBank)
def copyLayout (b:Bool):Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot b,by intro a c h;cases a <;> cases c <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def start:Phase:=.drain (FiniteDrain.start K)
noncomputable def machine:Phase→Stmt
 | .drain p=>relocate drainLayout Phase.drain (fun _=>.seed) (FiniteDrain.machine (FiniteDrain.scratchSlots keep) p)
 | .seed=>.push (.gen (.hitRank .out)) (fun _=>false)
   (.push (.gen (.pairRank .out)) (fun _=>false)
   (.push (.gen (.penaltyRank .out)) (fun _=>false)
   (.push (.gen jobBank) (fun _=>false) (.goto fun _=>.copy false .take))))
 | .copy b p=>relocate (copyLayout b) (.copy b) (fun _=>if b then .done else .copy true .take) (CompactCopy.machine p)
 | .done=>.halt
def owners (g:GBank→List Bool) (pre idx:List Bool):Bank→List Bool
 | .gen b=>g b | .prefix=>pre | .index=>idx | .work=>[]
def cfg (p:Option Phase) (g:GBank→List Bool) (pre idx:List Bool):Cfg:=⟨p,none,owners g pre idx⟩
def cleared (g:GBank→List Bool):GBank→List Bool:=fun b=>if keep b then g b else []
def seeded (g:GBank→List Bool):GBank→List Bool:=
  Function.update (Function.update (Function.update (Function.update (cleared g) (.hitRank .out) [false]) (.pairRank .out) [false]) (.penaltyRank .out) [false]) jobBank [false]
def ready (g:GBank→List Bool) (pre idx:List Bool):GBank→List Bool:=
  Function.update (Function.update (seeded g) prefixBank pre) indexBank idx
theorem drain_run (g:GBank→List Bool) (pre idx:List Bool) (U:ℕ) (hU:∀ b,(g b).length≤U):
    ∃ n≤Fintype.card GBank*(U+1)+1,
      Ticks (TM2.step machine) n (cfg (some start) g pre idx) (cfg (some .seed) (cleared g) pre idx):=by
  obtain ⟨n,hn,z,h,hl,hv,he⟩:=FiniteDrain.actual_clear keep g none U hU
  have hz:z=⟨none,none,cleared g⟩:=by
    cases z with
    | mk l v stk=>change l=none at hl;change v=none at hv;subst l;subst v;congr;exact funext he
  rw [hz] at h
  have hr:Related drainLayout Phase.drain (fun _=>.seed) (FiniteDrain.cfg (some (FiniteDrain.start K)) none g) (cfg (some start) g pre idx):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change (g b).map id=g b;simp
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next drainLayout Phase.drain (fun _=>.seed) (FiniteDrain.machine (FiniteDrain.scratchSlots keep))
    machine (fun _=>rfl) h hr
  have e:s=owners (cleared g) pre idx:=by
    funext b;cases b with
    | gen b=>have h:=congrFun hp b;change (s (.gen b)).map id=_ at h;simpa [owners] using h
    | «prefix»=>apply hf;intro q h;cases h
    | index=>apply hf;intro q h;cases h
    | work=>apply hf;intro q h;cases h
  rw [e] at hs
  exact ⟨n,hn,hs⟩
theorem seed_step (g:GBank→List Bool) (pre idx:List Bool):
    TM2.step machine (cfg (some .seed) (cleared g) pre idx)=some (cfg (some (.copy false .take)) (seeded g) pre idx):=by
  simp [machine,TM2.step,TM2.stepAux,cfg]
  funext b;cases b with
  | gen b=>
    by_cases h1:b=.hitRank .out
    · subst b;rfl
    by_cases h2:b=.pairRank .out
    · subst b;rfl
    by_cases h3:b=.penaltyRank .out
    · subst b;rfl
    by_cases h4:b=jobBank
    · subst b;rfl
    simp [owners,seeded,cleared,Function.update,h1,h2,h3,h4]
  | _=>rfl
theorem copy_run (b:Bool) (g:GBank→List Bool) (pre idx:List Bool) (h:(g (if b then indexBank else prefixBank))=[]):
    Ticks (TM2.step machine) (2*(if b then idx.length else pre.length)+3)
      (cfg (some (.copy b .take)) g pre idx)
      (cfg (some (if b then .done else .copy true .take)) (Function.update g (if b then indexBank else prefixBank) (if b then idx else pre)) pre idx):=by
  let src:=if b then idx else pre
  have ht:=CompactCopy.encoded_copy src [] none
  have hr:Related (copyLayout b) (Phase.copy b) (fun _=>if b then .done else .copy true .take)
    (CompactCopy.cfg .take none src [] []) (cfg (some (.copy b .take)) g pre idx):=by
    refine ⟨rfl,rfl,?_⟩;funext r;cases r <;> cases b <;> simp_all [project,copyLayout,copySlot,cfg,owners,src,CompactCopy.cfg,CompactCopy.owners]
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next (copyLayout b) (Phase.copy b) (fun _=>if b then .done else .copy true .take)
    CompactCopy.machine machine (fun _=>rfl) ht hr
  have hget (r:CompactCopy.Bank):s (copySlot b r)=CompactCopy.owners src [] src r:=by
    have e:=congrFun hp r;change (s (copySlot b r)).map id=_ at e;simpa using e
  have he:s=owners (Function.update g (if b then indexBank else prefixBank) src) pre idx:=by
    funext q
    cases q with
    | work=>exact hget .work
    | «prefix»=>cases b with
      | false=>exact hget .source
      | true=>apply hf;intro r;cases r <;> decide
    | index=>cases b with
      | false=>apply hf;intro r;cases r <;> decide
      | true=>exact hget .source
    | gen q=>
      by_cases hq:q=(if b then indexBank else prefixBank)
      · subst q;have e:=hget .out;simpa [copySlot,owners,CompactCopy.owners] using e
      · rw [show owners (Function.update g (if b then indexBank else prefixBank) src) pre idx (.gen q)=g q by simp [owners,Function.update_of_ne hq]]
        apply hf;intro r;cases r <;> cases b <;> simp_all [copyLayout,copySlot]
  rw [he] at hs
  cases b <;> simpa [src,cfg] using hs
theorem encoded (g:GBank→List Bool) (pre idx:List Bool) (U:ℕ) (hU:∀ b,(g b).length≤U):
    ∃ n≤Fintype.card GBank*(U+1)+1+1+(2*pre.length+3)+(2*idx.length+3)+1,
      Ticks (TM2.step machine) n (cfg (some start) g pre idx) (cfg none (ready g pre idx) pre idx):=by
  obtain ⟨n,hn,h⟩:=drain_run g pre idx U hU
  have h0:=ticks_one (seed_step g pre idx)
  have h1:=copy_run false (seeded g) pre idx (by rfl)
  have h2:=copy_run true (Function.update (seeded g) prefixBank pre) pre idx (by rfl)
  simp at h1 h2
  have h3:TM2.step machine (cfg (some .done) (ready g pre idx) pre idx)=some (cfg none (ready g pre idx) pre idx):=rfl
  exact ⟨_,by omega,ticks_join (ticks_join (ticks_join (ticks_join h h0) h1) h2) (ticks_one h3)⟩
end SharpSparseBases.Algorithm.Binary.DescriptorCandidateRearm

module
public import SharpSparseBases.AlgorithmMachineCrossSumCompare
public import SharpSparseBases.AlgorithmMachineCopyWord

/-! Source signed-score comparison with four retained operand owners. Each
cross-sum input is populated by an actual paid physical copy of
its source word; the original operands survive the comparison. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CrossSumPreserve
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler

inductive Operand | a | d | c | b
deriving DecidableEq, Repr, Fintype
def reversed : Operand→Bool
  | _=>false
def target : Operand→CrossSumCompare.Bank
  | .a=>.add false .x | .d=>.add false .y
  | .c=>.add true .x | .b=>.add true .y

inductive Bank | arg (o:Operand) | ratio (b:CrossSumCompare.Bank) | saved | scratch
deriving DecidableEq, Repr, Fintype

inductive Phase | copy (o:Operand) (p:CopyWord.Phase) | ratio (p:CrossSumCompare.Phase) | done
deriving DecidableEq, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def next (o:Operand) (_:Register):Phase :=
  match o with
  | .a=>.copy .d (.read false)
  | .d=>.copy .c (.read false)
  | .c=>.copy .b (.read false)
  | .b=>.ratio (.add false CrossSumCompare.addInit)

def copySlot (o:Operand) : CopyWord.Bank→Bank
  | .source=>.arg o | .saved=>.saved
  | .reverseCopy=>if reversed o then .ratio (target o) else .scratch
  | .forwardCopy=>if reversed o then .scratch else .ratio (target o)

def copyLayout (o:Operand):Layout CopyWord.Alphabet Alphabet :=
  ⟨⟨copySlot o,by intro i j h;cases o <;> cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def ratioLayout : Layout CrossSumCompare.Alphabet Alphabet :=
  ⟨⟨Bank.ratio,fun _ _ h=>Bank.ratio.inj h⟩,fun _=>Equiv.refl Bool⟩

def machine : Phase→Stmt
  | .copy o p=>relocate (copyLayout o) (Phase.copy o) (next o) (CopyWord.machine p)
  | .ratio p=>relocate ratioLayout Phase.ratio (fun _=>.done) (CrossSumCompare.machine p)
  | .done=>.halt

def state (q:Option Phase) (r:Register) (s:∀ k:Bank,List (Alphabet k)):Cfg:=⟨q,r,s⟩

def owners (a b c d:List Bool) (ratio:∀k:CrossSumCompare.Bank,List (CrossSumCompare.Alphabet k))
    (saved scratch:List Bool) : ∀ k:Bank,List (Alphabet k)
  | .arg .a=>a | .arg .b=>b | .arg .c=>c | .arg .d=>d
  | .ratio k=>ratio k | .saved=>saved | .scratch=>scratch

def input (w a b c d:ℕ):Cfg :=
  state (some (.copy .a (.read false))) none (owners (bits w a) (bits w b) (bits w c) (bits w d) (fun _=>[]) [] [])

theorem stack_calls (p:Phase):stackCalls (machine p)≤3 := by
  cases p with
  | copy o p=>rw [machine,relocate_calls]; exact CopyWord.stack_calls p
  | ratio p=>rw [machine,relocate_calls];exact CrossSumCompare.stack_calls p
  | done=>decide

theorem copy_stage (o:Operand) (xs:List Bool) (s:∀ k:Bank,List (Alphabet k)) (r:Register)
    (hsrc:s (.arg o)=xs) (hsaved:s .saved=[]) (hscratch:s .scratch=[])
    (hblank:s (.ratio (target o))=[]) :
    ∃ n≤3*xs.length+4,Ticks (TM2.step machine) n
      (state (some (.copy o (.read (reversed o)))) r s)
      (state (some (next o none)) none
        (Function.update s (.ratio (target o)) (if reversed o then xs.reverse else xs))) := by
  by_cases ho:reversed o=true
  · have hrslot : copySlot o .reverseCopy=.ratio (target o) := by rw [copySlot,ite_eq_left ho]
    have hfslot : copySlot o .forwardCopy=.scratch := by rw [copySlot,ite_eq_left ho]
    have h:=CopyWord.encoded_reverse_copy xs r
    have rel : Related (copyLayout o) (Phase.copy o) (next o)
        (CopyWord.cfg (some (.read true)) r xs [] [] [])
        (state (some (.copy o (.read (reversed o)))) r s) := by
      refine ⟨by simp [state,ho,Label,CopyWord.cfg],rfl,?_⟩
      funext j
      change (s (copySlot o j)).map id=CopyWord.owners xs [] [] [] j
      cases j
      · simp [copySlot,hsrc,CopyWord.owners]
      · simp [copySlot,hsaved,CopyWord.owners]
      · rw [List.map_id_fun]
        exact (@congrArg Bank (List Bool) _ _ (fun k=>s k) hrslot).trans hblank
      · rw [List.map_id_fun]
        exact (@congrArg Bank (List Bool) _ _ (fun k=>s k) hfslot).trans hscratch
    obtain ⟨t,ht,hv,hframe⟩:=halt_to_next (copyLayout o) (Phase.copy o) (next o)
      CopyWord.machine machine (fun _=>rfl) h rel
    have he:t=Function.update s (.ratio (target o)) xs.reverse := by
      funext k
      by_cases hk:k=.ratio (target o)
      · subst k
        have hh:=congrFun hv CopyWord.Bank.reverseCopy
        change (t (copySlot o .reverseCopy)).map id=_ at hh
        rw [List.map_id_fun] at hh
        rw [Function.update_self]
        exact (@congrArg Bank (List Bool) _ _ (fun k=>t k) hrslot).symm.trans hh
      · rw [Function.update_of_ne hk]
        by_cases harg:k=.arg o
        · subst k
          have hh:=congrFun hv CopyWord.Bank.source
          simpa [project,copyLayout,copySlot,CopyWord.owners,hsrc] using hh
        · by_cases hs:k=.saved
          · subst k
            have hh:=congrFun hv CopyWord.Bank.saved
            simpa [project,copyLayout,copySlot,CopyWord.owners,hsaved] using hh
          · by_cases hsc:k=.scratch
            · subst k
              have hh:=congrFun hv CopyWord.Bank.forwardCopy
              change (t (copySlot o .forwardCopy)).map id=[] at hh
              rw [List.map_id_fun] at hh
              exact (@congrArg Bank (List Bool) _ _ (fun k=>t k) hfslot).symm.trans (hh.trans hscratch.symm)
            · exact hframe k (by intro j;cases j <;> simp [copyLayout,copySlot,ho,harg,hs,hsc,hk])
    rw [he] at ht
    exact ⟨2*xs.length+3,by omega,by simpa [state,ho] using ht⟩
  · have hrslot : copySlot o .reverseCopy=.scratch := by rw [copySlot,ite_eq_right ho]
    have hfslot : copySlot o .forwardCopy=.ratio (target o) := by rw [copySlot,ite_eq_right ho]
    have h:=CopyWord.encoded_forward_copy xs r
    have rel : Related (copyLayout o) (Phase.copy o) (next o)
        (CopyWord.cfg (some (.read false)) r xs [] [] [])
        (state (some (.copy o (.read (reversed o)))) r s) := by
      refine ⟨by simp [state,ho,Label,CopyWord.cfg],rfl,?_⟩
      funext j
      change (s (copySlot o j)).map id=CopyWord.owners xs [] [] [] j
      cases j
      · simp [copySlot,hsrc,CopyWord.owners]
      · simp [copySlot,hsaved,CopyWord.owners]
      · rw [List.map_id_fun]
        exact (@congrArg Bank (List Bool) _ _ (fun k=>s k) hrslot).trans hscratch
      · rw [List.map_id_fun]
        exact (@congrArg Bank (List Bool) _ _ (fun k=>s k) hfslot).trans hblank
    obtain ⟨t,ht,hv,hframe⟩:=halt_to_next (copyLayout o) (Phase.copy o) (next o)
      CopyWord.machine machine (fun _=>rfl) h rel
    have he:t=Function.update s (.ratio (target o)) xs := by
      funext k
      by_cases hk:k=.ratio (target o)
      · subst k
        have hh:=congrFun hv CopyWord.Bank.forwardCopy
        change (t (copySlot o .forwardCopy)).map id=_ at hh
        rw [List.map_id_fun] at hh
        rw [Function.update_self]
        exact (@congrArg Bank (List Bool) _ _ (fun k=>t k) hfslot).symm.trans hh
      · rw [Function.update_of_ne hk]
        by_cases harg:k=.arg o
        · subst k
          have hh:=congrFun hv CopyWord.Bank.source
          simpa [project,copyLayout,copySlot,CopyWord.owners,hsrc] using hh
        · by_cases hs:k=.saved
          · subst k
            have hh:=congrFun hv CopyWord.Bank.saved
            simpa [project,copyLayout,copySlot,CopyWord.owners,hsaved] using hh
          · by_cases hsc:k=.scratch
            · subst k
              have hh:=congrFun hv CopyWord.Bank.reverseCopy
              change (t (copySlot o .reverseCopy)).map id=[] at hh
              rw [List.map_id_fun] at hh
              exact (@congrArg Bank (List Bool) _ _ (fun k=>t k) hrslot).symm.trans (hh.trans hscratch.symm)
            · exact hframe k (by intro j;cases j <;> simp [copyLayout,copySlot,ho,harg,hs,hsc,hk])
    rw [he] at ht
    exact ⟨_,le_rfl,by simpa [state,ho] using ht⟩

theorem encoded_preserved_compare (w a b c d:ℕ)
    (had:a+d<2^w) (hcb:c+b<2^w) :
    ∃ n≤36*w+38,
      Ticks (TM2.step machine) n (input w a b c d)
        (state none none (owners (bits w a) (bits w b) (bits w c) (bits w d)
          (CrossSumCompare.terminalOwners w a b c d (decide (a+d≤c+b))) [] [])) := by
  let s0:=(input w a b c d).stk
  let s1:=Function.update s0 (.ratio (target .a)) (bits w a)
  let s2:=Function.update s1 (.ratio (target .d)) (bits w d)
  let s3:=Function.update s2 (.ratio (target .c)) (bits w c)
  let s4:=Function.update s3 (.ratio (target .b)) (bits w b)
  obtain ⟨n1,hn1,h1⟩:=copy_stage .a (bits w a) s0 none rfl rfl rfl rfl
  obtain ⟨n2,hn2,h2⟩:=copy_stage .d (bits w d) s1 none (by rfl) (by rfl) (by rfl) (by rfl)
  obtain ⟨n3,hn3,h3⟩:=copy_stage .c (bits w c) s2 none (by rfl) (by rfl) (by rfl) (by rfl)
  obtain ⟨n4,hn4,h4⟩:=copy_stage .b (bits w b) s3 none (by rfl) (by rfl) (by rfl) (by rfl)
  have h12:=ticks_join h1 h2
  have h123:=ticks_join h12 h3
  have h1234:=ticks_join h123 h4
  change Ticks (TM2.step machine) (n1+n2+n3+n4) (input w a b c d)
    (state (some (.ratio (.add false CrossSumCompare.addInit))) none s4) at h1234
  obtain ⟨k,hk,hr⟩:=CrossSumCompare.encoded_compare w a b c d had hcb
  have hrel:Related ratioLayout Phase.ratio (fun _=>.done) (CrossSumCompare.input w a b c d)
      (state (some (.ratio (.add false CrossSumCompare.addInit))) none s4) := by
    refine ⟨rfl,rfl,?_⟩
    funext j
    change (s4 (.ratio j)).map id=(CrossSumCompare.input w a b c d).stk j
    rw [List.map_id_fun]
    cases j with
    | add side j=>cases side <;> cases j <;> rfl
    | _=>rfl
  obtain ⟨t,ht,hv,hf⟩:=halt_to_next ratioLayout Phase.ratio (fun _=>.done)
    CrossSumCompare.machine machine (fun _=>rfl) hr hrel
  have ht' : t=owners (bits w a) (bits w b) (bits w c) (bits w d)
      (CrossSumCompare.terminalOwners w a b c d (decide (a+d≤c+b))) [] [] := by
    funext j
    cases j with
    | ratio j=>
      have he:=congrFun hv j
      change (t (.ratio j)).map id=CrossSumCompare.terminalOwners w a b c d (decide (a+d≤c+b)) j at he
      simpa [owners] using he
    | arg o=>have he:=hf (.arg o) (by intro k h;cases h);cases o <;> exact he
    | saved=>exact hf _ (by intro k h;cases h)
    | scratch=>exact hf _ (by intro k h;cases h)
  rw [ht'] at ht
  have hhalt : TM2.step machine (state (some .done) none (owners (bits w a) (bits w b) (bits w c) (bits w d)
      (CrossSumCompare.terminalOwners w a b c d (decide (a+d≤c+b))) [] []))=
      some (state none none (owners (bits w a) (bits w b) (bits w c) (bits w d)
        (CrossSumCompare.terminalOwners w a b c d (decide (a+d≤c+b))) [] [])) := rfl
  have hall:=ticks_join (ticks_join h1234 ht) (ticks_one hhalt)
  exact ⟨_,by simp only [bits_length] at *;omega,hall⟩

end SharpSparseBases.Algorithm.Binary.CrossSumPreserve

module
public import SharpSparseBases.AlgorithmMachineWeightedMask

/-! Physical composition: the actual incidence lookup output bank
becomes the literal tag parser input without moving or fabricating
bits. Incidence data is preserved and the compact factors are emitted
on an independent bank. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedMaskFactors
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank | read (k : Recount.Bank) | factor (k : WeightedFactors.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | read (p : Recount.Phase) | factor (p : WeightedFactors.Phase) | done
deriving DecidableEq, Repr
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def readLayout : Layout Recount.Alphabet Alphabet:=⟨⟨Bank.read,fun _ _ h=>Bank.read.inj h⟩,fun _=>Equiv.refl Bool⟩
def factorSlot : WeightedFactors.Bank→Bank
 | .source=>.read .marks
 | k=>.factor k
def factorLayout : Layout WeightedFactors.Alphabet Alphabet:=
 ⟨⟨factorSlot,by intro k l h;cases k <;> cases l <;> simp_all [factorSlot]⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
 | .read p=>relocate readLayout Phase.read (fun _=>.factor .head) (Recount.machine p)
 | .factor p=>relocate factorLayout Phase.factor (fun _=>.done) (WeightedFactors.machine p)
 | .done=>.halt
def owners (b w : ℕ) (mask req tags out : List Bool) : Bank→List Bool
 | .read k=>Recount.owners mask [] [] [] [] [] req [] tags k
 | .factor k=>WeightedFactor.owners (bits b 0) (bits w 0) [] [] [] out k
def cfg (p : Phase) (b w : ℕ) (mask req tags out : List Bool) : Cfg:=⟨some p,none,owners b w mask req tags out⟩
def input (b w : ℕ) (mask : List Bool) (req : List Recount.Request) : Cfg:=
  cfg (.read .request) b w mask (Recount.recountWire req) [] [false]
def output (b w : ℕ) (mask : List Bool) (ts : List (List WeightedTag.Tag)) : Cfg:=
  ⟨none,none,owners b w mask [] [] (CompactFactor.factorsWire b w ((ts.map WeightedFactor.supportFactor).reverse))⟩

theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | read p=>rw [machine,relocate_calls];exact Recount.stack_calls p
  | factor p=>rw [machine,relocate_calls];exact WeightedFactors.stack_calls p
  | done=>decide

theorem encoded_raw_factors (b w : ℕ) (mask : List Bool) (req : List Recount.Request)
    (ts : List (List WeightedTag.Tag)) (hb : 0<b) (hw : 0<w)
    (hv : WeightedMask.valid mask req) (he : req.map (Recount.requestHit mask)=WeightedFactors.wire ts) :
    ∃ n≤Recount.clock req+WeightedFactors.loopPrice b w ts+2,
      Ticks (TM2.step machine) n (input b w mask req) (output b w mask ts) := by
  have hR:=Recount.encoded_recount mask req hv
  have hr : Related readLayout Phase.read (fun _=>.factor .head)
    (Recount.input mask req) (input b w mask req) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((Recount.input mask req).stk k).map id=_;rw [List.map_id]
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next readLayout Phase.read (fun _=>.factor .head)
    Recount.machine machine (fun _=>rfl) hR hr
  have hs' : s=owners b w mask [] (WeightedFactors.wire ts) [false] := by
    funext k
    cases k with
    | read k=>have hh:=congrFun hsv k;change (s (.read k)).map id=_ at hh;simpa [he,Recount.clean,Recount.cfg,Recount.owners,owners] using hh
    | factor k=>apply hsf;intro j;cases j <;> decide +revert
  subst s
  obtain ⟨n,hn,hF⟩:=WeightedFactors.encoded_factors b w ts hb hw
  have hf : Related factorLayout Phase.factor (fun _=>.done)
    (WeightedFactors.input b w ts)
    (cfg (.factor .head) b w mask [] (WeightedFactors.wire ts) [false]) := by
    refine ⟨rfl,rfl,?_⟩;funext k
    cases k <;> simp [project,factorLayout,factorSlot,cfg,owners,WeightedFactors.input,WeightedFactors.cfg,WeightedFactor.owners,Recount.owners]
  obtain ⟨t,ht,htv,htf⟩:=halt_to_next factorLayout Phase.factor (fun _=>.done)
    WeightedFactors.machine machine (fun _=>rfl) hF hf
  let fs:=CompactFactor.factorsWire b w ((ts.map WeightedFactor.supportFactor).reverse)
  have ht' : t=owners b w mask [] [] fs := by
    funext k
    cases k with
    | read k=>
      cases k with
      | marks=>have hh:=congrFun htv WeightedFactor.Bank.source;change (t (.read .marks)).map id=_ at hh;simpa [WeightedFactors.output,WeightedFactor.owners,owners,Recount.owners] using hh
      | read k=>apply htf;intro j;cases j <;> decide +revert
      | stream | marksRev=>apply htf;intro j;cases j <;> decide +revert
    | factor k=>
      cases k with
      | source=>apply htf;intro j;cases j <;> decide +revert
      | mono k=>have hh:=congrFun htv (.mono k);change (t (.factor (.mono k))).map id=_ at hh;simpa [WeightedFactors.output,WeightedFactor.owners,owners] using hh
      | work=>have hh:=congrFun htv WeightedFactor.Bank.work;change (t (.factor .work)).map id=_ at hh;simpa [WeightedFactors.output,WeightedFactor.owners,owners] using hh
      | out=>have hh:=congrFun htv WeightedFactor.Bank.out;change (t (.factor .out)).map id=_ at hh;simpa [WeightedFactors.output,WeightedFactor.owners,owners,fs] using hh
  subst t
  have hEnd : TM2.step machine (cfg .done b w mask [] [] fs)=some (output b w mask ts):=rfl
  exact ⟨Recount.clock req+n+1,by omega,ticks_join (ticks_join hs ht) (ticks_one hEnd)⟩


theorem encoded_source_factors (b w : ℕ) {B N : ℕ} (d : WeightedTagSource.Descr B N)
    (pre : List (ColumnToken B N)) (rest : List (List (ColumnToken B N)))
    (hb : 0<b) (hw : 0<w) :
    let req:=WeightedMask.factorsRequests d.kind ((pre.map fun t=>[t])++rest)
    let ts:=WeightedTagSource.supports d pre rest
    ∃ n≤Recount.clock req+WeightedFactors.loopPrice b w ts+2,
      Ticks (TM2.step machine) n (input b w (WeightedMask.mask d.kind) req)
        (output b w (WeightedMask.mask d.kind) ts) := by
  dsimp
  exact encoded_raw_factors b w _ _ _ hb hw (WeightedMask.factors_valid _ _) (WeightedMask.source_request_exact d pre rest)

theorem source_payload (b w : ℕ) {B N : ℕ} (d : WeightedTagSource.Descr B N)
    (pre : List (ColumnToken B N)) (rest : List (List (ColumnToken B N))) :
    (output b w (WeightedMask.mask d.kind) (WeightedTagSource.supports d pre rest)).stk (.factor .out)=
      CompactFactor.factorsWire b w (aggregate (sampleOf (WeightedTagSource.term d).factors pre rest)).reverse := by
  exact WeightedFactors.source_output b w d pre rest

end SharpSparseBases.Algorithm.Binary.WeightedMaskFactors

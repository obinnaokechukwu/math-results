module
public import SharpSparseBases.AlgorithmMachinePivotTargetFlags
public import SharpSparseBases.AlgorithmMachinePivotMissEval
public import SharpSparseBases.AlgorithmMachineCopyWord
import Mathlib.Tactic
/-! Actual one target miss numerator from the shared literal selected
column mark queue. A paid queue copy is consumed by physical target flag
extraction; its output bank is aliased directly to the actual factor
serializer's flags input. Shared queue, target index, and raw s/s−1
binary words remain preserved for another target. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotTargetMiss
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | target (b:PivotTargetFlags.Bank) | miss (b:PivotMissEval.Bank) | original | saved | rev
deriving DecidableEq, Repr, Fintype
inductive Phase | copy (p:CopyWord.Phase) | target (p:PivotTargetFlags.Phase) | miss (p:PivotMissEval.Phase) | done
deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def copySlot:CopyWord.Bank→Bank
  | .source=>.original | .saved=>.saved | .reverseCopy=>.rev | .forwardCopy=>.target .input
def copyLayout:Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def targetSlot:PivotTargetFlags.Bank→Bank
  | .out=>.miss (.wire .flags) | b=>.target b
def targetLayout:Layout PivotTargetFlags.Alphabet Alphabet:=
  ⟨⟨targetSlot,by intro a b h;cases a <;> cases b <;> simp_all [targetSlot]⟩,fun _=>Equiv.refl Bool⟩
def missLayout:Layout PivotMissEval.Alphabet Alphabet:=
  ⟨⟨Bank.miss,fun _ _ h=>Bank.miss.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.target .next) (CopyWord.machine p)
  | .target p=>relocate targetLayout Phase.target (fun _=>.miss (.wire .next)) (PivotTargetFlags.machine p)
  | .miss p=>relocate missLayout Phase.miss (fun _=>.done) (PivotMissEval.machine p)
  | .done=>.halt
def owners (orig input index:List Bool) (words:Bool→List Bool) (flags seed result:List Bool):Bank→List Bool
  | .original=>orig | .target b=>PivotTargetFlags.owners input index [] [] [] [] [] [] b
  | .miss b=>PivotMissEval.owners words flags [] seed result b
  | _=>[]
def cfg (q:Option Phase) (v:Register) (orig input index:List Bool) (words:Bool→List Bool) (flags seed result:List Bool):Cfg:=
  ⟨q,v,owners orig input index words flags seed result⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact (CopyWord.stack_calls p).trans (by decide)
  | target p=>rw [machine,relocate_calls];exact PivotTargetFlags.stack_calls p
  | miss p=>rw [machine,relocate_calls];exact PivotMissEval.stack_calls p
  | done=>decide

theorem liftExact {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:K=>Bool) P Register} {v:Register} {s:K→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code h ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht

theorem copyRun (queue index seed:List Bool) (words:Bool→List Bool):
    Ticks (TM2.step machine) (3*queue.length+4)
      (cfg (some (.copy (.read false))) none queue [] index words [] seed [])
      (cfg (some (.target .next)) none queue queue index words [] seed []):=by
  apply liftExact copyLayout Phase.copy (fun _=>.target .next) CopyWord.machine (fun _=>rfl) (CopyWord.encoded_forward_copy queue none)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with
    | target b=>cases b <;> first | rfl | exact (hj .forwardCopy rfl).elim
    | _=>rfl

theorem targetRun (ws:List (List Bool)) (j U:ℕ) (h:∀w∈ws,j<w.length ∧ w.length≤U) (words:Bool→List Bool) (seed:List Bool):
    let queue:=TrialList.queueWire ws
    let index:=RowLookup.tokens j
    ∃n≤ws.length*(5*U+5*j+21)+3,Ticks (TM2.step machine) n
      (cfg (some (.target .next)) none queue queue index words [] seed [])
      (cfg (some (.miss (.wire .next))) none queue [] index words (PivotTargetFlags.targetFlags j ws) seed []):=by
  intro queue index
  obtain ⟨n,hn,hr⟩:=PivotTargetFlags.encoded_flags ws j U h
  refine ⟨n,hn,?_⟩
  apply liftExact targetLayout Phase.target (fun _=>.miss (.wire .next)) PivotTargetFlags.machine (fun _=>rfl) hr
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj;cases j with
    | target b=>cases b <;> first | rfl | exact (hj .input rfl).elim
    | miss b=>cases b with
      | wire b=>cases b <;> first | rfl | exact (hj .out rfl).elim
      | prod b=>cases b with
        | inl b=>cases b <;> rfl
        | inr b=>rfl
    | _=>rfl

theorem missRun (queue index:List Bool) (w s:ℕ) (flags:List Bool)
    (hs:0<s) (h1:1<2^w) (hcap:s<2^w) (hpow:s^flags.length<2^w):
    let words:=PivotMissEval.rawWords w s
    let ys:=PivotMissEval.factors s flags
    ∃n≤flags.length*(2*w+4)+1+(PivotFactorWire.records words flags).length+3+
      flags.length*(20*w^2+21*w+9)+w+4,
      Ticks (TM2.step machine) n
      (cfg (some (.miss (.wire .next))) none queue [] index words flags (bits w 1).reverse [])
      (cfg (some .done) none queue [] index words [] [] (bits w ys.prod)):=by
  intro words ys
  obtain ⟨n,hn,hr⟩:=PivotMissEval.encoded_raw w s flags hs h1 hcap hpow
  refine ⟨n,hn,?_⟩
  apply liftExact missLayout Phase.miss (fun _=>.done) PivotMissEval.machine (fun _=>rfl) hr
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];rfl
  · funext b;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with | miss b=>exact (hj b rfl).elim | _=>rfl

theorem encoded_source_target_miss {C:ℕ} (ms:List (Finset (Fin C))) (a:Fin C) (w s:ℕ)
    (hs:0<s) (h1:1<2^w) (hcap:s<2^w) (hpow:s^ms.length<2^w):
    let queue:=TrialList.queueWire (ms.map Bitmap.mask)
    let index:=RowLookup.tokens a.val
    let words:=PivotMissEval.rawWords w s
    let flags:=ms.map (fun M=>decide (a∈M))
    ∃n≤3*queue.length+4+ms.length*(5*C+5*a.val+21)+3+
      (flags.length*(2*w+4)+1+(PivotFactorWire.records words flags).length+3+
      flags.length*(20*w^2+21*w+9)+w+4)+1,
      Ticks (TM2.step machine) n
      (cfg (some (.copy (.read false))) none queue [] index words [] (bits w 1).reverse [])
      (cfg none none queue [] index words [] [] (bits w (PivotInteger.missNum s ms a))) :=by
  intro queue index words flags
  have h0:=copyRun queue index (bits w 1).reverse words
  have H:∀x∈ms.map Bitmap.mask,a.val<x.length ∧ x.length≤C:=by
    intro x hx
    obtain ⟨M,_,rfl⟩:=List.mem_map.mp hx
    simp [Bitmap.mask]
  obtain ⟨n,hn,h2⟩:=targetRun (ms.map Bitmap.mask) a.val C H words (bits w 1).reverse
  rw [PivotTargetFlags.bitmap_target] at h2
  obtain ⟨m,hm,h3⟩:=missRun queue index w s flags hs h1 hcap (by simpa [flags] using hpow)
  have he:PivotMissEval.factors s flags=PivotInteger.missFactors s ms a:=by simp [flags,PivotMissEval.factors,PivotInteger.missFactors,List.map_map,Function.comp_def]
  rw [he,show (PivotInteger.missFactors s ms a).prod=PivotInteger.missNum s ms a from (PivotInteger.missNum_as_product s ms a).symm] at h3
  have h4:TM2.step machine (cfg (some .done) none queue [] index words [] [] (bits w (PivotInteger.missNum s ms a)))=
    some (cfg none none queue [] index words [] [] (bits w (PivotInteger.missNum s ms a))) :=rfl
  refine ⟨_,?_,ticks_join (ticks_join (ticks_join h0 h2) h3) (ticks_one h4)⟩
  change n≤(ms.map Bitmap.mask).length*(5*C+5*a.val+21)+3 at hn
  rw [List.length_map] at hn
  change m≤flags.length*(2*w+4)+1+(PivotFactorWire.records words flags).length+3+flags.length*(20*w^2+21*w+9)+w+4 at hm
  omega

end SharpSparseBases.Algorithm.Binary.PivotTargetMiss

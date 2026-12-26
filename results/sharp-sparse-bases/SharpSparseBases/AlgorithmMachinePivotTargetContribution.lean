module
public import SharpSparseBases.AlgorithmMachinePivotTargetMiss
public import SharpSparseBases.AlgorithmMachinePivotCoverageChoose
import Mathlib.Tactic
/-! Actual one target contribution to the integer pivot coverage sum.
Alias the computed miss result and retained unary index into the
coverage update child, preserving shared literal queue and padded words.
No uncharged transfer or supplied miss numerator. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotTargetContribution
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | miss (b:PivotTargetMiss.Bank) | cover (b:PivotCoverageChoose.Bank)
deriving DecidableEq, Repr, Fintype
inductive Phase | miss (p:PivotTargetMiss.Phase) | cover (p:PivotCoverageChoose.Phase) | done
deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def resultSlot:PivotTargetMiss.Bank:=.miss (.prod MultiplierProduct.result)
def indexSlot:PivotTargetMiss.Bank:=.target .index
def coverSlot:PivotCoverageChoose.Bank→Bank
  | .index=>.miss indexSlot
  | .step .miss=>.miss resultSlot
  | b=>.cover b
def coverUnslot:Bank→PivotCoverageChoose.Bank
  | .cover b=>b
  | .miss b=>if b=resultSlot then .step .miss else .index
theorem cover_inj:Function.Injective coverSlot:=by
  apply Function.LeftInverse.injective (g:=coverUnslot)
  intro x
  cases x with
  | step b=>cases b <;> rfl
  | _=>rfl
def coverLayout:Layout PivotCoverageChoose.Alphabet Alphabet:=
  ⟨⟨coverSlot,cover_inj⟩,fun _=>Equiv.refl Bool⟩
def missLayout:Layout PivotTargetMiss.Alphabet Alphabet:=
  ⟨⟨Bank.miss,fun _ _ h=>Bank.miss.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .miss p=>relocate missLayout Phase.miss (fun _=>.cover (.index (.read false))) (PivotTargetMiss.machine p)
  | .cover p=>relocate coverLayout Phase.cover (fun _=>.done) (PivotCoverageChoose.machine p)
  | .done=>.halt
def owners (miss:PivotTargetMiss.Bank→List Bool) (cover:PivotCoverageChoose.Bank→List Bool):Bank→List Bool
  | .miss b=>miss b
  | .cover b=>if b=.index ∨ b=.step .miss then [] else cover b
def cfg (q:Option Phase) (v:Register) (miss:PivotTargetMiss.Bank→List Bool) (cover:PivotCoverageChoose.Bank→List Bool):Cfg:=
  ⟨q,v,owners miss cover⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | miss p=>rw [machine,relocate_calls];exact PivotTargetMiss.stack_calls p
  | cover p=>rw [machine,relocate_calls];exact PivotCoverageChoose.stack_calls p
  | done=>decide

theorem missStage (start finish:PivotTargetMiss.Bank→List Bool) (cover:PivotCoverageChoose.Bank→List Bool)
    (n:ℕ) (h:Ticks (TM2.step PivotTargetMiss.machine) n ⟨some (.copy (.read false)),none,start⟩ ⟨none,none,finish⟩):
    Ticks (TM2.step machine) n (cfg (some (.miss (.copy (.read false)))) none start cover)
      (cfg (some (.cover (.index (.read false)))) none finish cover):=by
  have ha:Related missLayout Phase.miss (fun _=>.cover (.index (.read false)))
    ⟨some (.copy (.read false)),none,start⟩ (cfg (some (.miss (.copy (.read false)))) none start cover):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨s,ht,hp,hf⟩:=halt_to_next missLayout Phase.miss (fun _=>.cover (.index (.read false)))
    PivotTargetMiss.machine machine (fun _=>rfl) h ha
  have he:s=owners finish cover:=by
    funext j;cases j with
    | miss b=>
      have H:=congrFun hp b
      change List.map id _=_ at H
      rw [List.map_id] at H
      exact H
    | cover b=>rw [hf _ (by intro k hk;cases hk)];rfl
  rw [he] at ht
  exact ht

theorem coverProject (miss:PivotTargetMiss.Bank→List Bool) (cover:PivotCoverageChoose.Bank→List Bool)
    (hi:miss indexSlot=cover .index) (hm:miss resultSlot=cover (.step .miss)):
    project coverLayout (owners miss cover)=cover:=by
  funext b
  change List.map id _=_
  rw [List.map_id]
  cases b with
  | index=>exact hi
  | step b=>cases b <;> simp [coverLayout,coverSlot,owners,hm]
  | _=>rfl

theorem coverStage (miss:PivotTargetMiss.Bank→List Bool) (before after:PivotCoverageChoose.Bank→List Bool)
    (hi:miss indexSlot=before .index) (hm:miss resultSlot=before (.step .miss))
    (hi':after .index=before .index) (hm':after (.step .miss)=[]) (n:ℕ) (v:Register)
    (h:Ticks (TM2.step PivotCoverageChoose.machine) n ⟨some (.index (.read false)),none,before⟩ ⟨none,v,after⟩):
    Ticks (TM2.step machine) n (cfg (some (.cover (.index (.read false)))) none miss before)
      (cfg (some .done) v (Function.update miss resultSlot []) after):=by
  have ha:Related coverLayout Phase.cover (fun _=>.done)
    ⟨some (.index (.read false)),none,before⟩ (cfg (some (.cover (.index (.read false)))) none miss before):=
    ⟨rfl,rfl,coverProject miss before hi hm⟩
  obtain ⟨s,ht,hp,hf⟩:=halt_to_next coverLayout Phase.cover (fun _=>.done) PivotCoverageChoose.machine machine (fun _=>rfl) h ha
  let m:=Function.update miss resultSlot []
  have hI:m indexSlot=after .index:=by rw [hi'];exact (Function.update_of_ne (by decide : indexSlot≠resultSlot) _ _).trans hi
  have hM:m resultSlot=after (.step .miss):=by simp [m,hm']
  have H:=coverProject m after hI hM
  have he:s=owners m after:=by
    funext j
    by_cases hj:∃b,j=coverLayout.slot b
    · obtain ⟨b,rfl⟩:=hj
      have A:=congrFun hp b
      have B:=congrFun H b
      change List.map id _=_ at A B
      rw [List.map_id] at A B
      exact A.trans B.symm
    · have hJ:∀b,j≠coverLayout.slot b:=fun b hb=>hj ⟨b,hb⟩
      rw [hf j hJ]
      cases j with
      | miss b=>
        have hB:b≠resultSlot:=by intro he;subst b;exact hj ⟨.step .miss,rfl⟩
        exact (Function.update_of_ne hB _ _).symm
      | cover b=>
        by_cases h:b=.index ∨ b=.step .miss
        · simp [cfg,owners,h]
        · exfalso;apply hj;refine ⟨b,?_⟩
          rcases not_or.mp h with ⟨h1,h2⟩
          cases b with
          | index=>exact (h1 rfl).elim
          | step b=>cases b <;> first | rfl | exact (h2 rfl).elim
          | _=>rfl
  rw [he] at ht
  exact ht

theorem encoded_source_contribution {C:ℕ} (ms:List (Finset (Fin C))) (U:Finset (Fin C)) (a:Fin C)
    (w s q:ℕ) (hs:0<s) (h1:1<2^w) (hcap:s<2^w) (hpow:s^ms.length<2^w)
    (hq:q+(if a∈U then s^ms.length else s^ms.length-PivotInteger.missNum s ms a)<2^w):
    let queue:=TrialList.queueWire (ms.map Bitmap.mask)
    let index:=RowLookup.tokens a.val
    let words:=PivotMissEval.rawWords w s
    let flags:=ms.map fun M=>decide (a∈M)
    let power:=s^ms.length
    let rawU:=Bitmap.mask U
    let output:=q+(if a∈U then power else power-PivotInteger.missNum s ms a)
    ∃n≤3*queue.length+4+ms.length*(5*C+5*a.val+21)+3+
      (flags.length*(2*w+4)+1+(PivotFactorWire.records words flags).length+3+
        flags.length*(20*w^2+21*w+9)+w+4)+1+
      (5*a.val+27*w+40)+1,∃v,
      Ticks (TM2.step machine) n
        (cfg (some (.miss (.copy (.read false)))) none
          (PivotTargetMiss.owners queue [] index words [] (bits w 1).reverse [])
          (PivotCoverageChoose.owners rawU [] (bits w 0) (bits w power) [] [] [] [] [] (bits w q) []))
        (cfg none v (PivotTargetMiss.owners queue [] index words [] [] [])
          (PivotCoverageChoose.owners rawU index (bits w 0) (bits w power) [] [] [] [] [] [] (bits w output))) :=by
  intro queue index words flags power rawU output
  obtain ⟨n,hn,hmiss⟩:=PivotTargetMiss.encoded_source_target_miss ms a w s hs h1 hcap hpow
  let before:=PivotCoverageChoose.owners rawU index (bits w 0) (bits w power) [] [] [] [] (bits w (PivotInteger.missNum s ms a)) (bits w q) []
  let init:=PivotCoverageChoose.owners rawU [] (bits w 0) (bits w power) [] [] [] [] [] (bits w q) []
  let mStart:=PivotTargetMiss.owners queue [] index words [] (bits w 1).reverse []
  let mEnd:=PivotTargetMiss.owners queue [] index words [] [] (bits w (PivotInteger.missNum s ms a))
  have hA:=missStage mStart mEnd init n hmiss
  have hBefore:owners mEnd init=owners mEnd before:=by
    funext k
    cases k with
    | miss b=>rfl
    | cover b=>cases b with
      | index=>rfl
      | step b=>cases b with
        | miss=>rfl
        | sub b=>cases b <;> rfl
        | add b=>cases b <;> rfl
        | _=>rfl
      | _=>rfl
  -- source membership bit is read from the actual U bitmap
  let pre:=rawU.take a.val
  let tail:=rawU.drop (a.val+1)
  have hu: a.val<rawU.length:=by simp [rawU,Bitmap.mask]
  have hp:pre.length=a.val:=by simp [pre,Nat.min_eq_left hu.le]
  have hbit:rawU[a.val]=decide (a∈U):=by simp [rawU,Bitmap.mask]
  have hU:pre++[decide (a∈U)]++tail=rawU:=by
    have H:=List.take_append_drop a.val rawU
    rw [List.drop_eq_getElem_cons hu,hbit] at H
    simpa [pre,tail,List.append_assoc] using H
  have hQ:q+(power-(if decide (a∈U) then 0 else PivotInteger.missNum s ms a))<2^w:=by
    by_cases h:a∈U <;> simpa [h,power] using hq
  obtain ⟨m,hm,v,hcov⟩:=PivotCoverageChoose.encoded_update pre tail (decide (a∈U)) w power
    (PivotInteger.missNum s ms a) q (PivotInteger.missNum_le s ms a) hpow hQ
  rw [hp] at hm
  rw [hU,hp] at hcov
  have hO:q+(power-(if decide (a∈U) then 0 else PivotInteger.missNum s ms a))=output:=by
    by_cases h:a∈U <;> simp [h,output]
  rw [hO] at hcov
  let after:=PivotCoverageChoose.owners rawU index (bits w 0) (bits w power) [] [] [] [] [] [] (bits w output)
  have hB:=coverStage mEnd before after (by rfl) (by rfl) (by rfl) (by rfl) m v hcov
  have he:Function.update mEnd resultSlot []=PivotTargetMiss.owners queue [] index words [] [] []:=by
    funext k;cases k with
    | miss b=>cases b with
      | prod b=>cases b with
        | inl b=>cases b <;> rfl
        | inr b=>cases b <;> rfl
      | wire b=>cases b <;> rfl
    | target b=>cases b <;> rfl
    | _=>rfl
  rw [he] at hB
  have hEnd:TM2.step machine (cfg (some .done) v (PivotTargetMiss.owners queue [] index words [] [] []) after)=
    some (cfg none v (PivotTargetMiss.owners queue [] index words [] [] []) after):=rfl
  have hA':Ticks (TM2.step machine) n (cfg (some (.miss (.copy (.read false)))) none mStart init)
    (cfg (some (.cover (.index (.read false)))) none mEnd before):=by
      have H:=congrArg (fun s=> (⟨some (.cover (.index (.read false))),none,s⟩:Cfg)) hBefore
      change cfg (some (.cover (.index (.read false)))) none mEnd init=cfg (some (.cover (.index (.read false)))) none mEnd before at H
      rwa [H] at hA
  refine ⟨_,?_,v,ticks_join (ticks_join hA' hB) (ticks_one hEnd)⟩
  change n≤3*queue.length+4+ms.length*(5*C+5*a.val+21)+3+(flags.length*(2*w+4)+1+(PivotFactorWire.records words flags).length+3+flags.length*(20*w^2+21*w+9)+w+4)+1 at hn
  omega
end SharpSparseBases.Algorithm.Binary.PivotTargetContribution

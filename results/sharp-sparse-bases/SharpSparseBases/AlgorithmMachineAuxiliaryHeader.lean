module
public import SharpSparseBases.AlgorithmMachineHeaderEmit
public import SharpSparseBases.AlgorithmMachineRawWeight
public import SharpSparseBases.AlgorithmMachineAdaptiveAllInput
import Mathlib.Tactic
/-! Sizes-only raw header ingress for the printed auxiliary program.
Actual parser preserves packed incidence, actual RawWeight computes W
from binary N and m, actual seed word and paid header emitter form the
rational header with row 1 and all other axes W/1. No dense table or
alphabet scan occurs. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AuxiliaryHeader
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm
def fractions (h N m:ℕ):Fin h→Fraction:=fun i=>⟨if i.val=0 then 1 else Int.ofNat (auxiliaryWeight h N m),1,by decide⟩
inductive Source (h:ℕ) | old (i:Fin (h+2)) | unit | weight deriving DecidableEq,Repr,Fintype
def fieldSource (h:ℕ) (j:Fin (3*h+2)):Source h:=
  if hj:j.val<h+2 then .old ⟨j.val,hj⟩
  else if j.val<2*h+2 then if j.val=h+2 then .unit else .weight
  else .unit
def words (h w N m:ℕ) (sizes:Fin h→ℕ):Source h→List Bool
  | .old i=>RawSmallPrep.headerFields w N m sizes i
  | .unit=>bits w 1
  | .weight=>bits w (auxiliaryWeight h N m)
theorem field_exact (d w N m:ℕ) (sizes:Fin (d+2)→ℕ):
    (words (d+2) w N m sizes)∘fieldSource (d+2)=
      RawRationalReady.headerFields w N m sizes (fractions (d+2) N m):=by
  funext j
  simp only [Function.comp_apply]
  unfold fieldSource RawRationalReady.headerFields RawRationalReady.h
  by_cases hj:j.val<d+2+2
  · rw [dite_eq_left hj]
    change RawSmallPrep.headerFields w N m sizes ⟨j.val,hj⟩=_
    by_cases h0:j.val=0
    · have he:(⟨j.val,hj⟩:Fin (d+2+2))=0:=Fin.ext h0
      simp [RawSmallPrep.headerFields,h0]
    · by_cases h1:j.val=1
      · have he:(⟨j.val,hj⟩:Fin (d+2+2))=1:=Fin.ext h1
        simp [RawSmallPrep.headerFields,h1]
        have e':(1:Fin (d+2+2))=(0:Fin (d+2+1)).succ:=Fin.ext (by simp)
        rw [e',Fin.cases_succ,Fin.cases_zero]
      · let i:Fin (d+2):=⟨j.val-2,by omega⟩
        have he:(⟨j.val,hj⟩:Fin (d+2+2))=i.succ.succ:=by apply Fin.ext;simp [i];omega
        simp [RawSmallPrep.headerFields,he,h0,h1,hj,i]
  · rw [dite_eq_right hj]
    by_cases hk:j.val<2*(d+2)+2
    · rw [ite_eq_left hk]
      have h0:j.val≠0:=by omega
      have h1:j.val≠1:=by omega
      simp only [h0,h1,ite_false,dite_eq_right hj,dite_eq_left hk,fractions]
      by_cases hq:j.val=d+2+2
      · simp [hq,words]
      · have hsub:j.val-(d+2+2)≠0:=by omega
        simp [hq,hsub,words]
    · have h0:j.val≠0:=by omega
      have h1:j.val≠1:=by omega
      simp [hj,hk,h0,h1,words,fractions]

inductive Bank (h:ℕ) | header (k:RawHeader.Bank (h+2)) | weight (k:RawWeight.Bank)
  | seed (k:InitialMaskField.Bank) | emit (k:HeaderEmit.Bank (Source h))
deriving DecidableEq,Repr,Fintype
inductive Phase (h:ℕ) | header (p:RawHeader.Phase (h+2)) | weight (p:RawWeight.Phase)
  | seed (p:RawSeedWords.Phase) | emit (p:HeaderEmit.Phase (3*h+2)) | done
deriving DecidableEq,Repr
instance (h:ℕ):Inhabited (Phase h):=⟨.done⟩
abbrev Alphabet (h:ℕ) (_:Bank h):Type:=Bool
abbrev Reg:=Option Bool
abbrev Cfg (h:ℕ):=TM2.Cfg (Alphabet h) (Phase h) Reg
abbrev Stmt (h:ℕ):=TM2.Stmt (Alphabet h) (Phase h) Reg
variable {h:ℕ}
def headerLayout (h:ℕ):Layout (RawHeader.Alphabet (h+2)) (Alphabet h):=
  ⟨⟨Bank.header,fun _ _ e=>Bank.header.inj e⟩,fun _=>Equiv.refl Bool⟩
def weightSlot:RawWeight.Bank→Bank h
  | .raw false=>.header (.field (RawGuard.nKey h))
  | .raw true=>.header (.field (RawGuard.mKey h))
  | k=>.weight k
def weightBack:Bank h→RawWeight.Bank
  | .header (.field i)=>.raw (decide (i=RawGuard.mKey h))
  | .weight k=>k
  | _=>.raw false
theorem weight_inv:Function.LeftInverse (weightBack (h:=h)) weightSlot:=by
  intro k;cases k with
  | raw b=>cases b <;> simp [weightSlot,weightBack,RawGuard.nKey_ne_mKey]
  | _=>rfl
def weightLayout (h:ℕ):Layout RawWeight.Alphabet (Alphabet h):=
  ⟨⟨weightSlot,weight_inv.injective⟩,fun _=>Equiv.refl Bool⟩
def seedSlot:InitialMaskField.Bank→Bank h
  | .input=>.header (.field (RawGuard.nKey h))
  | k=>.seed k
def seedLayout (h:ℕ):Layout InitialMaskField.Alphabet (Alphabet h):=
  ⟨⟨seedSlot,by intro a b e;cases a <;> cases b <;> first | rfl | cases e⟩,fun _=>Equiv.refl Bool⟩
def emitSlot:HeaderEmit.Bank (Source h)→Bank h
  | .source (.old i)=>.header (.field i)
  | .source .unit=>.seed .radix
  | .source .weight=>.weight (.aux .word)
  | .out=>.header .stream
  | k=>.emit k
def emitBack:Bank h→HeaderEmit.Bank (Source h)
  | .header (.field i)=>.source (.old i)
  | .seed .radix=>.source .unit
  | .weight (.aux .word)=>.source .weight
  | .header .stream=>.out
  | .emit k=>k
  | _=>.out
theorem emit_inv:Function.LeftInverse (emitBack (h:=h)) emitSlot:=by
  intro k;cases k with
  | source k=>cases k <;> rfl
  | _=>rfl
def emitLayout (h:ℕ):Layout (HeaderEmit.Alphabet (Source h)) (Alphabet h):=
  ⟨⟨emitSlot,emit_inv.injective⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase h→Stmt h
  | .header p=>relocate (headerLayout h) Phase.header (fun _=>.weight (.copy false (.read false))) (RawHeader.machine p)
  | .weight p=>relocate (weightLayout h) Phase.weight (fun _=>.seed (.field (.read true))) (RawWeight.machine h p)
  | .seed p=>relocate (seedLayout h) Phase.seed (fun _=>.emit (HeaderEmit.atCount (3*h+2) (3*h+2))) (RawSeedWords.machine p)
  | .emit p=>relocate (emitLayout h) Phase.emit (fun _=>.done) (HeaderEmit.machine (fieldSource h) p)
  | .done=>.halt
def input (w N m:ℕ) (sizes:Fin h→ℕ) (tail:List Bool):Cfg h:=
  ⟨some (.header (RawHeader.phaseAt (h+2) 0)),none,fun
    | .header k=>(RawHeader.input (RawSmallPrep.headerFields w N m sizes) tail).stk k
    | _=>[]⟩
theorem stack_calls (p:Phase h):stackCalls (machine p)≤2*h+4:=by
  cases p with
  | header p=>rw [machine,relocate_calls];exact (RawHeader.stack_calls p).trans (by omega)
  | weight p=>rw [machine,relocate_calls];exact RawWeight.stack_calls h p
  | seed p=>
    rw [machine,relocate_calls]
    cases p with
    | field p=>rw [RawSeedWords.machine,relocate_calls];exact (InitialMaskField.stack_calls false p).trans (by omega)
    | one=>simp [RawSeedWords.machine,stackCalls]
    | done=>simp [RawSeedWords.machine,stackCalls]
  | emit p=>rw [machine,relocate_calls];exact (HeaderEmit.stack_calls _ p).trans (by omega)
  | done=>simp [machine,stackCalls]
def price (h w:ℕ):ℕ:=(h+2)*(4*w+4)+1+RawWeight.price w h+(2*w+5)+(3*h+2)*(6*w+9)+1+1

theorem encoded {d:ℕ} (w N m:ℕ) (sizes:Fin (d+2)→ℕ) (tail:List Bool)
    (hw:0<w) (hN:2≤N) (hn:N<2^w) (hl:Nat.log 2 N<2^w) (hm:0<m) (hmb:m<2^w)
    (ha:2*AuxiliaryWeightMachine.num (d+2) N<2^w) (hb:AuxiliaryWeightMachine.den (d+2) m<2^w):
    ∃n≤price (d+2) w,∃s,
      Ticks (TM2.step machine) n (input w N m sizes tail) ⟨none,none,s⟩ ∧
      s (.header .stream)=
        RawHeader.wireFrom (RawRationalReady.headerFields w N m sizes (fractions (d+2) N m)) 0++tail:=by
  let h:=d+2
  let fields:=RawSmallPrep.headerFields w N m sizes
  obtain ⟨a,hParse,hP,hF⟩:=halt_to_next (headerLayout h) Phase.header (fun _=>.weight (.copy false (.read false)))
    RawHeader.machine machine (fun _=>rfl) (RawHeader.encoded_header fields tail)
    (b:=input w N m sizes tail)
    ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];rfl⟩
  have hField (i:Fin (h+2)):a (.header (.field i))=fields i:=by
    have H:=congrFun hP (.field i);change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have hTail:a (.header .stream)=tail:=by
    have H:=congrFun hP .stream;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have hNword:a (.header (.field (RawGuard.nKey h)))=bits w N:=(hField _).trans (RawSmallPrep.header_N w N m sizes)
  have hMword:a (.header (.field (RawGuard.mKey h)))=bits w m:=(hField _).trans (RawSmallPrep.header_m w N m sizes)
  have hWeightProj:project (weightLayout h) a=(RawWeight.input w N m).stk:=by
    funext k;change List.map id _=_;rw [List.map_id]
    cases k with
    | raw b=>cases b <;> first | exact hNword | exact hMword
    | _=>exact hF _ (by intro j e;cases e)
  obtain ⟨n,hn,bRaw,hW,hnWord,hmWord,hWword⟩:=RawWeight.encoded h w N m hw hN hn hl hm hmb ha hb
  obtain ⟨b,hWeight,hWP,hWF⟩:=halt_to_next (weightLayout h) Phase.weight (fun _=>.seed (.field (.read true)))
    (RawWeight.machine h) machine (fun _=>rfl) hW
    (b:=⟨some (.weight (.copy false (.read false))),none,a⟩) ⟨rfl,rfl,hWeightProj⟩
  have bwN:b (.header (.field (RawGuard.nKey h)))=bits w N:=by
    have H:=congrFun hWP (.raw false);change List.map id _=_ at H;rw [List.map_id] at H;exact H.trans hnWord
  have bwM:b (.header (.field (RawGuard.mKey h)))=bits w m:=by
    have H:=congrFun hWP (.raw true);change List.map id _=_ at H;rw [List.map_id] at H;exact H.trans hmWord
  have bwW:b (.weight (.aux .word))=bits w (auxiliaryWeight h N m):=by
    have H:=congrFun hWP (.aux .word);change List.map id _=_ at H;rw [List.map_id] at H;exact H.trans hWword
  have bField (i:Fin (h+2)):b (.header (.field i))=fields i:=by
    by_cases h0:i=RawGuard.nKey h
    · subst i;exact bwN.trans (RawSmallPrep.header_N w N m sizes).symm
    by_cases h1:i=RawGuard.mKey h
    · subst i;exact bwM.trans (RawSmallPrep.header_m w N m sizes).symm
    have H:=hWF (.header (.field i)) (by
      intro k e;cases k with
      | raw k=>cases k <;> first | exact h0 (RawHeader.Bank.field.inj (Bank.header.inj e)) | exact h1 (RawHeader.Bank.field.inj (Bank.header.inj e))
      | _=>cases e)
    exact H.trans (hField i)
  have bTail:b (.header .stream)=tail:=(hWF _ (by intro k e;cases k with | raw k=>cases k <;> cases e | _=>cases e)).trans hTail
  have hSeedProj:project (seedLayout h) b=(RawSeedWords.input (bits w N)).stk:=by
    funext k;change List.map id _=_;rw [List.map_id]
    cases k with
    | input=>exact bwN
    | _=>exact (hWF _ (by intro j e;cases j with | raw j=>cases j <;> cases e | _=>cases e)).trans (hF _ (by intro j e;cases e))
  obtain ⟨c,hSeed,hSP,hSF⟩:=halt_to_next (seedLayout h) Phase.seed (fun _=>.emit (HeaderEmit.atCount (3*h+2) (3*h+2)))
    RawSeedWords.machine machine (fun _=>rfl) (RawSeedWords.encoded_binary w N hw)
    (b:=⟨some (.seed (.field (.read true))),none,b⟩) ⟨rfl,rfl,hSeedProj⟩
  have cField (i:Fin (h+2)):c (.header (.field i))=fields i:=by
    by_cases h0:i=RawGuard.nKey h
    · subst i
      have H:=congrFun hSP .input;change List.map id _=_ at H;rw [List.map_id] at H
      exact H.trans (RawSmallPrep.header_N w N m sizes).symm
    · exact (hSF _ (by intro k e;cases k with | input=>exact h0 (RawHeader.Bank.field.inj (Bank.header.inj e)) | _=>cases e)).trans (bField i)
  have cTail:c (.header .stream)=tail:=(hSF _ (by intro k e;cases k <;> cases e)).trans bTail
  have cUnit:c (.seed .radix)=bits w 1:=by
    have H:=congrFun hSP .radix;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  have cWeight:c (.weight (.aux .word))=bits w (auxiliaryWeight h N m):=(hSF _ (by intro k e;cases k <;> cases e)).trans bwW
  have hEmitProj:project (emitLayout h) c=(HeaderEmit.cfg (some (HeaderEmit.atCount (3*h+2) (3*h+2))) none (words h w N m sizes) [] tail).stk:=by
    funext k;change List.map id _=_;rw [List.map_id]
    cases k with
    | source k=>cases k with
      | old i=>exact cField i
      | unit=>exact cUnit
      | weight=>exact cWeight
    | out=>exact cTail
    | _=>
      exact (hSF _ (by intro j e;cases j <;> cases e)).trans
        ((hWF _ (by intro j e;cases j with | raw j=>cases j <;> cases e | _=>cases e)).trans
          (hF _ (by intro j e;cases e)))
  have hlen:∀i,(fields i).length=w:=by
    intro i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp only [fields,RawSmallPrep.headerFields,Fin.cases_zero,bits_length]
    · refine Fin.cases ?_ (fun k=>?_) j <;> simp only [fields,RawSmallPrep.headerFields,Fin.cases_zero,Fin.cases_succ,bits_length]
  have hwF:∀i,(words h w N m sizes (fieldSource h i)).length≤w:=by
    intro i;unfold fieldSource
    split
    · exact (hlen _).le
    · split
      · split <;> simp [words,bits_length]
      · simp [words,bits_length]
  obtain ⟨m',hm',hE⟩:=HeaderEmit.encoded (fieldSource h) (words h w N m sizes) tail w hwF
  obtain ⟨z,hEmit,hEP,_⟩:=halt_to_next (emitLayout h) Phase.emit (fun _=>.done)
    (HeaderEmit.machine (fieldSource h)) machine (fun _=>rfl) hE
    (b:=⟨some (.emit (HeaderEmit.atCount (3*h+2) (3*h+2))),none,c⟩) ⟨rfl,rfl,hEmitProj⟩
  have hStop:Ticks (TM2.step machine) 1 (⟨some .done,none,z⟩:Cfg h) ⟨none,none,z⟩:=ticks_one rfl
  have hParseCost:RawHeader.costFrom fields 0≤(h+2)*(4*w+4):=by
    unfold RawHeader.costFrom RawHeader.pending
    simp only [List.drop_zero,List.map_ofFn]
    change (List.ofFn (fun i:Fin (h+2)=>4*(fields i).length+4)).sum≤_
    rw [show (fun i:Fin (h+2)=>4*(fields i).length+4)=fun _=>4*w+4 from funext (fun i=>by rw [hlen])]
    rw [List.ofFn_const,List.sum_replicate]
    simp
  refine ⟨_,?_,z,ticks_join (ticks_join (ticks_join (ticks_join hParse hWeight) hSeed) hEmit) hStop,?_⟩
  · unfold price RawWeight.price at *
    dsimp [h] at hn hm' hParseCost
    omega
  · have H:=congrFun hEP .out
    change List.map id _=_ at H;rw [List.map_id] at H
    change z (.header .stream)=RawHeader.wireFrom (words h w N m sizes ∘ fieldSource h) 0++tail at H
    rw [field_exact d w N m sizes] at H
    exact H
end SharpSparseBases.Algorithm.Binary.AuxiliaryHeader

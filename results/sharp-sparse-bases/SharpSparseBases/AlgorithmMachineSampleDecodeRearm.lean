module
public import SharpSparseBases.AlgorithmMachineSampleOuterLoop
public import SharpSparseBases.AlgorithmMachineFiniteDrainInventory
import Mathlib.Tactic
/-! Actual post-group parser scratch retirement. The unread parameter
tail is outside the charged drain layout; timing is independent of its
length and of the accumulated output queue. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SampleOuterLoop
open Turing StackLinker CountedStackCompiler ConditionalTM2
variable {d:ℕ} {X Q:Type} [DecidableEq X]
def decoderKeep :SampleAttemptDecode.Bank d→Bool
 | .header .stream=>true | _=>false
abbrev DecoderScratch (d:ℕ):=Fintype.card (FiniteDrain.Scratch (decoderKeep (d:=d)))
noncomputable def decoderScratchSlot (d:ℕ) (X:Type) (i:Fin (DecoderScratch d)):Bank d X:=
  .decode (FiniteDrain.scratchSlots (decoderKeep (d:=d)) i)
theorem decoderScratch_inj (d:ℕ) (X:Type):Function.Injective (decoderScratchSlot d X):=
  fun _ _ e=>FiniteDrain.scratchSlots_inj _ (Bank.decode.inj e)
noncomputable def decoderDrainLayout (d:ℕ) (X:Type):Layout (FiniteDrain.Alphabet (B:=Fin (DecoderScratch d))) (Alphabet d X):=
  ⟨⟨decoderScratchSlot d X,decoderScratch_inj d X⟩,fun _=>Equiv.refl Bool⟩
inductive RearmPhase (d:ℕ) (Q:Type) | run (p:Q) | drain (p:FiniteDrain.Phase (DecoderScratch d)) | done
instance:Inhabited (RearmPhase d Q):=⟨.done⟩
abbrev RearmCfg (d:ℕ) (X Q:Type):=TM2.Cfg (Alphabet d X) (RearmPhase d Q) Reg
noncomputable def rearmMachine (child:Child d X Q):Child d X (RearmPhase d Q)
 | .run p=>relocate (idLayout d X) RearmPhase.run (fun _=>.drain (FiniteDrain.start (DecoderScratch d))) (child p)
 | .drain p=>relocate (decoderDrainLayout d X) RearmPhase.drain (fun _=>.done) (FiniteDrain.machine id p)
 | .done=>.halt
theorem decoder_rearm (child:Child d X Q) (start:Q) (base:Bank d X→List Bool) (queue:X)
    (tail:List Bool) (old new:List Bool) (v:ℕ) (b:Fin d→ℕ) (L n:ℕ)
    (hV:v≤L) (hb:∀i,b i≤L)
    (hRun:Ticks (TM2.step child) n ⟨some start,none,decoded base tail queue old v b⟩
      ⟨none,none,decoded base tail queue new v b⟩):
    ∃t≤n+DecoderScratch d*(L+1)+2,Ticks (TM2.step (rearmMachine child)) t
      (⟨some (.run start),none,decoded base tail queue old v b⟩:RearmCfg d X Q)
      ⟨none,none,state base tail queue new⟩:=by
  obtain ⟨s,hS,hSP,_⟩:=halt_to_next (idLayout d X) RearmPhase.run
    (fun _=>.drain (FiniteDrain.start (DecoderScratch d))) child (rearmMachine child) (fun _=>rfl) hRun
    (b:=⟨some (.run start),none,decoded base tail queue old v b⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];rfl⟩
  have hs:s=decoded base tail queue new v b:=by
    funext k;have H:=congrFun hSP k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  rw [hs] at hS
  let a:=decoded base tail queue new v b
  let words:=fun i:Fin (DecoderScratch d)=>a (decoderScratchSlot d X i)
  have hBound:∀i,(words i).length≤L:=by
    intro i
    let k:=FiniteDrain.scratchSlots (decoderKeep (d:=d)) i
    have hk:decoderKeep k=false:=(FiniteDrain.scratchSlots_exact (decoderKeep (d:=d)) k).mp ⟨i,rfl⟩
    change (a (.decode k)).length≤L
    change decoderKeep k=false at hk
    generalize hk0 : k = k' at hk ⊢
    cases k' with
    | level=>simpa [a,decoded,SampleAttemptDecode.owners] using hV
    | header k=>cases k with
      | stream=>simp [decoderKeep] at hk
      | field j=>
        refine Fin.cases ?_ (fun j=>?_) j
        · simp [a,decoded,SampleAttemptDecode.owners,RawHeader.owners,SampleAttemptDecode.finalFields]
        · simpa [a,decoded,SampleAttemptDecode.owners,RawHeader.owners,SampleAttemptDecode.finalFields] using hb j
      | _=>simp [a,decoded,SampleAttemptDecode.owners,RawHeader.owners]
  obtain ⟨m,hm,z,hRun,hH,hReg,hClear,hKeep⟩:=FiniteDrain.encoded_frame
    (id:Fin (DecoderScratch d)→Fin (DecoderScratch d)) Function.injective_id words none L hBound
  have hz:z=(⟨none,none,fun _=>[]⟩:FiniteDrain.Cfg (Fin (DecoderScratch d)) (DecoderScratch d)):=by
    rcases z with ⟨q,u,w⟩
    change q=none at hH
    change u=none at hReg
    subst q;subst u
    have hw:w=fun _=>[]:=funext hClear
    subst w;rfl
  rw [hz] at hRun
  obtain ⟨out,hOut,hOP,hOF⟩:=halt_to_next (decoderDrainLayout d X) RearmPhase.drain (fun _=>.done)
    (FiniteDrain.machine id) (rearmMachine child) (fun _=>rfl) hRun
    (b:=⟨some (.drain (FiniteDrain.start (DecoderScratch d))),none,a⟩) ⟨rfl,rfl,by
      funext k;change List.map id _=_;rw [List.map_id];rfl⟩
  have hEq:out=state base tail queue new:=by
    funext k
    cases k with
    | decode k=>
      by_cases hk:decoderKeep k=true
      · have hk':k=.header .stream:=by cases k with
          | header k=>cases k <;> simp_all [decoderKeep]
          | _=>simp [decoderKeep] at hk
        subst k
        exact hOF _ (by
          intro j e
          have H:decoderKeep (FiniteDrain.scratchSlots (decoderKeep (d:=d)) j)=false:=
            (FiniteDrain.scratchSlots_exact (decoderKeep (d:=d)) _).mp ⟨j,rfl⟩
          have E:=Bank.decode.inj e
          change _ = FiniteDrain.scratchSlots (decoderKeep (d:=d)) j at E
          rw [←E] at H
          simp [decoderKeep] at H)
      · have hF:decoderKeep k=false:=by cases H:decoderKeep k <;> simp_all
        obtain ⟨i,rfl⟩:=(FiniteDrain.scratchSlots_exact (decoderKeep (d:=d)) k).mpr hF
        have H:=congrFun hOP i
        change List.map id _=_ at H;rw [List.map_id] at H
        change out (.decode (FiniteDrain.scratchSlots (decoderKeep (d:=d)) i))=[] at H
        rw [H]
        generalize E : FiniteDrain.scratchSlots (decoderKeep (d:=d)) i = k at hF ⊢
        cases k with
        | level=>rfl
        | header b=>cases b with
          | stream=>simp [decoderKeep] at hF
          | _=>rfl
    | _=>exact hOF _ (by intro j e;cases e)
  rw [hEq] at hOut
  have hStop:Ticks (TM2.step (rearmMachine child)) 1 (⟨some .done,none,state base tail queue new⟩:RearmCfg d X Q)
    ⟨none,none,state base tail queue new⟩:=ticks_one rfl
  exact ⟨n+m+1,by omega,ticks_join (ticks_join hS hOut) hStop⟩
end SharpSparseBases.Algorithm.Binary.SampleOuterLoop

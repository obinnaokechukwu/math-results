module
public import SharpSparseBases.AlgorithmMachineDescriptorInitialKKernel
public import SharpSparseBases.AlgorithmMachineOnesWireSource
import Mathlib.Tactic

/-! The actual initial descriptor generator, physical all-one
denominator emitter, and original cleared-score signed magnitude
program are linked by two shared output/input owners. No job wire
or denominator table is precomputed in this composition. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorInitialScoreLink
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
abbrev GBank:=DescriptorFamilyLayout.Bank
def stream:ScoreMagnitude.Bank:=.score RawScoreLoop.stream
def den:ScoreMagnitude.Bank:=.score (.inl RawScoreLoop.denominatorBank)
def wire:GBank:=.base DescriptorFamilies.wireBank
inductive Bank | gen (b:GBank) | score (b:{b:ScoreMagnitude.Bank // b≠stream}) | one (b:{b:OnesWire.Bank // b≠.out}) deriving DecidableEq
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | gen (p:DescriptorFamilies.Phase) | den (p:OnesWire.Phase) | score (p:ScoreMagnitude.Phase) | done deriving DecidableEq
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def genLayout:Layout DescriptorFamilyLayout.Alphabet Alphabet:=⟨⟨Bank.gen,fun _ _ h=>Bank.gen.inj h⟩,fun _=>Equiv.refl Bool⟩
def scoreSlot (b:ScoreMagnitude.Bank):Bank:=if h:b=stream then .gen wire else .score ⟨b,h⟩
theorem scoreSlot_inj:Function.Injective scoreSlot:=by
  intro a b h
  by_cases ha:a=stream <;> by_cases hb:b=stream
  · exact ha.trans hb.symm
  · simp [scoreSlot,ha,hb] at h
  · simp [scoreSlot,ha,hb] at h
  · simpa [scoreSlot,ha,hb] using h
def scoreLayout:Layout ScoreMagnitude.Alphabet Alphabet:=⟨⟨scoreSlot,scoreSlot_inj⟩,fun _=>Equiv.refl Bool⟩
def oneSlot (b:OnesWire.Bank):Bank:=if h:b=.out then scoreSlot den else .one ⟨b,h⟩
theorem oneSlot_inj:Function.Injective oneSlot:=by
  intro a b h
  by_cases ha:a=.out <;> by_cases hb:b=.out
  · exact ha.trans hb.symm
  · simp [oneSlot,ha,hb,scoreSlot,den,stream,RawScoreLoop.stream,RawScoreLoop.denominatorBank] at h
  · simp [oneSlot,ha,hb,scoreSlot,den,stream,RawScoreLoop.stream,RawScoreLoop.denominatorBank] at h
  · simpa [oneSlot,ha,hb] using h
def oneLayout:Layout OnesWire.Alphabet Alphabet:=⟨⟨oneSlot,oneSlot_inj⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine (gen:DescriptorFamilies.Phase→DescriptorFamilies.Stmt):Phase→Stmt
 | .gen p=>relocate genLayout Phase.gen (fun _=>.den .init) (gen p)
 | .den p=>relocate oneLayout Phase.den (fun _=>.score (.score .next)) (OnesWire.machine p)
 | .score p=>relocate scoreLayout Phase.score (fun _=>.done) (ScoreMagnitude.machine p)
 | .done=>.halt
def owners (g:GBank→List Bool) (s:ScoreMagnitude.Bank→List Bool) (o:OnesWire.Bank→List Bool):Bank→List Bool
 | .gen b=>g b | .score b=>s b.val | .one b=>o b.val
def cfg (p:Option Phase) (r:Register) (g:GBank→List Bool) (s:ScoreMagnitude.Bank→List Bool) (o:OnesWire.Bank→List Bool):Cfg:=
 ⟨p,r,owners g s o⟩
def scoreStart (V:ℕ):ScoreMagnitude.Bank→List Bool:=
  Function.update (ScoreMagnitude.input V [] []).stk den [false]
theorem scoreStart_view (g:GBank→List Bool) (s:ScoreMagnitude.Bank→List Bool) (o:OnesWire.Bank→List Bool)
    (hwire:g wire=s stream):project scoreLayout (owners g s o)=s:=by
  funext b
  change ((owners g s o (scoreSlot b)).map id)=s b
  rw [List.map_id]
  by_cases h:b=stream
  · subst b;rw [show scoreSlot stream=.gen wire by unfold scoreSlot;rw [dite_eq_left rfl]];exact hwire
  · simp [scoreSlot,h,owners]
theorem one_view (g:GBank→List Bool) (s:ScoreMagnitude.Bank→List Bool) (o:OnesWire.Bank→List Bool)
    (hden:s den=o .out):project oneLayout (owners g s o)=o:=by
  funext b
  change ((owners g s o (oneSlot b)).map id)=o b
  rw [List.map_id]
  cases b <;> first | rfl | exact hden
theorem gen_run (gen:DescriptorFamilies.Phase→DescriptorFamilies.Stmt) (p:DescriptorFamilies.Phase)
    (a z:GBank→List Bool) (s:ScoreMagnitude.Bank→List Bool) (o:OnesWire.Bank→List Bool) (n:ℕ)
    (h:Ticks (TM2.step gen) n (DescriptorFamilies.cfg (some p) a) (DescriptorFamilies.cfg none z)):
    Ticks (TM2.step (machine gen)) n (cfg (some (.gen p)) none a s o) (cfg (some (.den .init)) none z s o):=by
  have hr:Related genLayout Phase.gen (fun _=>.den .init) (DescriptorFamilies.cfg (some p) a) (cfg (some (.gen p)) none a s o):=by
    refine ⟨rfl,rfl,?_⟩;funext b;change (a b).map id=a b;simp
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next genLayout Phase.gen (fun _=>.den .init) gen (machine gen) (fun _=>rfl) h hr
  have he:t=owners z s o:=by
    funext b;cases b with
    | gen b=>have e:=congrFun hp b;change (t (.gen b)).map id=z b at e;simpa [owners] using e
    | score b=>apply hf;intro q;change Bank.score b≠Bank.gen q;simp
    | one b=>apply hf;intro q;change Bank.one b≠Bank.gen q;simp
  rw [he] at ht;exact ht
theorem den_run (gen:DescriptorFamilies.Phase→DescriptorFamilies.Stmt) (g:GBank→List Bool) (s:ScoreMagnitude.Bank→List Bool) (V n:ℕ)
    (hV:0<V) (hden:s den=[false]):
    Ticks (TM2.step (machine gen)) (2*V+2+n*(2*(OnesWire.oneRecord V).length+4)+2)
      (cfg (some (.den .init)) none g s (OnesWire.input V n).stk)
      (cfg (some (.score (.score .next))) none g (Function.update s den (OnesWire.wire V n)) (OnesWire.output V n).stk):=by
  have hr:Related oneLayout Phase.den (fun _=>.score (.score .next)) (OnesWire.input V n)
      (cfg (some (.den .init)) none g s (OnesWire.input V n).stk):=by
    exact ⟨rfl,rfl,one_view _ _ _ hden⟩
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next oneLayout Phase.den (fun _=>.score (.score .next))
    OnesWire.machine (machine gen) (fun _=>rfl) (OnesWire.encoded V n hV) hr
  have he:t=owners g (Function.update s den (OnesWire.wire V n)) (OnesWire.output V n).stk:=by
    funext b
    cases b with
    | gen b=>apply hf;intro q;cases q <;> simp [oneLayout,oneSlot,scoreSlot,den,stream,RawScoreLoop.stream,RawScoreLoop.denominatorBank]
    | one b=>
      have e:=congrFun hp b.val;change (t (oneSlot b.val)).map id=_ at e;rw [List.map_id] at e
      rw [show oneSlot b.val=.one b by unfold oneSlot;rw [dite_eq_right b.property]] at e
      exact e
    | score b=>
      by_cases hb:b.val=den
      · have e:=congrFun hp OnesWire.Bank.out
        change (t (scoreSlot den)).map id=OnesWire.wire V n at e
        rw [List.map_id,show scoreSlot den=.score b by unfold scoreSlot;rw [dite_eq_right (by decide : den≠stream)];exact congrArg Bank.score (Subtype.ext hb.symm)] at e
        simpa [owners,hb] using e
      · rw [show owners g (Function.update s den (OnesWire.wire V n)) (OnesWire.output V n).stk (.score b)=s b.val by simp [owners,Function.update_of_ne hb]]
        apply hf;intro q;cases q <;> simp [oneLayout,oneSlot,scoreSlot,den,stream,RawScoreLoop.stream,RawScoreLoop.denominatorBank] at hb ⊢
        intro h;exact hb (congrArg Subtype.val (Bank.score.inj h))
  rw [he] at ht;exact ht

theorem score_run (gen:DescriptorFamilies.Phase→DescriptorFamilies.Stmt) (g:GBank→List Bool) (o:OnesWire.Bank→List Bool)
    (V:ℕ) (ds:List ℕ) (jobs:List RawScoreLoop.Job) (p q n:ℕ)
    (hw:g wire=(ScoreMagnitude.input V ds jobs).stk stream)
    (h:Ticks (TM2.step ScoreMagnitude.machine) n (ScoreMagnitude.input V ds jobs) (ScoreMagnitude.output V p q ds)):
    Ticks (TM2.step (machine gen)) (n+1)
      (cfg (some (.score (.score .next))) none g (ScoreMagnitude.input V ds jobs).stk o)
      (cfg none (some (decide (q≤p))) (Function.update g wire []) (ScoreMagnitude.output V p q ds).stk o):=by
  have hr:Related scoreLayout Phase.score (fun _=>.done) (ScoreMagnitude.input V ds jobs)
    (cfg (some (.score (.score .next))) none g (ScoreMagnitude.input V ds jobs).stk o):=
    ⟨rfl,rfl,scoreStart_view _ _ _ hw⟩
  obtain ⟨t,ht,hp,hf⟩:=halt_to_next scoreLayout Phase.score (fun _=>.done)
    ScoreMagnitude.machine (machine gen) (fun _=>rfl) h hr
  have he:t=owners (Function.update g wire []) (ScoreMagnitude.output V p q ds).stk o:=by
    funext b;cases b with
    | score b=>
      have e:=congrFun hp b.val;change (t (scoreSlot b.val)).map id=_ at e
      rw [List.map_id,show scoreSlot b.val=.score b by unfold scoreSlot;rw [dite_eq_right b.property]] at e
      exact e
    | one b=>apply hf;intro r;by_cases hr:r=stream <;> simp [scoreLayout,scoreSlot,hr]
    | gen b=>
      by_cases hb:b=wire
      · subst b;have e:=congrFun hp stream;change (t (.gen wire)).map id=[] at e
        simpa [owners] using e
      · rw [show owners (Function.update g wire []) (ScoreMagnitude.output V p q ds).stk o (.gen b)=g b by simp [owners,Function.update_of_ne hb]]
        apply hf;intro r;by_cases hr:r=stream <;> simp [scoreLayout,scoreSlot,hr,hb]
  rw [he] at ht
  have hh:TM2.step (machine gen)
      (cfg (some .done) (some (decide (q≤p))) (Function.update g wire []) (ScoreMagnitude.output V p q ds).stk o)=
      some (cfg none (some (decide (q≤p))) (Function.update g wire []) (ScoreMagnitude.output V p q ds).stk o):=rfl
  exact ticks_join ht (ticks_one hh)

theorem score_ready (V:ℕ) (hV:0<V) (n:ℕ) (jobs:List RawScoreLoop.Job):
    ∀ b,b≠stream→Function.update (scoreStart V) den (OnesWire.wire V n) b=(ScoreMagnitude.input V (List.replicate n 1) jobs).stk b:=by
  intro b hb
  have he:OnesWire.wire V n=MultiplierProduct.wire V (List.replicate n 1):=OnesWire.wire_source V n hV
  rw [he]
  cases b with
  | mag b=>rfl
  | score b=>
    cases b with
    | inl b=>
      by_cases he:b=RawScoreLoop.denominatorBank
      · subst b;rfl
      · simp [scoreStart,den,Function.update_of_ne,ScoreMagnitude.input,ScoreMagnitude.owners,RawScoreLoop.input,RawScoreLoop.cfg,RawScoreLoop.owners,he]
    | inr b=>cases b with
      | inl s=>cases s <;> rfl
      | inr s=>cases s with
        | false=>exact (hb rfl).elim
        | true=>rfl

theorem encoded_from_gen (gen:DescriptorFamilies.Phase→DescriptorFamilies.Stmt) (p:DescriptorFamilies.Phase)
    (a z:GBank→List Bool) (V count ng ns pos neg:ℕ) (jobs:List RawScoreLoop.Job) (hV:0<V)
    (hg:Ticks (TM2.step gen) ng (DescriptorFamilies.cfg (some p) a) (DescriptorFamilies.cfg none z))
    (hw:z wire=jobs.flatMap RawScoreLoop.Job.wire++[false])
    (hs:Ticks (TM2.step ScoreMagnitude.machine) ns (ScoreMagnitude.input V (List.replicate count 1) jobs)
      (ScoreMagnitude.output V pos neg (List.replicate count 1))):
    Ticks (TM2.step (machine gen)) (ng+(2*V+2+count*(2*(OnesWire.oneRecord V).length+4)+2)+(ns+1))
      (cfg (some (.gen p)) none a (scoreStart V) (OnesWire.input V count).stk)
      (cfg none (some (decide (neg≤pos))) (Function.update z wire []) (ScoreMagnitude.output V pos neg (List.replicate count 1)).stk (OnesWire.output V count).stk):=by
  have h0:=gen_run gen p a z (scoreStart V) (OnesWire.input V count).stk ng hg
  have h1:=den_run gen z (scoreStart V) V count hV (by simp [scoreStart])
  have he:owners z (Function.update (scoreStart V) den (OnesWire.wire V count)) (OnesWire.output V count).stk=
      owners z (ScoreMagnitude.input V (List.replicate count 1) jobs).stk (OnesWire.output V count).stk:=by
    funext b;cases b with
    | gen b=>rfl
    | one b=>rfl
    | score b=>exact score_ready V hV count jobs b.val b.property
  have h1':cfg (some (.score (.score .next))) none z
    (Function.update (scoreStart V) den (OnesWire.wire V count)) (OnesWire.output V count).stk=
      cfg (some (.score (.score .next))) none z (ScoreMagnitude.input V (List.replicate count 1) jobs).stk (OnesWire.output V count).stk:=by unfold cfg;rw [he]
  rw [h1'] at h1
  have hw':z wire=(ScoreMagnitude.input V (List.replicate count 1) jobs).stk stream:=hw
  have h2:=score_run gen z (OnesWire.output V count).stk V (List.replicate count 1) jobs pos neg ns hw' hs
  exact ticks_join (ticks_join h0 h1) h2
end SharpSparseBases.Algorithm.Binary.DescriptorInitialScoreLink

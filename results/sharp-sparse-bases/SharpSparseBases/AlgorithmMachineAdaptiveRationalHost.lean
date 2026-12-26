module
public import SharpSparseBases.AlgorithmMachineAdaptiveGeometryLoop
public import SharpSparseBases.AlgorithmMachineRawRationalRoundWidthFull
public import SharpSparseBases.AlgorithmMachineRoundRawHandoff
import Mathlib.Tactic
/-! Original raw rational physical host, with one reserved residual
scan scratch bank and a disjoint finite candidate-generator scratch
inventory. Raw startup, adaptive scheduler and final halt are actual
linked TM2 transitions. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
abbrev Bank (d:ℕ) (X:Type):=RawRationalGlobal.Bank d ⊕ (DynamicLoop.Bank ⊕ X)
abbrev Alphabet (d:ℕ) (X:Type) (_:Bank d X):Type:=Bool
inductive Phase (d:ℕ) (G:Type) | raw (q:RawRationalGlobal.Phase d) |
  loop (q:AdaptiveScheduler.Phase G) | done | large
deriving DecidableEq,Repr
instance (d:ℕ) (G:Type):Inhabited (Phase d G):=⟨.done⟩
abbrev Register:=Option Bool
abbrev Cfg (d:ℕ) (X G:Type):=TM2.Cfg (Alphabet d X) (Phase d G) Register
abbrev Stmt (d:ℕ) (X G:Type):=TM2.Stmt (Alphabet d X) (Phase d G) Register
variable {d:ℕ} {X G:Type}
def roundSlot:DynamicLoop.Bank→Bank d X:=fun k=>match RoundRawHandoff.slot (d:=d) k with
  | .inl a=>.inl a | .inr b=>.inr (.inl b)
def roundBack:Bank d X→RoundRawHandoff.Bank d
  | .inl k=>.inl k | .inr (.inl k)=>.inr k | _=>.inr .queue
theorem roundSlot_inj:Function.Injective (roundSlot (d:=d) (X:=X)):=by
  intro a b h
  apply RoundRawHandoff.slot_inverse.injective
  have H:=congrArg roundBack h
  change roundBack (roundSlot a)=roundBack (roundSlot b) at H
  have e (k:DynamicLoop.Bank):roundBack (roundSlot (X:=X) k)=RoundRawHandoff.slot (d:=d) k:=by
    unfold roundSlot
    split <;> rename_i a h <;> rw [h] <;> rfl
  rw [e,e] at H
  exact H
def roundLayout (d:ℕ) (X:Type):Layout RoundFeedbackKernel.Alphabet (Alphabet d X):=
  ⟨⟨roundSlot,roundSlot_inj⟩,fun _=>Equiv.refl Bool⟩
def residualSlot (side:Bool) (save:X):ResidualCheck.Bank→Bank d X
  | .word=>roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank))
  | .saved=>.inr (.inr save)
theorem residual_distinct (k:DynamicLoop.Bank) (save:X):roundSlot (d:=d) k≠.inr (.inr save):=by
  unfold roundSlot;split <;> intro h <;> cases h
def checkLayout (d:ℕ) (side:Bool) (save:X):Layout ResidualCheck.Alphabet (Alphabet d X):=
  ⟨⟨residualSlot side save,by
    intro a b e
    cases a <;> cases b <;> first | rfl | exact (residual_distinct _ _ e).elim | exact (residual_distinct _ _ e.symm).elim⟩,
    fun _=>Equiv.refl Bool⟩
def rawLayout (d:ℕ) (X:Type):Layout (RawRationalGlobal.Alphabet d) (Alphabet d X):=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def afterRaw (v:Register):Phase d G:=if v.getD false then .large else .loop (.check false (.scan false))
variable [DecidableEq X]
def scheduler (save:X) (gen:Bool→G→TM2.Stmt (Alphabet d X) G Register) (start:Bool→G):AdaptiveScheduler.Phase G→AdaptiveScheduler.Stmt (Bank d X) G:=
  AdaptiveScheduler.machine (fun side=>checkLayout d side save) (roundLayout d X) gen start
def machine (save:X) (gen:Bool→G→TM2.Stmt (Alphabet d X) G Register) (start:Bool→G):Phase d G→Stmt d X G
  | .raw q=>relocate (rawLayout d X) Phase.raw afterRaw (RawRationalGlobal.machine q)
  | .loop q=>relocate AdaptiveScheduler.idLayout Phase.loop (fun _=>.done) (scheduler save gen start q)
  | .done | .large=>.halt
def rawOwners (s:RawRationalGlobal.Bank d→List Bool):Bank d X→List Bool:=Sum.elim s (fun _=>[])
def cfg (p:Option (Phase d G)) (v:Register) (s:Bank d X→List Bool):Cfg d X G:=⟨p,v,s⟩
theorem raw_lift (save:X) (gen:Bool→G→TM2.Stmt (Alphabet d X) G Register) (start:Bool→G)
    (a b:RawRationalGlobal.Cfg d) (n:ℕ) (q:RawRationalGlobal.Phase d)
    (ha:a.l=some q) (hv:a.var=none) (hb:b.l=none)
    (h:Ticks (TM2.step RawRationalGlobal.machine) n a b):
    Ticks (TM2.step (machine save gen start)) n (cfg (some (.raw q)) none (rawOwners a.stk))
      (cfg (some (afterRaw b.var)) b.var (rawOwners b.stk)):=by
  obtain ⟨t,ht,hp,hframe⟩:=relocate_run (rawLayout d X) Phase.raw afterRaw RawRationalGlobal.machine
    (machine save gen start) (fun _=>rfl) h
    (b:=cfg (some (.raw q)) none (rawOwners a.stk))
    (by refine ⟨?_,hv.symm,?_⟩
        · simp [cfg,Label,ha]
        · funext k;change List.map id _=_;rw [List.map_id];rfl)
  have he:t=cfg (some (afterRaw b.var)) b.var (rawOwners b.stk):=by
    obtain ⟨hl,hreg,hP⟩:=hp
    have hStacks:t.stk=rawOwners b.stk:=by
      funext k;cases k with
      | inl k=>have H:=congrFun hP k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
      | inr k=>exact hframe _ (by intro j e;cases e)
    cases t
    simp [cfg,Label,hb] at hl hreg hStacks ⊢
    exact ⟨hl,hreg,hStacks⟩
  rw [he] at ht
  exact ht
theorem loop_lift (save:X) (gen:Bool→G→TM2.Stmt (Alphabet d X) G Register) (start:Bool→G)
    (side:Bool) (a b:Bank d X→List Bool) (n:ℕ)
    (h:Ticks (TM2.step (scheduler save gen start)) n ⟨some (.check side (.scan false)),none,a⟩ ⟨none,none,b⟩):
    Ticks (TM2.step (machine save gen start)) (n+1) (cfg (some (.loop (.check side (.scan false)))) none a)
      (cfg none none b):=by
  obtain ⟨t,ht,hp,_⟩:=halt_to_next AdaptiveScheduler.idLayout Phase.loop (fun _=>.done)
    (scheduler save gen start) (machine save gen start) (fun _=>rfl) h
    (b:=cfg (some (.loop (.check side (.scan false)))) none a)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have he:t=b:=by funext k;have H:=congrFun hp k;change List.map id _=_ at H;rw [List.map_id] at H;exact H
  rw [he] at ht
  exact ticks_join ht (ticks_one rfl)
omit [DecidableEq X] in
theorem initial_clean_project (s:RawRationalGlobal.Bank d→List Bool) (current:List Bool) (static:TrialEvaluate.Field→List Bool)
    (hcurrent:s (RoundRawHandoff.maskKey d)=current)
    (hstatic:∀f,s (RawRationalGlobal.trialSlot true f)=static f):
    project (roundLayout d X) (rawOwners s)=DynamicLoop.owners false (DynamicRound.base current [] [] static) []:=by
  funext k;change List.map id _=_;rw [List.map_id]
  cases k with
  | inner k=>cases k with
    | current=>exact hcurrent
    | list k=>cases k with
      | child k=>cases k with
        | static f=>exact hstatic f
        | build k=>cases k <;> rfl
        | _=>rfl
      | _=>rfl
    | _=>rfl
  | _=>rfl
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost

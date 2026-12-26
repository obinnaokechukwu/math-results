module
public import SharpSparseBases.AlgorithmMachineWeightedGroupLiteral
public import SharpSparseBases.AlgorithmMachineMappedRouteCopy
import Mathlib.Tactic
/-! Protected raw parameter owners for a single weighted group. Only
source words enter; every group copy and unary normalization is paid. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.WeightedGroupProvision
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
noncomputable section
inductive Source (d:ℕ)
 | axis (i:Fin (d+2)) | count (i:Fin d) | B | RT | zero | one | dense | incidence | C | quota | residual | mult
 deriving DecidableEq,Fintype
inductive Dest (d:ℕ)
 | axis (i:Fin (d+2)) | count (i:Fin d) | B | RT | zero | one | dense | incidence | C | quota | thresholdC | residual | mult
 deriving DecidableEq,Fintype
inductive Bank (d a:ℕ)
 | source (s:Source d) | group (b:WeightedGroup.Bank d a) | work
 deriving DecidableEq,Fintype
abbrev Alphabet {d a:ℕ} (_:Bank d a):=Bool
abbrev S (d:ℕ):=Fintype.card (Source d)
abbrev D (d:ℕ):=Fintype.card (Dest d)
def srcIndex (d:ℕ):Fin (S d)≃Source d:=(Fintype.equivFin _).symm
def destIndex (d:ℕ):Fin (D d)≃Dest d:=(Fintype.equivFin _).symm
theorem dest_pos (d:ℕ):0<D d:=Fintype.card_pos_iff.mpr ⟨Dest.B⟩
def sourceOf {d:ℕ}:Dest d→Source d
 | .axis i=>.axis i | .count i=>.count i | .B=>.B | .RT=>.RT | .zero=>.zero | .one=>.one
 | .dense=>.dense | .incidence=>.incidence | .C=>.C | .quota=>.quota | .thresholdC=>.C
 | .residual=>.residual | .mult=>.mult
def symbolMap {d:ℕ}:Dest d→Bool→Bool
 | .count _ | .C | .quota | .thresholdC=>fun _=>false
 | _=>id
def route (d:ℕ) (i:Fin (D d)):Fin (S d):=(srcIndex d).symm (sourceOf (destIndex d i))
def maps (d:ℕ) (i:Fin (D d)):Bool→Bool:=symbolMap (destIndex d i)
def destSlot {d a:ℕ}:Dest d→WeightedGroup.Bank d a
 | .axis i=>WeightedGroup.sizeOwner i
 | .count i=>.grid (.inl (.inl (GridPrep.count i)))
 | .B=>.grid (.inl (.inl (GridPrep.sh .B)))
 | .RT=>.grid (.inl (.inl (GridPrep.sh .RT)))
 | .zero=>.grid (.inl (.inl (GridPrep.sh .zero)))
 | .one=>.grid (.inl (.inl (GridPrep.sh .one)))
 | .dense=>.grid (.inl GridChosenProvision.dense)
 | .incidence=>.grid (.inr (.prep .incidence))
 | .C=>WeightedGroup.countC
 | .quota=>.grid (.inr (.prep .quota))
 | .thresholdC=>.threshold (.cycle (.inl (.source 1)))
 | .residual=>.threshold (.triples .lRem)
 | .mult=>.threshold (.triples .mult)
theorem dest_inj {d a:ℕ}:Function.Injective (destSlot (d:=d) (a:=a)):=by
  intro x y h
  cases x <;> cases y <;>
    simp_all [destSlot,WeightedGroup.sizeOwner,WeightedGroup.countC,GridChosenProvision.radial,GridChosenProvision.dense,GridPrep.count,GridPrep.sh]
def copySlot {d a:ℕ}:LocalRouteCopy.Bank (S d) (D d)→Bank d a
 | .source i=>.source (srcIndex d i)
 | .dest i=>.group (destSlot (destIndex d i))
 | .work=>.work
theorem copy_inj {d a:ℕ}:Function.Injective (copySlot (d:=d) (a:=a)):=by
  intro x y h
  cases x <;> cases y <;> simp_all [copySlot]
  exact (destIndex d).injective (dest_inj h)
def copyLayout (d a:ℕ):Layout (LocalRouteCopy.Alphabet (S:=S d) (D:=D d)) (Alphabet (d:=d) (a:=a)):=
  ⟨⟨copySlot,copy_inj⟩,fun _=>Equiv.refl Bool⟩
def groupLayout (d a:ℕ):Layout (WeightedGroup.Alphabet (d:=d) (a:=a)) (Alphabet (d:=d) (a:=a)):=
  ⟨⟨Bank.group,fun _ _ h=>Bank.group.inj h⟩,fun _=>Equiv.refl Bool⟩
def queue {d a:ℕ}:WeightedGroup.Bank d a:=.threshold .out
def parked {d a:ℕ} (out:List Bool):WeightedGroup.Bank d a→List Bool:=fun b=>if b=queue then out else []
def owners {d a:ℕ} (src:Source d→List Bool) (s:WeightedGroup.Bank d a→List Bool):Bank d a→List Bool
 | .source k=>src k | .group k=>s k | .work=>[]
def copied {d a:ℕ} (src:Source d→List Bool) (s:WeightedGroup.Bank d a→List Bool):WeightedGroup.Bank d a→List Bool:=
  fun j=>if h:∃k,j=destSlot k then
    let k:=Classical.choose h
    (src (sourceOf k)).map (symbolMap k)
  else s j
theorem copied_at {d a:ℕ} (src:Source d→List Bool) (s:WeightedGroup.Bank d a→List Bool) (j:Dest d):
    copied src s (destSlot j)=(src (sourceOf j)).map (symbolMap j):=by
  unfold copied
  have h:∃k,destSlot (a:=a) j=destSlot k:=⟨j,rfl⟩
  rw [dite_eq_left h]
  have he:=dest_inj (Classical.choose_spec h)
  rw [←he]
theorem copied_other {d a:ℕ} (src:Source d→List Bool) (s:WeightedGroup.Bank d a→List Bool) (j:WeightedGroup.Bank d a)
    (h:∀k,j≠destSlot k):copied src s j=s j:=by
  unfold copied
  rw [dite_eq_right (fun h' => let ⟨k,hk⟩:=h';h k hk)]
theorem dest_ne_queue {d a:ℕ} (j:Dest d):destSlot (a:=a) j≠queue:=by
  cases j <;> simp [destSlot,queue,WeightedGroup.sizeOwner,WeightedGroup.countC]
def seedL {d a:ℕ}:WeightedGroup.Bank d a:=.threshold (.triples (.value .l))
def seedK {d a:ℕ}:WeightedGroup.Bank d a:=.threshold (.triples (.value .k))
def seedT {d a:ℕ}:WeightedGroup.Bank d a:=.threshold (.triples (.value .t))
def seedTrips {d a:ℕ}:WeightedGroup.Bank d a:=.threshold (.triples .out)
def seedCycle {d a:ℕ}:WeightedGroup.Bank d a:=.threshold (.cycle WeightedThresholdMaster.queueOwner)
def seeded {d a:ℕ} (s:WeightedGroup.Bank d a→List Bool):WeightedGroup.Bank d a→List Bool:=
  Function.update (Function.update (Function.update (Function.update (Function.update s seedL [true]) seedK [true,true]) seedT [true]) seedTrips [false]) seedCycle [false]
def keep {d a:ℕ} (j:WeightedGroup.Bank d a):Bool:=decide (j=queue)
abbrev K (d a:ℕ):=Fintype.card (FiniteDrain.Scratch (@keep d a))
inductive Phase (d a:ℕ)
 | copy (p:LocalRouteCopy.Phase (D d))
 | seed
 | run (p:WeightedGroup.Phase d a)
 | clear (p:FiniteDrain.Phase (K d a))
 | done
abbrev Cfg d a:=TM2.Cfg (Alphabet (d:=d) (a:=a)) (Phase d a) (Option Bool)
abbrev Stmt d a:=TM2.Stmt (Alphabet (d:=d) (a:=a)) (Phase d a) (Option Bool)
def initialPhase (d a:ℕ):Phase d a:=.copy (LocalRouteCopy.firstPhase (D d))
def start (d a:ℕ):WeightedGroup.Phase d a:=.grid (.choose (GridPrep.startPhase d a))
def machine (d a:ℕ) (ha:0<a):Phase d a→Stmt d a
 | .copy p=>relocate (copyLayout d a) .copy (fun _=>.seed) (MappedRouteCopy.machine (route d) (maps d) p)
 | .seed=>.push (.group seedL) (fun _=>true) (.push (.group seedK) (fun _=>true)
     (.push (.group seedK) (fun _=>true) (.push (.group seedT) (fun _=>true)
     (.push (.group seedTrips) (fun _=>false) (.push (.group seedCycle) (fun _=>false) (.goto fun _=>.run (start d a)))))))
 | .run p=>relocate (groupLayout d a) .run (fun _=>.clear (FiniteDrain.start (K d a))) (WeightedGroup.machine d a ha p)
 | .clear p=>relocate (groupLayout d a) .clear (fun _=>.done) (FiniteDrain.machine (FiniteDrain.scratchSlots (@keep d a)) p)
 | .done=>.halt
def input {d a:ℕ} (src:Source d→List Bool) (out:List Bool):Cfg d a:=
  ⟨some (initialPhase d a),none,owners src (parked out)⟩
end
end SharpSparseBases.Algorithm.Binary.WeightedGroupProvision

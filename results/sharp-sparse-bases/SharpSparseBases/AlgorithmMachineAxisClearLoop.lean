module
public import SharpSparseBases.AlgorithmMachineAxisSelectedSource
import Mathlib.Tactic
/-! A fixed number of raw axis numerator owners share the same preserved
denominator stream. Each selected numerator is actually computed by the
ordinary multiplication controller. Output banks are distinct; no
premultiplied cleared scalar is supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AxisClearLoop
open SharpSparseBases.Algorithm AxisClearedWeights
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank (K:ℕ) | den | axis (i:Fin K) (b:AxisSelectedWeight.Bank)
deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | run (i:Fin K) (p:AxisSelectedWeight.Phase K) | done
deriving DecidableEq, Repr
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (fun _:Bank K=>Bool) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (fun _:Bank K=>Bool) (Phase K) Register
def sourceBank:AxisSelectedWeight.Bank:=.selected (.inr .source)
def slot {K:ℕ} (i:Fin K) (b:AxisSelectedWeight.Bank):Bank K:=
  if b=sourceBank then .den else .axis i b
def layout {K:ℕ} (i:Fin K):Layout AxisSelectedWeight.Alphabet (@Alphabet K):=
  ⟨⟨slot i,by
      intro a b h
      by_cases ha:a=sourceBank <;> by_cases hb:b=sourceBank
      · exact ha.trans hb.symm
      · simp [slot,ha,hb] at h
      · simp [slot,ha,hb] at h
      · simpa [slot,ha,hb] using h⟩,fun _=>Equiv.refl Bool⟩
def finish {K:ℕ} (i:Fin K):Register→Phase K:=fun _=>
  if h:i.val+1<K then .run ⟨i.val+1,h⟩ (.seed ⟨0,by omega⟩) else .done
def machine {K:ℕ}:Phase K→Stmt K
  | .run i p=>relocate (layout i) (Phase.run i) (finish i) (AxisSelectedWeight.machine i p)
  | .done=>.halt
def owners {K:ℕ} (num out:Fin K→List Bool) (ds:List Bool):Bank K→List Bool
  | .den=>ds
  | .axis i b=>if b=sourceBank then [] else AxisSelectedWeight.owners (num i) ds [] [] [] (out i) b
def cfg {K:ℕ} (q:Option (Phase K)) (v:Register) (num out:Fin K→List Bool) (ds:List Bool):Cfg K:=
  ⟨q,v,owners num out ds⟩
theorem project_owners {K:ℕ} (i:Fin K) (num out:Fin K→List Bool) (ds:List Bool):
    project (layout i) (owners num out ds)=AxisSelectedWeight.owners (num i) ds [] [] [] (out i):=by
  funext b
  change List.map id (owners num out ds (slot i b))=_
  rw [List.map_id]
  by_cases h:b=sourceBank
  · subst b
    rfl
  · simp [slot,h,owners]
theorem stack_calls {K:ℕ} (p:Phase K):stackCalls (machine p)≤3:=by
  cases p with
  | run i p=>rw [machine,relocate_calls];exact AxisSelectedWeight.stack_calls i p
  | done=>simp [machine,stackCalls]
theorem axisRun {K:ℕ} (i:Fin K) (num out:Fin K→List Bool) (ds result:List Bool)
    (hzero:out i=[])
    {n:ℕ} (h:Ticks (TM2.step (AxisSelectedWeight.machine i)) n
      (AxisSelectedWeight.cfg (some (.seed ⟨0,by have:=i.isLt;omega⟩)) none (num i) ds [] [] [] [])
      (AxisSelectedWeight.cfg none none (num i) ds [] [] [] result)):
    Ticks (TM2.step machine) n
      (cfg (some (.run i (.seed ⟨0,by have:=i.isLt;omega⟩))) none num out ds)
      (cfg (some (finish i none)) none num (Function.update out i result) ds):=by
  have hstart:Related (layout i) (Phase.run i) (finish i)
      (AxisSelectedWeight.cfg (some (.seed ⟨0,by have:=i.isLt;omega⟩)) none (num i) ds [] [] [] [])
      (cfg (some (.run i (.seed ⟨0,by have:=i.isLt;omega⟩))) none num out ds):=
    ⟨rfl,rfl,by rw [cfg,project_owners,hzero];rfl⟩
  obtain ⟨s,hr,hproj,hframe⟩:=halt_to_next (layout i) (Phase.run i) (finish i)
    (AxisSelectedWeight.machine i) machine (fun _=>rfl) h hstart
  let out':=Function.update out i result
  have htarget:s=owners num out' ds:=by
    funext b
    by_cases hb:∃j,b=(layout i).slot j
    · obtain ⟨j,rfl⟩:=hb
      have hq:=congrFun hproj j
      have hgoal:=congrFun (project_owners i num out' ds) j
      rw [show out' i=result by simp [out']] at hgoal
      change List.map id _=_ at hq hgoal
      rw [List.map_id] at hq hgoal
      exact hq.trans hgoal.symm
    · have hh:∀j,b≠(layout i).slot j:=fun j hj=>hb ⟨j,hj⟩
      rw [hframe b hh]
      cases b with
      | den=>rfl
      | axis j b=>
        by_cases he:j=i
        · subst j
          have hc:b=sourceBank:=by
            by_contra hn
            exact hb ⟨b,by simp [layout,slot,hn]⟩
          simp [cfg,owners,hc]
        · simp [cfg,owners,out',Function.update_of_ne he]
  rw [htarget] at hr
  exact hr

def stage {K:ℕ} (j:ℕ) (out:Fin K→List Bool):Fin K→List Bool:=fun i=>if i.val<j then out i else []

theorem stage_step {K:ℕ} (i:Fin K) (out:Fin K→List Bool):
    Function.update (stage i.val out) i (out i)=stage (i.val+1) out:=by
  funext j
  by_cases he:j=i
  · subst j
    simp [stage]
  · have hne:j.val≠i.val:=fun h=>he (Fin.ext h)
    simp only [Function.update_of_ne he,stage]
    by_cases H : j.val < i.val
    · rw [ite_eq_left H,ite_eq_left (show j.val < i.val + 1 by omega)]
    · rw [ite_eq_right H,ite_eq_right (show ¬ (j.val < i.val + 1) by omega)]

theorem source_loop {K:ℕ} (i:Fin K) (num out:Fin K→List Bool) (ds:List Bool) (B:ℕ)
    (h:∀j:Fin K,∃n≤B,Ticks (TM2.step (AxisSelectedWeight.machine j)) n
      (AxisSelectedWeight.cfg (some (.seed ⟨0,by have:=j.isLt;omega⟩)) none (num j) ds [] [] [] [])
      (AxisSelectedWeight.cfg none none (num j) ds [] [] [] (out j))):
    ∃n≤(K-i.val)*B+1,Ticks (TM2.step machine) n
      (cfg (some (.run i (.seed ⟨0,by have:=i.isLt;omega⟩))) none num (stage i.val out) ds)
      (cfg none none num out ds):=by
  obtain ⟨n,hn,hr⟩:=h i
  have ha:=axisRun i num (stage i.val out) ds (out i) (by simp [stage]) hr
  rw [stage_step] at ha
  by_cases hi:i.val+1<K
  · let j : Fin K := ⟨i.val+1,hi⟩
    obtain ⟨t,ht,hh⟩:=source_loop j num out ds B h
    have hc:finish i none=.run j (.seed ⟨0,by omega⟩):=by simp [finish,hi,j]
    rw [hc] at ha
    have he:K-i.val=(K-j.val)+1:=by dsimp [j];omega
    refine ⟨n+t,?_,ticks_join ha hh⟩
    rw [he,Nat.add_mul,one_mul];omega
  · have hc:finish i none=.done:=by simp [finish,hi]
    have he:stage (i.val+1) out=out:=by
      funext j
      have hj:=j.isLt
      have hlt : j.val < i.val + 1 := by omega
      simp [stage,hlt]
    rw [hc,he] at ha
    have hz:TM2.step machine (cfg (some .done) none num out ds)=some (cfg none none num out ds):=rfl
    have hj:K-i.val=1:=by have:=i.isLt;omega
    refine ⟨n+1,?_,ticks_join ha (ticks_one hz)⟩
    simpa [hj] using Nat.add_le_add_right hn 1
termination_by K-i.val
decreasing_by omega


def axisPrice (K w wire:ℕ):ℕ:=K+1+(2*w+3)+(3*wire+K+5+K*(20*w^2+21*w+9)+2*w+7)+(w+2)+1

theorem encoded_source_clear {d:ℕ} (fr:Fin (d+2)→Fraction) (u:ℕ)
    (hn:∀j,0≤(fr j).numerator) (hnum:∀j,(fr j).numerator.toNat≤2^u) (hden:∀j,(fr j).denominator≤2^u):
    let w:=AxisSelectedWeight.sourceWidth d u
    let ds:=MultiplierProduct.wire w (AxisSelectedWeight.ds fr)
    let num:=fun i=>bits w (fr i).numerator.toNat
    let out:=fun i=>bits w (cleared fr i)
    ∃n≤(d+2)*axisPrice (d+2) w ds.length+1,Ticks (TM2.step machine) n
      (cfg (some (.run (0:Fin (d+2)) (.seed 0))) none num (fun _=>[]) ds)
      (cfg none none num out ds):=by
  intro w ds num out
  have H:=AxisSelectedWeight.sourceWidth_bounds fr u hnum hden
  have h:∀j:Fin (d+2),∃n≤axisPrice (d+2) w ds.length,Ticks (TM2.step (AxisSelectedWeight.machine j)) n
      (AxisSelectedWeight.cfg (some (.seed ⟨0,by omega⟩)) none (num j) ds [] [] [] [])
      (AxisSelectedWeight.cfg none none (num j) ds [] [] [] (out j)):=by
    intro j
    obtain ⟨n,hn',hr⟩:=AxisSelectedWeight.encoded_source_axis fr j w (hn j) (H.2.2.1 j) H.2.2.2 (H.2.1 j)
    refine ⟨n,?_,hr⟩
    have hp: (AxisSelectedWeight.pre fr j).length≤d+2:=by rw [AxisSelectedWeight.pre_length];omega
    have hlen:(AxisSelectedWeight.pre fr j++AxisSelectedWeight.post fr j).length≤d+2:=by
      have he:=congrArg List.length (AxisSelectedWeight.ds_split fr j)
      simp [AxisSelectedWeight.ds] at he
      simp only [List.length_append]
      omega
    have Hmul:=Nat.mul_le_mul_right (20*w^2+21*w+9) hlen
    unfold axisPrice
    change _≤_ at hn'
    dsimp [ds] at hn' ⊢
    omega
  obtain ⟨n,hn',hr⟩:=source_loop (0:Fin (d+2)) num out ds (axisPrice (d+2) w ds.length) h
  have hstage:stage 0 out=(fun _=>[] ):=by funext i;simp [stage]
  rw [show (0:Fin (d+2)).val=0 from rfl,hstage] at hr
  exact ⟨n,by simpa using hn',hr⟩

end SharpSparseBases.Algorithm.Binary.AxisClearLoop

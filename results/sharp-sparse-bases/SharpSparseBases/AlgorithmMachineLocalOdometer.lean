module
public import SharpSparseBases.AlgorithmMachineStackLinker

/-! A standard finite-stack odometer. Each coordinate rank is represented
by two physical unary banks. Moving a token from the unused bank to the
rank bank increments the selected coordinate. Overflow physically moves
all tokens back, then carries to the next fixed coordinate. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.LocalOdometer
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)

inductive Bank (K:ℕ) | lo (i:Fin K) | hi (i:Fin K)
deriving DecidableEq, Repr, Fintype
inductive Phase (K:ℕ) | trial (i:Fin K) | rewind (i:Fin K) | done (overflow:Bool)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Reg
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Reg
abbrev Banks (K:ℕ):=Fin K→List Bool

def nextPhase {K:ℕ} (i:Fin K):Phase K :=
  if h:i.val+1<K then .trial ⟨i.val+1,h⟩ else .done true

def firstPhase (K:ℕ):Phase K :=
  if h:0<K then .trial ⟨0,h⟩ else .done true

def go {K:ℕ} (p:Phase K):Stmt K:=.goto fun _=>p
def get {K:ℕ} (k:Bank K) (p:Stmt K):Stmt K:=.pop k (fun _ x=>x) p
def put {K:ℕ} (k:Bank K) (p:Stmt K):Stmt K:=.push k (fun r=>r.getD false) p

def machine {K:ℕ}:Phase K→Stmt K
  | .trial i=>get (.hi i) (.branch Option.isSome (put (.lo i) (go (.done false))) (go (.rewind i)))
  | .rewind i=>get (.lo i) (.branch Option.isSome (put (.hi i) (go (.rewind i))) (go (nextPhase i)))
  | .done b=>.load (fun _=>some b) .halt

def owners {K:ℕ} (L H:Banks K):Bank K→List Bool
  | .lo i=>L i
  | .hi i=>H i

def cfg {K:ℕ} (p:Phase K) (r:Reg) (L H:Banks K):Cfg K:=⟨some p,r,owners L H⟩
def haltCfg {K:ℕ} (b:Bool) (L H:Banks K):Cfg K:=⟨none,some b,owners L H⟩

theorem stack_calls {K:ℕ} (p:Phase K):stackCalls (machine p)≤2:=by cases p <;> simp [machine,get,put,go,stackCalls]

theorem trial_some {K:ℕ} (i:Fin K) (r:Reg) (L H:Banks K) (x:Bool) (xs:List Bool)
    (h:H i=x::xs):
    TM2.step machine (cfg (.trial i) r L H)=
      some (cfg (.done false) (some x) (Function.update L i (x::L i)) (Function.update H i xs)) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,h,Function.update]
  funext k
  cases k with
  | lo j=>by_cases hj:j=i <;> simp [hj,owners,Function.update]
  | hi j=>by_cases hj:j=i <;> simp [hj,owners,Function.update]

theorem trial_empty {K:ℕ} (i:Fin K) (r:Reg) (L H:Banks K) (h:H i=[]):
    TM2.step machine (cfg (.trial i) r L H)=some (cfg (.rewind i) none L H) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,h,Function.update]

theorem rewind_some {K:ℕ} (i:Fin K) (r:Reg) (L H:Banks K) (x:Bool) (xs:List Bool)
    (h:L i=x::xs):
    TM2.step machine (cfg (.rewind i) r L H)=
      some (cfg (.rewind i) (some x) (Function.update L i xs) (Function.update H i (x::H i))) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,h,Function.update]
  funext k
  cases k with
  | lo j=>by_cases hj:j=i <;> simp [hj,owners,Function.update]
  | hi j=>by_cases hj:j=i <;> simp [hj,owners,Function.update]

theorem rewind_empty {K:ℕ} (i:Fin K) (r:Reg) (L H:Banks K) (h:L i=[]):
    TM2.step machine (cfg (.rewind i) r L H)=some (cfg (nextPhase i) none L H) := by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,get,put,go,h,Function.update]

theorem finish {K:ℕ} (b:Bool) (r:Reg) (L H:Banks K):
    TM2.step machine (cfg (.done b) r L H)=some (haltCfg b L H):=rfl

theorem advance_one {K:ℕ} (i:Fin K) (r:Reg) (L H:Banks K) (x:Bool) (xs:List Bool)
    (h:H i=x::xs):
    Ticks (TM2.step machine) 2 (cfg (.trial i) r L H)
      (haltCfg false (Function.update L i (x::L i)) (Function.update H i xs)) :=
  .cons (trial_some i r L H x xs h) (.cons (finish false _ _ _) (.nil _))

private theorem rewindAll {K:ℕ} (i:Fin K) (word:List Bool) (L H:Banks K) (r:Reg) (h:L i=word):
    ∃z,Ticks (TM2.step machine) word.length (cfg (.rewind i) r L H)
      (cfg (.rewind i) z (Function.update L i []) (Function.update H i (word.reverse++H i))) := by
  classical
  induction word generalizing L H r with
  | nil=>
    refine ⟨r,?_⟩
    have hl:Function.update L i []=L := by
      funext j;by_cases hj:j=i <;> simp [Function.update,hj,h]
    have hh:Function.update H i ([].reverse++H i)=H := by simp
    rw [hl,hh]
    exact .nil _
  | cons x xs ih=>
    have h₁:=rewind_some i r L H x xs h
    obtain ⟨z,h₂⟩:=ih (Function.update L i xs) (Function.update H i (x::H i)) (some x) (by simp)
    have hl:Function.update (Function.update L i xs) i []=Function.update L i []:=by simp
    have hh:Function.update (Function.update H i (x::H i)) i
        (xs.reverse++Function.update H i (x::H i) i)=Function.update H i ((x::xs).reverse++H i):=by
      simp [List.reverse_cons,List.append_assoc]
    rw [hl,hh] at h₂
    exact ⟨z,.cons h₁ h₂⟩

theorem carry_one {K:ℕ} (i:Fin K) (r:Reg) (L H:Banks K) (h:H i=[]):
    Ticks (TM2.step machine) ((L i).length+2) (cfg (.trial i) r L H)
      (cfg (nextPhase i) none (Function.update L i []) (Function.update H i (L i).reverse)) := by
  obtain ⟨z,hz⟩:=rewindAll i (L i) L H none rfl
  rw [h,List.append_nil] at hz
  have h₁:=ticks_one (trial_empty i r L H h)
  have h₃:=ticks_one (rewind_empty i z (Function.update L i [])
    (Function.update H i (L i).reverse) (by simp))
  have ht:=ticks_join (ticks_join h₁ hz) h₃
  convert ht using 1;omega

end SharpSparseBases.Algorithm.Binary.LocalOdometer

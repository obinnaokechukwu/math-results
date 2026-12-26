module
public import SharpSparseBases.AlgorithmMachineGridGeometrySource
public import SharpSparseBases.AlgorithmMachineUnaryEqual
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridDistinctLoop
open Turing ConditionalTM2 StackLinker

inductive Bank (K:ℕ) | value (i:Fin K) | scratch (b:Bool)
deriving DecidableEq,Fintype,Repr
abbrev Alphabet {K:ℕ} (_:Bank K):=Bool
abbrev Reg:=Option Bool
inductive Phase (P:ℕ) | test (j:Fin P) (ok:Bool) (q:UnaryEqual.Phase) | done (ok:Bool)
deriving DecidableEq,Fintype,Repr
abbrev Cfg (K P:ℕ):=TM2.Cfg (Alphabet (K:=K)) (Phase P) Reg
abbrev Stmt (K P:ℕ):=TM2.Stmt (Alphabet (K:=K)) (Phase P) Reg
def slot {K:ℕ} (p:GridPairLoop.Pair K):UnaryEqual.Bank→Bank K
  | .x=>.value p.val.1 | .y=>.value p.val.2
  | .sx=>.scratch false | .sy=>.scratch true
def layout {K:ℕ} (p:GridPairLoop.Pair K):Layout UnaryEqual.Alphabet (Alphabet (K:=K)):=
  ⟨⟨slot p,by intro i j h;have hn:=p.property;cases i <;> cases j <;> simp_all [slot]⟩,fun _=>Equiv.refl Bool⟩
def start (P:ℕ):Phase P:=if h:0<P then .test ⟨0,h⟩ true .left else .done true
def next {P:ℕ} (j:Fin P) (ok:Bool):Phase P:=if h:j.val+1<P then .test ⟨j.val+1,h⟩ ok .left else .done ok
def machine {K P:ℕ} (pairs:Fin P→GridPairLoop.Pair K):Phase P→Stmt K P
  | .test j ok q=>relocate (layout (pairs j)) (.test j ok) (fun r=>next j (ok && !(r.getD false))) (UnaryEqual.machine q)
  | .done ok=>.load (fun _=>some ok) .halt
def owners {K:ℕ} (rank:Fin K→ℕ):Bank K→List Bool
  | .value i=>RowLookup.tokens (rank i)
  | .scratch _=>[]
def cfg {K P:ℕ} (p:Option (Phase P)) (r:Reg) (rank:Fin K→ℕ):Cfg K P:=⟨p,r,owners rank⟩
theorem one {K P:ℕ} (pairs:Fin P→GridPairLoop.Pair K) (j:Fin P) (rank:Fin K→ℕ)
    (ok:Bool) (r:Reg) (U:ℕ) (hU:∀i,rank i≤U):
    ∃ t≤4*U+5,Ticks (TM2.step (machine pairs)) t
      (cfg (some (.test j ok .left)) r rank)
      (cfg (some (next j (ok && !(decide (rank (pairs j).val.1=rank (pairs j).val.2)))))
        (some (decide (rank (pairs j).val.1=rank (pairs j).val.2))) rank):=by
  let p:=pairs j
  obtain ⟨t,ht,hc⟩:=UnaryEqual.encoded (rank p.val.1) (rank p.val.2) r
  have hb:Related (layout p) (.test j ok) (fun r=>next j (ok && !(r.getD false)))
      (UnaryEqual.cfg .left r (RowLookup.tokens (rank p.val.1)) (RowLookup.tokens (rank p.val.2)) [] [])
      (cfg (some (.test j ok .left)) r rank):=by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,layout,slot,cfg,owners,UnaryEqual.cfg,UnaryEqual.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (layout p) (.test j ok) (fun r=>next j (ok && !(r.getD false)))
    UnaryEqual.machine (machine pairs) (fun _=>rfl) hc hb
  have he:z=cfg (some (next j (ok && !(decide (rank p.val.1=rank p.val.2)))))
        (some (decide (rank p.val.1=rank p.val.2))) rank:=by
    rcases z with ⟨q,v,st⟩
    obtain ⟨hp,hv,hpr⟩:=hr
    change q=some (next j (ok && !(decide (rank p.val.1=rank p.val.2)))) at hp
    change v=some (decide (rank p.val.1=rank p.val.2)) at hv
    subst q;subst v;congr 1;funext k
    have H (j:UnaryEqual.Bank):st (slot p j)=owners rank (slot p j):=by
      have hh:=congrFun hpr j
      cases j <;> simpa [project,layout,slot,UnaryEqual.owners,owners] using hh
    cases k with
    | scratch b=>cases b
                 · exact H .sx
                 · exact H .sy
    | value i=>
      by_cases h0:i=p.val.1
      · subst i;exact H .x
      · by_cases h1:i=p.val.2
        · subst i;exact H .y
        · exact hf (.value i) (by intro k;cases k <;> simp [layout,slot,h0,h1])
  exact ⟨t,by have h₁:=hU p.val.1;have h₂:=hU p.val.2;omega,he ▸ hz⟩

def allFrom {K P:ℕ} (pairs:Fin P→GridPairLoop.Pair K) (rank:Fin K→ℕ) (i:ℕ):Bool:=
  decide (∀j:Fin P,i≤j.val → rank (pairs j).val.1≠rank (pairs j).val.2)
theorem from_run {K P:ℕ} (pairs:Fin P→GridPairLoop.Pair K) (j:Fin P) (rank:Fin K→ℕ)
    (ok:Bool) (r:Reg) (U:ℕ) (hU:∀i,rank i≤U):
    ∃ t≤(P-j.val)*(4*U+5)+1,Ticks (TM2.step (machine pairs)) t
      (cfg (some (.test j ok .left)) r rank) (cfg none (some (ok && allFrom pairs rank j.val)) rank):=by
  obtain ⟨t,ht,h₁⟩:=one pairs j rank ok r U hU
  let eq:=decide (rank (pairs j).val.1=rank (pairs j).val.2)
  have hall:allFrom pairs rank j.val=(!eq && allFrom pairs rank (j.val+1)):=by
    apply Bool.eq_iff_iff.mpr
    simp only [allFrom,eq,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not]
    constructor
    · intro h;exact ⟨h j le_rfl,fun i hi=>h i (by omega)⟩
    · rintro ⟨he,h⟩ i hi
      by_cases hji:i=j
      · subst i;exact he
      · have hjne:i.val≠j.val:=fun h=>hji (Fin.ext h)
        exact h i (by omega)
  by_cases hj:j.val+1<P
  · rw [next,dite_eq_left hj] at h₁
    obtain ⟨u,hu,h₂⟩:=from_run pairs ⟨j.val+1,hj⟩ rank (ok && !eq) (some eq) U hU
    rw [hall,←Bool.and_assoc]
    have hcost:P-j.val=P-(j.val+1)+1:=by omega
    refine ⟨t+u,?_,ticks_join h₁ h₂⟩
    rw [hcost,Nat.add_mul,Nat.one_mul];change u≤(P-(j.val+1))*(4*U+5)+1 at hu;omega
  · rw [next,dite_eq_right hj] at h₁
    have hempty:allFrom pairs rank (j.val+1)=true:=by
      unfold allFrom;apply decide_eq_true;intro i hi;have h:=i.isLt;omega
    rw [hall,hempty,Bool.and_true]
    have h₂:TM2.step (machine pairs) (cfg (some (.done (ok && !eq))) (some eq) rank)=
        some (cfg none (some (ok && !eq)) rank):=rfl
    exact ⟨t+1,by rw [show P-j.val=1 by omega,Nat.one_mul];omega,ticks_join h₁ (ticks_one h₂)⟩
termination_by P-j.val
decreasing_by omega

theorem encoded {K P:ℕ} (pairs:Fin P→GridPairLoop.Pair K) (rank:Fin K→ℕ) (r:Reg) (U:ℕ) (hU:∀i,rank i≤U):
    ∃ t≤P*(4*U+5)+1,Ticks (TM2.step (machine pairs)) t
      (cfg (some (start P)) r rank)
      (cfg none (some (decide (∀j:Fin P,rank (pairs j).val.1≠rank (pairs j).val.2))) rank):=by
  by_cases hP:0<P
  · obtain ⟨t,ht,h⟩:=from_run pairs ⟨0,hP⟩ rank true r U hU
    exact ⟨t,by simpa using ht,by simpa [start,hP,allFrom] using h⟩
  · have h:P=0:=by omega
    subst P
    exact ⟨1,by simp,by simpa [start] using (ticks_one (show TM2.step (machine pairs) (cfg (some (.done true)) r rank)=some (cfg none (some true) rank) from rfl))⟩
end SharpSparseBases.Algorithm.Binary.GridDistinctLoop

module
public import SharpSparseBases.AlgorithmMachineGridPairCheck
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridPairLoop
open Turing CountedStackCompiler StackLinker ConditionalTM2
inductive Bank (L:ℕ) | slot (i:Fin L) | value (i:Fin L) | scratch (b:Bool)
deriving DecidableEq,Fintype,Repr
inductive Phase (P:ℕ) | test (i:Fin P) (ok:Bool) (q:GridPairCheck.Phase) | next (i:Fin P) (ok:Bool) | done (ok:Bool)
deriving DecidableEq,Fintype,Repr
abbrev Alphabet {L:ℕ} (_:Bank L):=Bool
abbrev Reg:=Option Bool
abbrev Stmt (L P:ℕ):=TM2.Stmt (Alphabet (L:=L)) (Phase P) Reg
abbrev Cfg (L P:ℕ):=TM2.Cfg (Alphabet (L:=L)) (Phase P) Reg
abbrev Pair (L:ℕ):={p:Fin L×Fin L // p.1≠p.2}
def slot {L:ℕ} (p:Pair L):GridPairCheck.Bank→Bank L
  | .slot b=>.slot (if b then p.val.2 else p.val.1)
  | .value b=>.value (if b then p.val.2 else p.val.1)
  | .scratch b=>.scratch b
def layout {L:ℕ} (p:Pair L):Layout GridPairCheck.Alphabet (Alphabet (L:=L)):=
  ⟨⟨slot p,by
    intro a b h
    have hp:=p.property
    cases a <;> cases b <;> simp_all [slot]
    all_goals rename_i x y;cases x <;> cases y <;> simp_all⟩,fun _=>Equiv.refl Bool⟩

def machine {L P:ℕ} (pairs:Fin P→Pair L):Phase P→Stmt L P
  | .test i ok q=>relocate (layout (pairs i)) (.test i ok) (fun v=>.next i (ok && v.getD false)) (GridPairCheck.machine q)
  | .next i ok=>.goto fun _=>if h:i.val+1<P then .test ⟨i.val+1,h⟩ ok (.cmp false .left) else .done ok
  | .done ok=>.load (fun _=>some ok) .halt

def owners {L:ℕ} (s x:Fin L→ℕ):Bank L→List Bool
  | .slot i=>GridPairCheck.tok (s i)
  | .value i=>GridPairCheck.tok (x i)
  | .scratch _=>[]
def cfg {L P:ℕ} (q:Option (Phase P)) (r:Reg) (s x:Fin L→ℕ):Cfg L P:=⟨q,r,owners s x⟩
def condition {L:ℕ} (s x:Fin L→ℕ) (p:Pair L):Bool:=
  decide (s p.val.1=s p.val.2 → x p.val.1=x p.val.2)
def start {P:ℕ} (ok:Bool):Phase P:=
  if h:0<P then .test ⟨0,h⟩ ok (.cmp false .left) else .done ok

theorem pair_run {L P:ℕ} (pairs:Fin P→Pair L) (i:Fin P) (ok:Bool) (r:Reg) (s x:Fin L→ℕ):
    let p:=pairs i
    ∃ t≤2*(s p.val.1+s p.val.2+x p.val.1+x p.val.2)+11,
      Ticks (TM2.step (machine pairs)) t
        (cfg (some (.test i ok (.cmp false .left))) r s x)
        (cfg (some (.next i (ok && condition s x p))) (some (condition s x p)) s x) := by
  dsimp only
  let p:=pairs i
  obtain ⟨t,ht,hc⟩:=GridPairCheck.encoded (s p.val.1) (s p.val.2) (x p.val.1) (x p.val.2) r
  have hb:Related (layout p) (.test i ok) (fun v=>.next i (ok && v.getD false))
      (GridPairCheck.cfg (some (.cmp false .left)) r (s p.val.1) (s p.val.2) (x p.val.1) (x p.val.2))
      (cfg (some (.test i ok (.cmp false .left))) r s x):=by
    refine ⟨rfl,rfl,?_⟩
    funext k;cases k with
    | slot b=>cases b <;> simp [project,layout,slot,cfg,owners,GridPairCheck.cfg,GridPairCheck.owners]
    | value b=>cases b <;> simp [project,layout,slot,cfg,owners,GridPairCheck.cfg,GridPairCheck.owners]
    | scratch b=>cases b <;> rfl
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (layout p) (.test i ok) (fun v=>.next i (ok && v.getD false))
    GridPairCheck.machine (machine pairs) (fun _=>rfl) hc hb
  have he:z=cfg (some (.next i (ok && condition s x p))) (some (condition s x p)) s x:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.next i (ok && condition s x p)) at hq
    change r=some (condition s x p) at hr
    subst q;subst r;congr 1;funext k
    have hs (c:GridPairCheck.Bank):st (slot p c)=
        GridPairCheck.owners (s p.val.1) (s p.val.2) (x p.val.1) (x p.val.2) c:=by
      have hh:=congrFun hproj c
      change (st (slot p c)).map id=_ at hh
      simpa [GridPairCheck.cfg] using hh
    cases k with
    | scratch b=>cases b <;> first | exact hs (.scratch false) | exact hs (.scratch true)
    | slot j=>
      by_cases h₁:j=p.val.1
      · subst j;exact hs (.slot false)
      · by_cases h₂:j=p.val.2
        · subst j;exact hs (.slot true)
        · exact hf _ (by intro c;cases c <;> rename_i b <;> cases b <;> simp [layout,slot,h₁,h₂])
    | value j=>
      by_cases h₁:j=p.val.1
      · subst j;exact hs (.value false)
      · by_cases h₂:j=p.val.2
        · subst j;exact hs (.value true)
        · exact hf _ (by intro c;cases c <;> rename_i b <;> cases b <;> simp [layout,slot,h₁,h₂])
  exact ⟨t,ht,he ▸ hz⟩

def allFrom {L P:ℕ} (pairs:Fin P→Pair L) (s x:Fin L→ℕ) (i:Fin P) (ok:Bool):Bool:=
  let z:=ok && condition s x (pairs i)
  if h:i.val+1<P then allFrom pairs s x ⟨i.val+1,h⟩ z else z
termination_by P-i.val
decreasing_by omega

theorem run_from {L P:ℕ} (pairs:Fin P→Pair L) (s x:Fin L→ℕ) (U:ℕ)
    (hs:∀j,s j≤U) (hx:∀j,x j≤U) (i:Fin P) (ok:Bool) (r:Reg):
    ∃ t≤(P-i.val)*(8*U+12)+1,
      Ticks (TM2.step (machine pairs)) t
        (cfg (some (.test i ok (.cmp false .left))) r s x)
        (cfg none (some (allFrom pairs s x i ok)) s x) := by
  obtain ⟨t,ht,h₁⟩:=pair_run pairs i ok r s x
  have ht':t≤8*U+11:=by
    have h₁:=hs (pairs i).val.1
    have h₂:=hs (pairs i).val.2
    have h₃:=hx (pairs i).val.1
    have h₄:=hx (pairs i).val.2
    omega
  let z:=ok && condition s x (pairs i)
  let v:=some (condition s x (pairs i))
  by_cases hi:i.val+1<P
  · let next:Fin P:=⟨i.val+1,hi⟩
    have h₂:TM2.step (machine pairs) (cfg (some (.next i z)) v s x)=
      some (cfg (some (.test next z (.cmp false .left))) v s x):=by simp [machine,cfg,hi,next,TM2.step,TM2.stepAux]
    obtain ⟨u,hu,h₃⟩:=run_from pairs s x U hs hx next z v
    refine ⟨t+1+u,?_,?_⟩
    · have he:P-i.val=P-next.val+1:=by dsimp [next];omega
      rw [he,Nat.add_mul]
      omega
    · rw [allFrom,dite_eq_left hi]
      exact ticks_join (ticks_join h₁ (ticks_one h₂)) h₃
  · have h₂:TM2.step (machine pairs) (cfg (some (.next i z)) v s x)=
      some (cfg (some (.done z)) v s x):=by simp [machine,cfg,hi,TM2.step,TM2.stepAux]
    have h₃:TM2.step (machine pairs) (cfg (some (.done z)) v s x)=
      some (cfg none (some z) s x):=rfl
    refine ⟨t+1+1,?_,?_⟩
    · have he:P-i.val=1:=by omega
      rw [he]
      omega
    · rw [allFrom,dite_eq_right hi]
      exact ticks_join (ticks_join h₁ (ticks_one h₂)) (ticks_one h₃)
termination_by P-i.val
decreasing_by omega

def all {L P:ℕ} (pairs:Fin P→Pair L) (s x:Fin L→ℕ):Bool:=
  if h:0<P then allFrom pairs s x ⟨0,h⟩ true else true

theorem encoded {L P:ℕ} (pairs:Fin P→Pair L) (s x:Fin L→ℕ) (U:ℕ)
    (hs:∀j,s j≤U) (hx:∀j,x j≤U) (r:Reg):
    ∃ t≤P*(8*U+12)+1,Ticks (TM2.step (machine pairs)) t
      (cfg (some (start true)) r s x) (cfg none (some (all pairs s x)) s x):=by
  by_cases h:0<P
  · simpa [start,all,h] using run_from pairs s x U hs hx ⟨0,h⟩ true r
  · have hstep:TM2.step (machine pairs) (cfg (some (.done true)) r s x)=
      some (cfg none (some true) s x):=rfl
    exact ⟨1,by omega,by simpa [start,all,h] using ticks_one hstep⟩

theorem allFrom_true {L P:ℕ} (pairs:Fin P→Pair L) (s x:Fin L→ℕ) (i:Fin P) (ok:Bool):
    allFrom pairs s x i ok=true ↔ ok=true ∧ ∀j:Fin P,i.val≤j.val → condition s x (pairs j)=true := by
  rw [allFrom]
  by_cases hi:i.val+1<P
  · rw [dite_eq_left hi,allFrom_true]
    simp only [Bool.and_eq_true]
    constructor
    · rintro ⟨⟨ho,hc⟩,hrest⟩
      refine ⟨ho,?_⟩
      intro j hj
      by_cases he:j=i
      · subst j;exact hc
      · exact hrest j (by have hne:j.val≠i.val:=fun h=>he (Fin.ext h);omega)
    · rintro ⟨ho,h⟩
      exact ⟨⟨ho,h i (by omega)⟩,fun j hj=>h j (by omega)⟩
  · rw [dite_eq_right hi,Bool.and_eq_true]
    constructor
    · rintro ⟨ho,hc⟩
      refine ⟨ho,?_⟩
      intro j hj
      have he:j=i:=Fin.ext (by omega)
      subst j;exact hc
    · rintro ⟨ho,h⟩
      exact ⟨ho,h i (by omega)⟩
termination_by P-i.val
decreasing_by omega

theorem all_true {L P:ℕ} (pairs:Fin P→Pair L) (s x:Fin L→ℕ):
    all pairs s x=true ↔ ∀j:Fin P,s (pairs j).val.1=s (pairs j).val.2 → x (pairs j).val.1=x (pairs j).val.2 := by
  by_cases h:0<P
  · simp [all,h,allFrom_true,condition,imp_iff_not_or]
  · have hz:P=0:=by omega
    subst P
    simp [all]


end SharpSparseBases.Algorithm.Binary.GridPairLoop

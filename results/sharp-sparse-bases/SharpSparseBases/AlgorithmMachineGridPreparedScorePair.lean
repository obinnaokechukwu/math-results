module
public import SharpSparseBases.AlgorithmMachineGridScoreNormalize
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridPreparedScorePair
open Turing StackLinker CountedStackCompiler ConditionalTM2
inductive Extra | temp | out (s:Bool) deriving DecidableEq,Fintype,Repr
abbrev Bank:=GridScoreLoop.Bank⊕Extra
inductive Phase | score (q:GridScoreLoop.Phase) | normalize (s:Bool) (q:GridScoreNormalize.Phase) | done
deriving DecidableEq,Repr
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def scoreLayout:Layout GridScoreLoop.Alphabet Alphabet:=⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def normSlot (s:Bool):GridScoreNormalize.Bank→Bank
  | .source b=>.inl (.inr (.running s b))
  | .temp=>.inr .temp
  | .out=>.inr (.out s)
def normLayout (s:Bool):Layout GridScoreNormalize.Alphabet Alphabet:=
  ⟨⟨normSlot s,by intro x y h;cases x <;> cases y <;> simp_all [normSlot]⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .score q=>relocate scoreLayout .score (fun _=>.normalize true .probe) (GridScoreLoop.machine q)
  | .normalize s q=>relocate (normLayout s) (.normalize s) (fun _=>if s then .normalize false .probe else .done)
      (GridScoreNormalize.machine q)
  | .done=>.halt
def scoreOwners (w p n:ℕ) (f:GridScoreLoop.Flags) (queue:List Bool) (doneP doneN:Bool):
    GridScoreLoop.Bank→List Bool
  | .inr (.running s b)=>if (if s then doneP else doneN) then [] else GridScoreLoop.runWord w p n f s b
  | k=>GridScoreLoop.owners w p n f queue [] [] k
def owners (w p n:ℕ) (f:GridScoreLoop.Flags) (queue:List Bool) (doneP doneN:Bool):Bank→List Bool
  | .inl k=>scoreOwners w p n f queue doneP doneN k
  | .inr .temp=>[]
  | .inr (.out s)=>if (if s then doneP else doneN) then bits w (if s then p else n) else []
def cfg (q:Option Phase) (r:Reg) (w p n:ℕ) (f:GridScoreLoop.Flags) (queue:List Bool) (doneP doneN:Bool):Cfg:=
  ⟨q,r,owners w p n f queue doneP doneN⟩

theorem scoreOwners_start (w p n:ℕ) (f:GridScoreLoop.Flags) (queue:List Bool):
    scoreOwners w p n f queue false false=GridScoreLoop.owners w p n f queue [] []:=by
  funext k;cases k with
  | inl k=>rfl
  | inr k=>cases k <;> first | rfl | rename_i s b;cases s <;> rfl

theorem score_run (w:ℕ) (ts:List GridScoreLoop.Term) (hv:GridScoreLoop.valid w 0 0 ts):
    ∃ t≤GridScoreLoop.price w ts,∃ v,
      Ticks (TM2.step machine) t
        (cfg (some (.score (.head (false,false)))) none w 0 0 (false,false) (GridScoreLoop.stream w ts) false false)
        (cfg (some (.normalize true .probe)) v w (GridScoreLoop.totalPos 0 ts) (GridScoreLoop.totalNeg 0 ts)
          (GridScoreLoop.finalFlags (false,false) ts) [] false false):=by
  let p:=GridScoreLoop.totalPos 0 ts
  let n:=GridScoreLoop.totalNeg 0 ts
  let f:=GridScoreLoop.finalFlags (false,false) ts
  obtain ⟨t,ht,v,hc⟩:=GridScoreLoop.encoded_terms w 0 0 (false,false) ts none hv
  have hb:Related scoreLayout .score (fun _=>.normalize true .probe)
      (GridScoreLoop.cfg (some (.head (false,false))) none w 0 0 (false,false) (GridScoreLoop.stream w ts) [] [])
      (cfg (some (.score (.head (false,false)))) none w 0 0 (false,false) (GridScoreLoop.stream w ts) false false):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (scoreOwners w 0 0 (false,false) (GridScoreLoop.stream w ts) false false k).map id=_
    rw [scoreOwners_start,List.map_id_fun]
    rfl
  obtain ⟨z,hz,hr,hf⟩:=relocate_run scoreLayout .score (fun _=>.normalize true .probe)
    GridScoreLoop.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.normalize true .probe)) v w p n f [] false false:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.normalize true .probe) at hq
    change r=v at hr
    subst q;subst r;congr 1;funext k
    cases k with
    | inl k=>
      have hh:=congrFun hproj k
      change (st (.inl k)).map id=GridScoreLoop.owners w p n f [] [] [] k at hh
      rw [List.map_id_fun] at hh
      change st (.inl k)=scoreOwners w p n f [] false false k
      rwa [scoreOwners_start]
    | inr k=>have hh:=hf (.inr k) (fun _=>by simp [scoreLayout]);cases k with
      | temp=>exact hh
      | out s=>cases s <;> exact hh
  exact ⟨t,ht,v,he ▸ hz⟩

theorem norm_run (s:Bool) (w p n:ℕ) (f:GridScoreLoop.Flags) (v:Reg) (hw:0<w):
    Ticks (TM2.step machine) (2*w+6)
      (cfg (some (.normalize s .probe)) v w p n f [] (!s) false)
      (cfg (some (if s then .normalize false .probe else .done)) none w p n f [] true (!s)):=by
  let xs:=bits w (if s then p else n)
  let b:=GridScoreLoop.bankFlag f s
  have hn:xs≠[]:=by intro h;have hlen:=congrArg List.length h;simp [xs,bits_length] at hlen;omega
  have hc:=GridScoreNormalize.encoded b xs hn v
  have hlen:xs.length=w:=by simp [xs,bits_length]
  rw [hlen] at hc
  have hb:Related (normLayout s) (.normalize s) (fun _=>if s then .normalize false .probe else .done)
      (GridScoreNormalize.cfg (some .probe) v (if b then [] else xs) (if b then xs else []) [] [])
      (cfg (some (.normalize s .probe)) v w p n f [] (!s) false):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    cases k with
    | source c=>cases s <;> cases c <;> rcases f with ⟨f0,f1⟩ <;> cases f0 <;> cases f1 <;> simp [project,normLayout,normSlot,cfg,owners,scoreOwners,GridScoreNormalize.cfg,GridScoreNormalize.owners,GridScoreLoop.runWord,GridScoreLoop.bankFlag,xs,b]
    | temp=>rfl
    | out=>cases s <;> rfl
  obtain ⟨z,hz,hr,hf⟩:=relocate_run (normLayout s) (.normalize s) (fun _=>if s then .normalize false .probe else .done)
    GridScoreNormalize.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (if s then .normalize false .probe else .done)) none w p n f [] true (!s):=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (if s then .normalize false .probe else .done) at hq
    change r=none at hr
    subst q;subst r;congr 1;funext k
    have hs (j:GridScoreNormalize.Bank):st (normSlot s j)=GridScoreNormalize.owners [] [] [] xs j:=by
      have hh:=congrFun hproj j
      simp [project,normLayout,GridScoreNormalize.cfg] at hh
      exact hh
    cases k with
    | inr k=>
      cases k with
      | temp=>exact hs .temp
      | out c=>
        by_cases he:c=s
        · subst c;cases s <;> exact hs .out
        · have hh:=hf (.inr (.out c)) (by intro j;cases j <;> simp [normLayout,normSlot,he])
          cases c <;> cases s <;> simp_all [cfg,owners]
    | inl k=>
      cases k with
      | inl k=>exact hf _ (by intro j;cases j <;> simp [normLayout,normSlot])
      | inr k=>
        cases k with
        | queue=>exact hf _ (by intro j;cases j <;> simp [normLayout,normSlot])
        | count=>exact hf _ (by intro j;cases j <;> simp [normLayout,normSlot])
        | rev=>exact hf _ (by intro j;cases j <;> simp [normLayout,normSlot])
        | running c k=>
          by_cases he:c=s
          · subst c;cases s <;> cases k <;> exact hs (.source _)
          · have hh:=hf (.inl (.inr (.running c k))) (by intro j;cases j <;> simp [normLayout,normSlot,he])
            cases c <;> cases s <;> simp_all [cfg,owners,scoreOwners]
  exact he ▸ hz

theorem encoded (w:ℕ) (ts:List GridScoreLoop.Term) (hv:GridScoreLoop.valid w 0 0 ts) (hw:0<w):
    ∃ t≤GridScoreLoop.price w ts+4*w+13,
      Ticks (TM2.step machine) t
        (cfg (some (.score (.head (false,false)))) none w 0 0 (false,false) (GridScoreLoop.stream w ts) false false)
        (cfg none none w (GridScoreLoop.totalPos 0 ts) (GridScoreLoop.totalNeg 0 ts)
          (GridScoreLoop.finalFlags (false,false) ts) [] true true):=by
  let p:=GridScoreLoop.totalPos 0 ts
  let n:=GridScoreLoop.totalNeg 0 ts
  let f:=GridScoreLoop.finalFlags (false,false) ts
  obtain ⟨t,ht,v,h₁⟩:=score_run w ts hv
  have h₂:=norm_run true w p n f v hw
  have h₃:=norm_run false w p n f none hw
  have h₄:TM2.step machine (cfg (some .done) none w p n f [] true true)=some (cfg none none w p n f [] true true):=rfl
  exact ⟨_,by omega,ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one h₄)⟩

end SharpSparseBases.Algorithm.Binary.GridPreparedScorePair

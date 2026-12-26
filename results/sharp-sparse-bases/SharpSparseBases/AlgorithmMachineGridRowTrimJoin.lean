module
public import SharpSparseBases.AlgorithmMachineGridRetainMask
public import SharpSparseBases.AlgorithmMachineGridTrimMask
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRowTrimJoin
open Turing CountedStackCompiler ConditionalTM2 StackLinker
abbrev Bank:=GridRetainMask.Bank⊕GridTrimMask.Bank
inductive Phase | retain (q:GridRetainMask.Phase) | trim (q:GridTrimMask.Phase) | done
deriving DecidableEq, Fintype, Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Reg:=Option Bool
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def retainLayout:Layout GridRetainMask.Alphabet Alphabet where
  slot:=⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩
  symbols:=fun _=>Equiv.refl Bool
def trimSlot:GridTrimMask.Bank→Bank
  | .input=>.inl .out
  | k=>.inr k
def trimLayout:Layout GridTrimMask.Alphabet Alphabet where
  slot:=⟨trimSlot,by intro k l h;cases k <;> cases l <;> simp_all [trimSlot]⟩
  symbols:=fun _=>Equiv.refl Bool
def machine:Phase→Stmt
  | .retain q=>relocate retainLayout .retain (fun _=>.trim .scan) (GridRetainMask.machine q)
  | .trim q=>relocate trimLayout .trim (fun _=>.done) (GridTrimMask.machine q)
  | .done=>.halt

def owners (raw front retained quota out:List Bool):Bank→List Bool
  | .inl k=>GridRetainMask.owners raw front [] [] [] [] retained k
  | .inr .quota=>quota
  | .inr .out=>out
  | .inr _=>[]
def cfg (p:Option Phase) (r:Reg) (raw front retained quota out:List Bool):Cfg:=
  ⟨p,r,owners raw front retained quota out⟩

theorem stack_calls (q:Phase):stackCalls (machine q)≤5:=by
  cases q with
  | retain q=>simp only [machine,relocate_calls];exact (GridRetainMask.stack_calls q).trans (by decide)
  | trim q=>simp only [machine,relocate_calls];exact GridTrimMask.stack_calls q
  | done=>simp [machine,stackCalls]

theorem retain_run (n T:ℕ) (hn:0<n) (rows:List (List Bool)) (hrow:∀r∈rows,r.length=n) (hne:rows≠[]):
    Ticks (TM2.step machine) (4*rows.flatten.length+(rows.length-1)*(n+2)+2*n+7)
      (cfg (some (.retain .scan)) none rows.flatten (GridRetainMask.tokens n) [] (GridTrimMask.tokens T) [])
      (cfg (some (.trim .scan)) none rows.flatten (GridRetainMask.tokens n)
        (GridRetainMask.retainBlocks (GridRetainMask.tokens n) rows) (GridTrimMask.tokens T) []) := by
  have hc:=GridRetainMask.encoded_retain n hn rows hrow hne
  have hb:Related retainLayout .retain (fun _=>.trim .scan)
      (GridRetainMask.cfg (some .scan) none rows.flatten (GridRetainMask.tokens n) [] [] [] [] [])
      (cfg (some (.retain .scan)) none rows.flatten (GridRetainMask.tokens n) [] (GridTrimMask.tokens T) []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change (GridRetainMask.owners rows.flatten (GridRetainMask.tokens n) [] [] [] [] [] k).map id=_
    simp [GridRetainMask.cfg]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run retainLayout .retain (fun _=>.trim .scan) GridRetainMask.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some (.trim .scan)) none rows.flatten (GridRetainMask.tokens n)
        (GridRetainMask.retainBlocks (GridRetainMask.tokens n) rows) (GridTrimMask.tokens T) []:=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some (.trim .scan) at hq
    change r=none at hr
    subst q;subst r
    congr 1
    funext k
    cases k with
    | inl k=>
      have hh:=congrFun hproj k
      simp [project,retainLayout,GridRetainMask.cfg] at hh
      exact hh
    | inr k=>
      have hh:=hf (.inr k) (fun _=>by simp [retainLayout])
      cases k <;> exact hh
  exact he ▸ hz

theorem trim_run (raw front retained:List Bool) (T:ℕ):
    Ticks (TM2.step machine) (3*retained.length+(T-GridTrimMask.remaining T retained)+5)
      (cfg (some (.trim .scan)) none raw front retained (GridTrimMask.tokens T) [])
      (cfg (some .done) none raw front retained (GridTrimMask.tokens T) (GridTrimMask.mask T retained)) := by
  have hc:=GridTrimMask.encoded_trim T retained
  have hb:Related trimLayout .trim (fun _=>.done)
      (GridTrimMask.cfg (some .scan) none retained (GridTrimMask.tokens T) [] [] [] [])
      (cfg (some (.trim .scan)) none raw front retained (GridTrimMask.tokens T) []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    cases k <;> simp [project,trimLayout,trimSlot,cfg,owners,GridTrimMask.cfg,GridTrimMask.owners,GridRetainMask.owners]
  obtain ⟨z,hz,hr,hf⟩:=relocate_run trimLayout .trim (fun _=>.done) GridTrimMask.machine machine (fun _=>rfl) hc hb
  have he:z=cfg (some .done) none raw front retained (GridTrimMask.tokens T) (GridTrimMask.mask T retained):=by
    rcases z with ⟨q,r,st⟩
    obtain ⟨hq,hr,hproj⟩:=hr
    change q=some .done at hq
    change r=none at hr
    subst q;subst r
    congr 1
    funext k
    have hs (c:GridTrimMask.Bank):st (trimSlot c)=GridTrimMask.owners retained (GridTrimMask.tokens T)
      [] [] [] (GridTrimMask.mask T retained) c:=by
      have hh:=congrFun hproj c
      simp [project,trimLayout,GridTrimMask.cfg] at hh
      exact hh
    cases k with
    | inl k=>
      cases k with
      | out=>exact hs .input
      | input|front|back|saved|revMask|reset=>exact hf _ (fun c=>by cases c <;> simp [trimLayout,trimSlot])
    | inr k=>
      cases k with
      | input=>exact hf _ (fun c=>by cases c <;> simp [trimLayout,trimSlot])
      | quota=>exact hs .quota
      | spent=>exact hs .spent
      | saved=>exact hs .saved
      | temp=>exact hs .temp
      | out=>exact hs .out
  exact he ▸ hz

theorem encoded_row_trim (n T:ℕ) (hn:0<n) (rows:List (List Bool)) (hrow:∀r∈rows,r.length=n) (hne:rows≠[]):
    let retained:=GridRetainMask.retainBlocks (GridRetainMask.tokens n) rows
    ∃ t≤7*rows.flatten.length+(rows.length-1)*(n+2)+2*n+T+13,
      Ticks (TM2.step machine) t
      (cfg (some (.retain .scan)) none rows.flatten (GridRetainMask.tokens n) [] (GridTrimMask.tokens T) [])
      (cfg none none rows.flatten (GridRetainMask.tokens n) retained (GridTrimMask.tokens T) (GridTrimMask.mask T retained)) := by
  dsimp only
  let retained:=GridRetainMask.retainBlocks (GridRetainMask.tokens n) rows
  have h₁:=retain_run n T hn rows hrow hne
  have h₂:=trim_run rows.flatten (GridRetainMask.tokens n) retained T
  have h₃:TM2.step machine (cfg (some .done) none rows.flatten (GridRetainMask.tokens n) retained (GridTrimMask.tokens T) (GridTrimMask.mask T retained))=
      some (cfg none none rows.flatten (GridRetainMask.tokens n) retained (GridTrimMask.tokens T) (GridTrimMask.mask T retained)):=rfl
  have hlen:retained.length=rows.flatten.length:=by
    exact GridRetainMask.retainBlocks_length _ _ (by simpa [GridRetainMask.tokens] using hrow)
  refine ⟨_,?_,ticks_join (ticks_join h₁ h₂) (ticks_one h₃)⟩
  rw [hlen]
  omega

end SharpSparseBases.Algorithm.Binary.GridRowTrimJoin

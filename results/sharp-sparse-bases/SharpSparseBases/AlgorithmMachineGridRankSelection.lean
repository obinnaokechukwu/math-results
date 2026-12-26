module
public import SharpSparseBases.AlgorithmMachineUnaryRecordLookup

/-! Actual chosen-grid coordinate value extraction. Each independent
axis is a literal unary rank record list, and the odometer supplies
its current unary index. The lookup physically restores both input
owners. All selected rank words are emitted in distinct owners. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRankSelection
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank (H:ℕ) | index (i:Fin H) | axis (i:Fin H) | rank (i:Fin H) | used | saved
 deriving DecidableEq, Repr, Fintype
inductive Phase (H:ℕ) | read (i:Fin H) (p:UnaryRecordLookup.Phase) | done
 deriving DecidableEq, Repr, Fintype
abbrev Alphabet {H:ℕ} (_:Bank H):=Bool
abbrev Reg:=Option Bool
abbrev Stmt (H:ℕ):=TM2.Stmt (Alphabet (H:=H)) (Phase H) Reg
abbrev Cfg (H:ℕ):=TM2.Cfg (Alphabet (H:=H)) (Phase H) Reg
def slot {H:ℕ} (i:Fin H) : UnaryRecordLookup.Bank→Bank H
 | .index=>.index i | .stream=>.axis i | .out=>.rank i | .used=>.used | .saved=>.saved
def layout {H:ℕ} (i:Fin H):Layout UnaryRecordLookup.Alphabet (Alphabet (H:=H)):=⟨⟨slot i,by intro k l h;cases k <;> cases l <;> simp_all [slot]⟩,fun _=>Equiv.refl Bool⟩
def next {H:ℕ} (i:Fin H):Phase H:=if h:i.val+1<H then .read ⟨i.val+1,h⟩ .skip else .done
def machine {H:ℕ}:Phase H→Stmt H
 | .read i p=>relocate (layout i) (Phase.read i) (fun _=>next i) (UnaryRecordLookup.machine p)
 | .done=>.halt

def owners {H:ℕ} (idx:Fin H→ℕ) (axes:Fin H→List ℕ) (rank:Fin H→List Bool):Bank H→List Bool
 | .index i=>RowLookup.tokens (idx i) | .axis i=>UnaryRecordLookup.wire (axes i) | .rank i=>rank i | .used | .saved=>[]
def cfg {H:ℕ} (p:Phase H) (idx:Fin H→ℕ) (axes:Fin H→List ℕ) (rank:Fin H→List Bool):Cfg H:=⟨some p,none,owners idx axes rank⟩
def selected {H:ℕ} (idx:Fin H→ℕ) (axes:Fin H→List ℕ) (h:∀ i,idx i<(axes i).length) (i:Fin H):ℕ:=(axes i)[idx i]'(h i)
def price {H:ℕ} (idx:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀ i,idx i<(axes i).length) (i:Fin H):ℕ:=
  UnaryRecordLookup.price ((axes i).take (idx i)) (selected idx axes hv i)
theorem stack_calls {H:ℕ} (p:Phase H):stackCalls (machine p)≤3:=by
  cases p with
  | read i p=>rw [machine,relocate_calls];exact UnaryRecordLookup.stack_calls p
  | done=>simp [machine,stackCalls]

set_option linter.unusedSimpArgs false in
theorem one {H:ℕ} (idx:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀ i,idx i<(axes i).length) (i:Fin H)
    (rank:Fin H→List Bool) (he:rank i=[]):
    Ticks (TM2.step machine) (price idx axes hv i)
      (cfg (.read i .skip) idx axes rank)
      (cfg (next i) idx axes (Function.update rank i (RowLookup.tokens (selected idx axes hv i)))) := by
  let pre:=(axes i).take (idx i)
  let y:=selected idx axes hv i
  let tail:=(axes i).drop (idx i+1)
  have hpre:pre.length=idx i:=by simp [pre,Nat.min_eq_left (hv i).le]
  have hs:axes i=pre++y::tail:=by
    have h:=List.drop_eq_getElem_cons (hv i)
    rw [←List.take_append_drop (idx i) (axes i),h]
    rfl
  have hd:=UnaryRecordLookup.encoded pre y tail none
  have hr:Related (layout i) (Phase.read i) (fun _=>next i)
      (UnaryRecordLookup.cfg .skip none (RowLookup.tokens pre.length) [] (UnaryRecordLookup.wire (pre++y::tail)) [] [])
      (cfg (.read i .skip) idx axes rank):=by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,layout,slot,cfg,owners,UnaryRecordLookup.cfg,UnaryRecordLookup.owners,hpre,←hs,he]
  obtain ⟨s,h,hv',hf⟩:=halt_to_next (layout i) (Phase.read i) (fun _=>next i)
    UnaryRecordLookup.machine machine (fun _=>rfl) hd hr
  change ∀ j,(∀ k,j≠(layout i).slot k)→s j=(cfg (.read i .skip) idx axes rank).stk j at hf
  have hg (k:UnaryRecordLookup.Bank):s (slot i k)=UnaryRecordLookup.owners (RowLookup.tokens pre.length) [] (UnaryRecordLookup.wire (pre++y::tail)) [] (RowLookup.tokens y) k:=by
    have hh:=congrFun hv' k;change (s (slot i k)).map id=_ at hh;rw [List.map_id] at hh;exact hh
  have hm:s=owners idx axes (Function.update rank i (RowLookup.tokens y)):=by
    funext k
    cases k with
    | index j=>
      by_cases hj:j=i
      · subst j;simpa [slot,UnaryRecordLookup.owners,owners,hpre] using hg .index
      · have hh:=hf (.index j) (by intro z;cases z <;> simp [layout,slot,hj]);exact hh
    | axis j=>
      by_cases hj:j=i
      · subst j;simpa [slot,UnaryRecordLookup.owners,owners,←hs] using hg .stream
      · have hh:=hf (.axis j) (by intro z;cases z <;> simp [layout,slot,hj]);exact hh
    | rank j=>
      by_cases hj:j=i
      · subst j;simpa [slot,UnaryRecordLookup.owners,owners] using hg .out
      · have hh:=hf (.rank j) (by intro z;cases z <;> simp [layout,slot,hj]);simpa [cfg,owners,Function.update_of_ne hj] using hh
    | used=>exact hg .used
    | saved=>exact hg .saved
  subst s
  exact h

def fillFrom {H:ℕ} (i:Fin H) (idx:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀ i,idx i<(axes i).length) (rank:Fin H→List Bool):Fin H→List Bool:=
  fun j=>if i.val≤j.val then RowLookup.tokens (selected idx axes hv j) else rank j

def suffixPrice {H:ℕ} (i:Fin H) (idx:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀ i,idx i<(axes i).length):ℕ:=
  price idx axes hv i+(if h:i.val+1<H then suffixPrice ⟨i.val+1,h⟩ idx axes hv else 0)
termination_by H-i.val
decreasing_by omega

theorem run_from {H:ℕ} (i:Fin H) (idx:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀ i,idx i<(axes i).length)
    (rank:Fin H→List Bool) (he:∀ j, i.val ≤ j.val → rank j = []):
    Ticks (TM2.step machine) (suffixPrice i idx axes hv)
      (cfg (.read i .skip) idx axes rank) (cfg .done idx axes (fillFrom i idx axes hv rank)) := by
  have h1:=one idx axes hv i rank (he i le_rfl)
  let rank':=Function.update rank i (RowLookup.tokens (selected idx axes hv i))
  rw [suffixPrice]
  by_cases h:i.val+1<H
  · simp only [h,dite_true]
    let j:Fin H:=⟨i.val+1,h⟩
    have hn:next i=.read j .skip:=by simp [next,h,j]
    rw [hn] at h1
    have hkfill:∀ k, j.val ≤ k.val → rank' k = []:=by
      intro k hk
      have hk':k≠i:=by intro hh;subst k;dsimp [j] at hk;omega
      change Function.update rank i (RowLookup.tokens (selected idx axes hv i)) k=[];rw [Function.update_of_ne hk']
      exact he k (by dsimp [j] at hk;omega)
    have h2:=run_from j idx axes hv rank' hkfill
    have hm:fillFrom j idx axes hv rank'=fillFrom i idx axes hv rank:=by
      funext k
      by_cases hk:k=i
      · subst k;simp [fillFrom,j,rank']
      · have hval:k.val≠i.val:=by intro e;exact hk (Fin.ext e)
        by_cases hki:i.val≤k.val
        · have hh:j.val≤k.val:=by dsimp [j];omega
          simp [fillFrom,hh,hki]
        · have hh:¬j.val≤k.val:=by dsimp [j];omega
          simp [fillFrom,hh,hki,rank',Function.update_of_ne hk]
    rw [hm] at h2
    exact ticks_join h1 h2
  · simp only [h,dite_false,Nat.add_zero]
    have hn:next i=.done:=by simp [next,h]
    rw [hn] at h1
    have hm:rank'=fillFrom i idx axes hv rank:=by
      funext k
      by_cases hk:k=i
      · subst k;simp [fillFrom,rank']
      · have hval:k.val≠i.val:=by intro e;exact hk (Fin.ext e)
        have hki:¬i.val≤k.val:=by have ht:=k.isLt;omega
        simp [fillFrom,hki,rank',Function.update_of_ne hk]
    change Ticks _ _ _ (cfg .done idx axes rank') at h1
    rw [hm] at h1
    exact h1
termination_by H-i.val
decreasing_by omega

theorem encoded {H:ℕ} (hH:0<H) (idx:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀ i,idx i<(axes i).length):
    Ticks (TM2.step machine) (suffixPrice ⟨0,hH⟩ idx axes hv+1)
      (cfg (.read ⟨0,hH⟩ .skip) idx axes (fun _=>[]))
      ⟨none,none,owners idx axes (fun i=>RowLookup.tokens (selected idx axes hv i))⟩ := by
  have h:=run_from ⟨0,hH⟩ idx axes hv (fun _=>[]) (by simp)
  have hm:fillFrom (⟨0,hH⟩:Fin H) idx axes hv (fun _=>[])=fun i=>RowLookup.tokens (selected idx axes hv i):=by funext i;simp [fillFrom]
  rw [hm] at h
  exact ticks_join h (ticks_one rfl)
end SharpSparseBases.Algorithm.Binary.GridRankSelection

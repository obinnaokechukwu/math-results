module
public import SharpSparseBases.AlgorithmMachineHistogramBump
public import SharpSparseBases.AlgorithmMachinePrefixRankAppend

/-! Actual selected prefix ranks to multiplicity counters, not a bitmap:
each occurrence physically adds one token to the indexed counter. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PrefixHistogram
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | prefixWire | set (b:HistogramBump.Bank) deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | next | index | set (p:HistogramBump.Phase) | done | error deriving DecidableEq,Repr,Fintype
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def layout:Layout HistogramBump.Alphabet Alphabet:=⟨⟨Bank.set,fun _ _ h=>Bank.set.inj h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .next=>.pop .prefixWire (fun _ x=>x) (.goto fun | some true=>.index | some false=>.done | none=>.error)
  | .index=>.pop .prefixWire (fun _ x=>x) (.branch (fun x=>x=some false)
      (.push (.set .index) (fun _=>false) (go .index))
      (.goto fun | some true=>.set .index | _=>.error))
  | .set p=>relocate layout Phase.set (fun _=>.next) (HistogramBump.machine p)
  | .done | .error=>.halt
def owners (wire i table saved:List Bool):Bank→List Bool
  | .prefixWire=>wire | .set b=>HistogramBump.owners i table saved b
def cfg (p:Phase) (r:Reg) (wire i table saved:List Bool):Cfg:=⟨some p,r,owners wire i table saved⟩
def input (pre:List ℕ) (N:ℕ):Cfg:=cfg .next none (PrefixRankAppend.wire pre) [] (HistogramBump.wire (List.replicate N 0)) []
def output (cs:List ℕ):Cfg:=⟨none,some false,owners [] [] (HistogramBump.wire cs) []⟩
def counts (cs pre:List ℕ):List ℕ:=pre.foldl HistogramBump.bump cs
def histogram (N:ℕ) (pre:List ℕ):List ℕ:=counts (List.replicate N 0) pre
theorem counts_length (cs pre:List ℕ):(counts cs pre).length=cs.length := by
  induction pre generalizing cs with
  | nil=>rfl
  | cons a pre ih=>
    change (counts (HistogramBump.bump cs a) pre).length=cs.length
    rw [ih,HistogramBump.bump_length]
theorem stack_calls (p:Phase):stackCalls (machine p)≤2:=by
  cases p with
  | set p=>rw [machine,relocate_calls];exact HistogramBump.stack_calls p
  | _=>decide

set_option linter.unusedSimpArgs false in
theorem parse_rank (j saved:ℕ) (wire table:List Bool) (r:Reg):
    Ticks (TM2.step machine) (j+1) (cfg .index r (List.replicate j false++true::wire) (List.replicate saved false) table [])
      (cfg (.set .index) (some true) wire (List.replicate (saved+j) false) table []) := by
  induction j generalizing saved r with
  | zero=>
    exact ticks_one (by simp [machine,cfg,owners,HistogramBump.owners,TM2.step,TM2.stepAux,go,Function.update];funext k;cases k <;> rfl)
  | succ j ih=>
    have h:TM2.step machine (cfg .index r (false::(List.replicate j false++true::wire)) (List.replicate saved false) table [])=
      some (cfg .index (some false) (List.replicate j false++true::wire) (List.replicate (saved+1) false) table []):=by
      simp [machine,cfg,owners,HistogramBump.owners,TM2.step,TM2.stepAux,go,Function.update,List.replicate_succ]
      funext k;cases k with
      | prefixWire=>rfl
      | set k=>cases k <;> rfl
    simpa [List.replicate_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Ticks.cons h (ih (saved+1) (some false))

theorem set_rank (j:ℕ) (wire:List Bool) (cs:List ℕ) (hj:j<cs.length):
    Ticks (TM2.step machine) (j+2*(HistogramBump.wire (cs.take j)).length+3)
      (cfg (.set .index) (some true) wire (List.replicate j false) (HistogramBump.wire cs) [])
      (cfg .next none wire [] (HistogramBump.wire (HistogramBump.bump cs j)) []) := by
  have hr:Related layout Phase.set (fun _=>.next) (HistogramBump.cfg .index (some true) (List.replicate j false) (HistogramBump.wire cs) [])
      (cfg (.set .index) (some true) wire (List.replicate j false) (HistogramBump.wire cs) []) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=HistogramBump.owners (List.replicate j false) (HistogramBump.wire cs) [] k
    simp only [List.map_id];cases k <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next layout Phase.set (fun _=>.next)
    HistogramBump.machine machine (fun _=>rfl) (HistogramBump.encoded cs j hj (some true)) hr
  have he:u=owners wire [] (HistogramBump.wire (HistogramBump.bump cs j)) []:=by
    funext k;cases k with
    | prefixWire=>exact hf _ (by intro b e;cases e)
    | set k=>have h:=congrFun hp k;change (u (.set k)).map id=_ at h;simpa [owners] using h
  rw [he] at hu
  exact hu

def scanPrice (cs pre:List ℕ):ℕ:=
  match pre with
  | []=>2
  | j::pre=>1+(j+1)+(j+2*(HistogramBump.wire (cs.take j)).length+3)+scanPrice (HistogramBump.bump cs j) pre
set_option linter.unusedSimpArgs false in
theorem scan (pre cs:List ℕ) (r:Reg) (h:∀ j∈pre,j<cs.length):
    Ticks (TM2.step machine) (scanPrice cs pre)
      (cfg .next r (PrefixRankAppend.wire pre) [] (HistogramBump.wire cs) []) (output (counts cs pre)) := by
  induction pre generalizing cs r with
  | nil=>
    have h1 : TM2.step machine (cfg .next r [false] [] (HistogramBump.wire cs) [])=
        some (cfg .done (some false) [] [] (HistogramBump.wire cs) []) := by
      simp [machine,cfg,owners,TM2.step,TM2.stepAux,Function.update];funext k;cases k <;> rfl
    exact .cons h1 (.cons rfl (.nil _))
  | cons j pre ih=>
    let wire:=PrefixRankAppend.wire pre
    have h1:TM2.step machine (cfg .next r (true::(List.replicate j false++true::wire)) [] (HistogramBump.wire cs) [])=
        some (cfg .index (some true) (List.replicate j false++true::wire) [] (HistogramBump.wire cs) []) := by
      simp [machine,cfg,owners,TM2.step,TM2.stepAux,Function.update];funext k;cases k <;> rfl
    have h2:=parse_rank j 0 wire (HistogramBump.wire cs) (some true)
    simp only [Nat.zero_add,List.replicate_zero] at h2
    have h3:=set_rank j wire cs (h j (by simp))
    have h4:=ih (HistogramBump.bump cs j) none (by intro a ha;rw [HistogramBump.bump_length];exact h a (by simp [ha]))
    have H:=ticks_join (ticks_join (ticks_join (ticks_one h1) h2) h3) h4
    simpa [wire,PrefixRankAppend.wire,Recount.addrWire,scanPrice,counts,List.append_assoc] using H

theorem bump_value (cs : List ℕ) (j a : ℕ) (ha : a<cs.length) :
    (HistogramBump.bump cs j)[a]?=some (cs[a]+if a=j then 1 else 0) := by
  induction cs generalizing j a with
  | nil=>simp at ha
  | cons c cs ih=>
    cases j <;> cases a <;> simp_all [HistogramBump.bump]
    apply ih
theorem count_value (cs pre:List ℕ) (a:ℕ) (ha:a<cs.length) :
    (counts cs pre)[a]?=some (cs[a]+pre.count a) := by
  induction pre generalizing cs with
  | nil=>simp [counts,List.getElem?_eq_getElem ha]
  | cons j pre ih=>
    have hj : a<(HistogramBump.bump cs j).length:=by rw [HistogramBump.bump_length];exact ha
    have h:=ih (HistogramBump.bump cs j) hj
    have hb:=bump_value cs j a ha
    rw [List.getElem?_eq_getElem hj] at hb
    simp only [Option.some.injEq] at hb
    rw [hb] at h
    change (counts (HistogramBump.bump cs j) pre)[a]?=some (cs[a]+(j::pre).count a)
    rw [h]
    congr 1
    rw [List.count_cons]
    by_cases e:a=j
    · subst j;simp;omega
    · have en:j≠a:=Ne.symm e
      simp [e,en]

theorem histogram_value (N : ℕ) (pre : List ℕ) (a : ℕ) (ha : a<N) :
    (histogram N pre)[a]?=some (pre.count a) := by
  have h:=count_value (List.replicate N 0) pre a (by simpa using ha)
  simpa [histogram,List.getElem_replicate] using h
theorem encoded_histogram (pre : List ℕ) (N : ℕ) (h : ∀ a∈pre,a<N) :
    Ticks (TM2.step machine) (scanPrice (List.replicate N 0) pre)
      (input pre N) (output (histogram N pre)) := by
  exact scan pre (List.replicate N 0) none (by simpa using h)

end SharpSparseBases.Algorithm.Binary.PrefixHistogram

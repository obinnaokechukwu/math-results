module
public import SharpSparseBases.AlgorithmMachineGreedyRowsSourceTape
public import SharpSparseBases.AlgorithmMachinePrefixMaskSource
public import SharpSparseBases.AlgorithmMachineBoxConcat

/-! Actual selected prefix to trial label bitmap: prefix mask output
is precisely the dense greedy worker sample owner; its selected row
mask, literal middle mask and same sample mask are physically
concatenated into one trial box. No computed row or last mask supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GreedyBox
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
set_option synthInstance.maxSize 1000
inductive Bank | greedy (b:GreedyRows.Bank) | pre | index | prefixSaved | middle | concatTemp | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | mask (p:PrefixMask.Phase) | reset | greedy (p:GreedyRows.Phase) | concat (p:BoxConcat.Phase) | done
deriving DecidableEq, Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def sampleBank:GreedyRows.Bank:=.row (.site .selected)
def maskSlot:PrefixMask.Bank→Bank
  | .prefixWire=>.pre
  | .set .index=>.index
  | .set .saved=>.prefixSaved
  | .set .mask=>.greedy sampleBank
def maskLayout:Layout PrefixMask.Alphabet Alphabet:=
  ⟨⟨maskSlot,by
    intro a b h
    cases a with
    | prefixWire=>cases b with
      | prefixWire=>rfl
      | set b=>cases b <;> cases h
    | set a=>cases b with
      | prefixWire=>cases a <;> cases h
      | set b=>cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def greedyLayout:Layout GreedyRows.Alphabet Alphabet:=
  ⟨⟨Bank.greedy,fun _ _ h=>Bank.greedy.inj h⟩,fun _=>Equiv.refl Bool⟩
def concatSlot:BoxConcat.Bank→Bank
  | .part i=>![.greedy .selected,.middle,.greedy sampleBank] i
  | .temp=>.concatTemp | .out=>.out
def concatLayout:Layout BoxConcat.Alphabet Alphabet:=
  ⟨⟨concatSlot,by intro a b h;cases a with
    | part i=>cases b with
      | part j=>fin_cases i <;> fin_cases j <;> first | rfl | cases h
      | _=>fin_cases i <;> cases h
    | _=>cases b <;> first | rfl | cases h | (rename_i i;fin_cases i <;> cases h)⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .mask p=>relocate maskLayout Phase.mask (fun _=>.reset) (PrefixMask.machine p)
  | .reset=>.load (fun _=>none) (.goto fun _=>.greedy .next)
  | .greedy p=>relocate greedyLayout Phase.greedy (fun _=>.concat (.take 2 .move)) (GreedyRows.machine p)
  | .concat p=>relocate concatLayout Phase.concat (fun _=>.done) (BoxConcat.machine p)
  | .done=>.halt
def owners (g:GreedyRows.Bank→List Bool) (pre middle out:List Bool):∀ k:Bank,List (Alphabet k)
  | .greedy b=>g b | .pre=>pre | .middle=>middle | .out=>out
  | .index | .prefixSaved | .concatTemp=>[]
def cfg (p:Option Phase) (r:Register) (g:GreedyRows.Bank→List Bool) (pre mid out:List Bool):Cfg:=⟨p,r,owners g pre mid out⟩
def input (R C N t:ℕ) (I marks:List Bool) (pre:List ℕ) (mid:List Bool):Cfg:=
  cfg (some (.mask .next)) none (GreedyRows.input R C N t I marks (List.replicate N false)).stk (PrefixRankAppend.wire pre) mid []
def output (R C N t:ℕ) (I marks covered row mid last:List Bool):Cfg:=
  cfg none none (GreedyRows.output R (R*C) N C t I marks [] covered []).stk [] [] (row++mid++last)
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | mask p=>rw [machine,relocate_calls];exact (PrefixMask.stack_calls p).trans (by decide)
  | reset=>decide
  | greedy p=>rw [machine,relocate_calls];exact GreedyRows.stack_calls p
  | concat p=>rw [machine,relocate_calls];exact (BoxConcat.stack_calls p).trans (by decide)
  | done=>decide

theorem mask_stage (R C N t:ℕ) (I marks:List Bool) (pre:List ℕ) (mid:List Bool)
    (h:∀ j∈pre,j<N):
    Ticks (TM2.step machine) ((pre.map (fun j=>4*j+6)).sum+3)
      (input R C N t I marks pre mid)
      (cfg (some (.greedy .next)) none
        (GreedyRows.input R C N t I marks (PrefixMask.writeRanks (List.replicate N false) pre)).stk [] mid []) := by
  let sel:=PrefixMask.writeRanks (List.replicate N false) pre
  let g0:=(GreedyRows.input R C N t I marks (List.replicate N false)).stk
  let g1:=(GreedyRows.input R C N t I marks sel).stk
  have hr:Related maskLayout Phase.mask (fun _=>.reset)
      (PrefixMask.input pre N) (input R C N t I marks pre mid) := by
    refine ⟨rfl,rfl,?_⟩;funext k
    change List.map id (owners g0 (PrefixRankAppend.wire pre) mid [] (maskSlot k))=_
    simp only [List.map_id_fun,id_eq]
    cases k with
    | prefixWire=>rfl
    | set b=>cases b <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next maskLayout Phase.mask (fun _=>.reset)
    PrefixMask.machine machine (fun _=>rfl) (PrefixMask.encoded pre N h) hr
  have he:u=owners g1 [] mid []:=by
    funext k
    by_cases hk:∃ b,k=maskSlot b
    · obtain ⟨b,rfl⟩:=hk
      have h:=congrFun hp b
      change (u (maskSlot b)).map id=PrefixMask.owners [] [] sel [] b at h
      simp only [List.map_id_fun,id_eq] at h
      cases b with
      | prefixWire=>exact h
      | set b=>cases b <;> exact h
    · rw [hf _ (fun b e=>hk ⟨b,e⟩)]
      cases k with
      | greedy b=>cases b with
        | row b=>cases b with
          | site b=>cases b with
            | read side b=>cases side <;> rfl
            | selected=>exact False.elim (hk ⟨.set .mask,rfl⟩)
            | saved=>rfl
          | _=>rfl
        | _=>rfl
      | pre=>exact False.elim (hk ⟨.prefixWire,rfl⟩)
      | index=>exact False.elim (hk ⟨.set .index,rfl⟩)
      | prefixSaved=>exact False.elim (hk ⟨.set .saved,rfl⟩)
      | _=>rfl
  rw [he] at hu
  have hreset:TM2.step machine (cfg (some .reset) (some false) g1 [] mid [])=
      some (cfg (some (.greedy .next)) none g1 [] mid []):=rfl
  exact (by simpa [Nat.add_assoc] using ticks_join hu (ticks_one hreset))

theorem greedy_stage (N C t:ℕ) (bs:List GreedyRows.Block) (selected mid:List Bool)
    (hs:selected.length=N) (hb:∀ b∈bs,b.1.length=N ∧ b.2.length=C ∧ ∀ m∈b.2,m.length=N):
    let R:=bs.length
    let I:=GreedyRows.flatI bs
    let M:=GreedyRows.flatM bs
    let p:=GreedyRows.scan selected t (List.replicate C false) bs
    ∃ n≤GreedyRows.polynomial R C N t,Ticks (TM2.step machine) n
      (cfg (some (.greedy .next)) none (GreedyRows.input R C N t I M selected).stk [] mid [])
      (cfg (some (.concat (.take 2 .move))) none (GreedyRows.output R (R*C) N C t I M selected p.1 p.2).stk [] mid []) := by
  intro R I M p
  have hr:Related greedyLayout Phase.greedy (fun _=>.concat (.take 2 .move))
      (GreedyRows.input R C N t I M selected)
      (cfg (some (.greedy .next)) none (GreedyRows.input R C N t I M selected).stk [] mid []) := by
    refine ⟨rfl,rfl,?_⟩;funext k
    change ((GreedyRows.input R C N t I M selected).stk k).map id=_
    simp
  obtain ⟨n,hn,ht⟩:=GreedyRows.encoded N C t bs selected hs hb
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next greedyLayout Phase.greedy (fun _=>.concat (.take 2 .move))
    GreedyRows.machine machine (fun _=>rfl) ht hr
  have he:u=owners (GreedyRows.output R (R*C) N C t I M selected p.1 p.2).stk [] mid []:=by
    funext k
    cases k with
    | greedy b=>
      have h:=congrFun hp b
      change (u (.greedy b)).map id=_ at h
      simp only [List.map_id_fun,id_eq] at h
      exact h
    | _=>exact hf _ (by intro b e;cases e)
  rw [he] at hu
  exact ⟨n,hn.trans (GreedyRows.initial_price R C N t),hu⟩

theorem concat_stage (R C N t:ℕ) (I marks covered row mid last:List Bool):
    Ticks (TM2.step machine) (2*(row.length+mid.length+last.length)+14)
      (cfg (some (.concat (.take 2 .move))) none (GreedyRows.output R (R*C) N C t I marks last covered row).stk [] mid [])
      (output R C N t I marks covered row mid last) := by
  let g:= (GreedyRows.output R (R*C) N C t I marks last covered row).stk
  have hr:Related concatLayout Phase.concat (fun _=>.done) (BoxConcat.input row mid last none)
      (cfg (some (.concat (.take 2 .move))) none g [] mid []):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change List.map id (owners g [] mid [] (concatSlot k))=_
    simp only [List.map_id_fun,id_eq]
    cases k with
    | part i=>fin_cases i <;> rfl
    | _=>rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next concatLayout Phase.concat (fun _=>.done)
    BoxConcat.machine machine (fun _=>rfl) (BoxConcat.encoded row mid last none) hr
  have he:u=(output R C N t I marks covered row mid last).stk:=by
    funext k
    by_cases hk:∃ b,k=concatSlot b
    · obtain ⟨b,rfl⟩:=hk
      have h:=congrFun hp b
      change (u (concatSlot b)).map id=BoxConcat.owners (fun _=>[]) [] (row++mid++last) b at h
      simp only [List.map_id_fun,id_eq] at h
      cases b with
      | part i=>fin_cases i <;> exact h
      | _=>exact h
    · rw [hf _ (fun b e=>hk ⟨b,e⟩)]
      cases k with
      | greedy b=>cases b with
        | selected=>exact False.elim (hk ⟨.part 0,rfl⟩)
        | row b=>cases b with
          | site b=>cases b with
            | read side b=>cases side <;> rfl
            | selected=>exact False.elim (hk ⟨.part 2,rfl⟩)
            | saved=>rfl
          | _=>rfl
        | _=>rfl
      | middle=>exact False.elim (hk ⟨.part 1,rfl⟩)
      | concatTemp=>exact False.elim (hk ⟨.temp,rfl⟩)
      | out=>exact False.elim (hk ⟨.out,rfl⟩)
      | _=>rfl
  rw [he] at hu
  have hh:TM2.step machine ⟨some .done,none,(output R C N t I marks covered row mid last).stk⟩=
    some (output R C N t I marks covered row mid last):=rfl
  exact (by simpa [Nat.add_assoc] using ticks_join hu (ticks_one hh))

def price (R C N t:ℕ) (pre:List ℕ) (M:ℕ):ℕ:=
  (pre.map (fun j=>4*j+6)).sum+3+GreedyRows.polynomial R C N t+2*(R+M+N)+14
theorem mask_length (mask:List Bool) (pre:List ℕ):
    (PrefixMask.writeRanks mask pre).length=mask.length := by
  induction pre generalizing mask with
  | nil=>rfl
  | cons j pre ih=>
    change (PrefixMask.writeRanks (mask.set j true) pre).length=mask.length
    rw [ih,List.length_set]
theorem encoded (N C t:ℕ) (bs:List GreedyRows.Block) (pre:List ℕ) (mid:List Bool)
    (hpre:∀ j∈pre,j<N) (hb:∀ b∈bs,b.1.length=N ∧ b.2.length=C ∧ ∀ m∈b.2,m.length=N):
    let R:=bs.length
    let I:=GreedyRows.flatI bs
    let M:=GreedyRows.flatM bs
    let sel:=PrefixMask.writeRanks (List.replicate N false) pre
    let p:=GreedyRows.scan sel t (List.replicate C false) bs
    ∃ n≤price R C N t pre mid.length,Ticks (TM2.step machine) n
      (input R C N t I M pre mid) (output R C N t I M p.1 p.2 mid sel) := by
  intro R I M sel p
  have hm:=mask_stage R C N t I M pre mid hpre
  have hs:sel.length=N:=by unfold sel;rw [mask_length,List.length_replicate]
  obtain ⟨n,hn,hg⟩:=greedy_stage N C t bs sel mid hs hb
  have hc:=concat_stage R C N t I M p.1 p.2 mid sel
  have hl:p.2.length=R:=GreedyRows.scan_length sel t (List.replicate C false) bs
  rw [hl,hs] at hc
  change n≤GreedyRows.polynomial R C N t at hn
  exact ⟨_,by unfold price;omega,ticks_join (ticks_join hm hg) hc⟩

end SharpSparseBases.Algorithm.Binary.GreedyBox

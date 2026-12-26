module
public import SharpSparseBases.AlgorithmMachineTwoDenseRankSource
public import SharpSparseBases.AlgorithmMachineMaskRankSet
public import SharpSparseBases.AlgorithmMachineCompactCopy
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoRankDenseRow
open Turing ConditionalTM2 StackLinker CountedStackCompiler
inductive Bank | stream | zero | idx | work | mask | saved | out
deriving DecidableEq,Fintype
inductive Phase | head | index | copy (q:CompactCopy.Phase) | set (q:MaskRankSet.Phase)
  | emit (q:ReverseMove.Phase) | done | error deriving DecidableEq,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def copySlot :CompactCopy.Bank→Bank | .source=>.zero | .work=>.work | .out=>.mask
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=⟨⟨copySlot,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def setSlot:MaskRankSet.Bank→Bank | .index=>.idx | .mask=>.mask | .saved=>.saved
def setLayout:Layout MaskRankSet.Alphabet Alphabet:=⟨⟨setSlot,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def emitSlot:ReverseMove.Bank→Bank | .word=>.mask | .out=>.out
def emitLayout:Layout ReverseMove.Alphabet Alphabet:=⟨⟨emitSlot,by intro i j h;cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
 | .head=>.pop .stream (fun _ x=>x) (.goto fun | some true=>.index | some false=>.done | _=>.error)
 | .index=>.pop .stream (fun _ x=>x) (.branch (·=some false) (.push .idx (fun _=>false) (.goto fun _=>.index))
    (.goto fun | some true=>.copy .take | _=>.error))
 | .copy q=>relocate copyLayout .copy (fun _=>.set .index) (CompactCopy.machine q)
 | .set q=>relocate setLayout .set (fun _=>.emit .move) (MaskRankSet.machine q)
 | .emit q=>relocate emitLayout .emit (fun _=>.head) (ReverseMove.machine q)
 | .done | .error=>.load (fun _=>none) .halt
def owners (stream zero idx mask out:List Bool):Bank→List Bool
 | .stream=>stream | .zero=>zero | .idx=>idx | .mask=>mask | .out=>out | _=>[]
def cfg (p:Option Phase) (r:Reg) (stream zero idx mask out:List Bool):Cfg:=⟨p,r,owners stream zero idx mask out⟩
theorem calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | copy q=>rw [machine,relocate_calls];exact CompactCopy.stack_calls q
  | set q=>rw [machine,relocate_calls];exact (MaskRankSet.stack_calls q).trans (by decide)
  | emit q=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls q).trans (by decide)
  | _=>decide
set_option linter.unusedSimpArgs false in
theorem parse_rank (j:ℕ) (tail zero idx out:List Bool) (r:Reg):
    Ticks (TM2.step machine) (j+1)
      (cfg (some .index) r (List.replicate j false++true::tail) zero idx [] out)
      (cfg (some (.copy .take)) (some true) tail zero (List.replicate j false++idx) [] out):=by
  induction j generalizing idx r with
  | zero=>apply ticks_one;simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update];funext j;cases j <;> rfl
  | succ j ih=>
    have h:TM2.step machine (cfg (some .index) r (List.replicate (j+1) false++true::tail) zero idx [] out)=
      some (cfg (some .index) (some false) (List.replicate j false++true::tail) zero (false::idx) [] out):=by
      simp [machine,TM2.step,TM2.stepAux,cfg,owners,Function.update,List.replicate_succ];funext j;cases j <;> rfl
    simpa [List.replicate_succ',List.append_assoc] using Ticks.cons h (ih (false::idx) (some false))
theorem stage {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (next:Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Reg)
    (hcode:∀ q,machine (tag q)=relocate L tag (fun _=>next) (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ Reg} {s:K→List Bool}
    {b:Cfg} {o:Bank→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,none,s⟩)
    (hb:Related L tag (fun _=>next) a b)
    (ho:project L o=s)
    (hf:∀ j,(∀ k,j≠L.slot k) → o j=b.stk j):
    Ticks (TM2.step machine) n b ⟨some next,none,o⟩:=by
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next L tag (fun _=>next) child machine hcode h hb
  have he:u=o:=by
    funext j;by_cases hj:∃ k,j=L.slot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun ho k
      rw [←h2] at h1
      have hh:=congrArg (List.map (L.symbols k)) h1
      simpa [project,List.map_map,Function.comp_def] using hh
    · rw [huf j (fun k e=>hj ⟨k,e⟩),hf j (fun k e=>hj ⟨k,e⟩)]
  subst u;exact hu
set_option linter.unusedSimpArgs false in
theorem copy_run (tail zero idx out:List Bool):
    Ticks (TM2.step machine) (2*zero.length+3)
      (cfg (some (.copy .take)) (some true) tail zero idx [] out)
      (cfg (some (.set .index)) none tail zero idx zero out):=by
  apply stage copyLayout Phase.copy (.set .index) CompactCopy.machine (fun _=>rfl) (CompactCopy.encoded_copy zero [] (some true))
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners]
  · funext k;cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.owners]
  · intro j hj;cases j with | mask=>exact False.elim (hj .out rfl) | _=>rfl
set_option linter.unusedSimpArgs false in
theorem set_run (tail zero out:List Bool) (j:ℕ) (h:j<zero.length):
    Ticks (TM2.step machine) (3*j+4)
      (cfg (some (.set .index)) none tail zero (List.replicate j false) zero out)
      (cfg (some (.emit .move)) none tail zero [] (zero.set j true) out):=by
  apply stage setLayout Phase.set (.emit .move) MaskRankSet.machine (fun _=>rfl) (MaskRankSet.encoded zero j h none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,setLayout,setSlot,cfg,owners,MaskRankSet.cfg,MaskRankSet.owners]
  · funext k;cases k <;> simp [project,setLayout,setSlot,cfg,owners,MaskRankSet.owners]
  · intro k hk;cases k with
    | idx=>exact False.elim (hk .index rfl)
    | mask=>exact False.elim (hk .mask rfl)
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem emit_run (tail zero mask out:List Bool):
    Ticks (TM2.step machine) (mask.length+2)
      (cfg (some (.emit .move)) none tail zero [] mask out)
      (cfg (some .head) none tail zero [] [] (mask.reverse++out)):=by
  apply stage emitLayout Phase.emit .head ReverseMove.machine (fun _=>rfl) (ReverseMove.encoded mask out none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,emitLayout,emitSlot,cfg,owners,ReverseMove.cfg,ReverseMove.owners]
  · funext k;cases k <;> simp [project,emitLayout,emitSlot,cfg,owners,ReverseMove.owners]
  · intro k hk;cases k with
    | mask=>exact False.elim (hk .word rfl)
    | out=>exact False.elim (hk .out rfl)
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem one (j:ℕ) (tail zero out:List Bool) (r:Reg) (hj:j<zero.length):
    Ticks (TM2.step machine) (4*j+3*zero.length+11)
      (cfg (some .head) r (Recount.addrWire j++tail) zero [] [] out)
      (cfg (some .head) none tail zero [] [] ((zero.set j true).reverse++out)):=by
  have h:TM2.step machine (cfg (some .head) r (Recount.addrWire j++tail) zero [] [] out)=
    some (cfg (some .index) (some true) (List.replicate j false++true::tail) zero [] [] out):=by
    simp [Recount.addrWire,machine,TM2.step,TM2.stepAux,cfg,owners];funext k;cases k <;> rfl
  have h2:=parse_rank j tail zero [] out (some true)
  simp only [List.append_nil] at h2
  have h3:=copy_run tail zero (List.replicate j false) out
  have h4:=set_run tail zero out j hj
  have h5:=emit_run tail zero (zero.set j true) out
  rw [List.length_set] at h5
  convert ticks_join (ticks_one h) (ticks_join h2 (ticks_join h3 (ticks_join h4 h5))) using 1;omega
set_option linter.unusedSimpArgs false in
theorem finish (zero out:List Bool) (r:Reg):
    Ticks (TM2.step machine) 2 (cfg (some .head) r [false] zero [] [] out) (cfg none none [] zero [] [] out):=by
  have h:TM2.step machine (cfg (some .head) r [false] zero [] [] out)=some (cfg (some .done) (some false) [] zero [] [] out):=by
    simp [machine,TM2.step,TM2.stepAux,cfg,owners];funext k;cases k <;> rfl
  exact ticks_join (ticks_one h) (ticks_one rfl)
theorem row (xs:List ℕ) (zero out:List Bool) (r:Reg) (h:∀j∈xs,j<zero.length):
    ∃ n≤xs.length*(7*zero.length+11)+2,Ticks (TM2.step machine) n
      (cfg (some .head) r (PrefixRankAppend.wire xs) zero [] [] out)
      (cfg none none [] zero [] [] ((xs.flatMap (fun j=>zero.set j true)).reverse++out)):=by
  induction xs generalizing r out with
  | nil=>exact ⟨2,by simp,by simpa [PrefixRankAppend.wire] using finish zero out r⟩
  | cons j xs ih=>
    have hj:=h j (by simp)
    have h1:=one j (PrefixRankAppend.wire xs) zero out r hj
    obtain ⟨n,hn,h2⟩:=ih ((zero.set j true).reverse++out) none (fun k hk=>h k (by simp [hk]))
    refine ⟨4*j+3*zero.length+11+n,?_,?_⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul];omega
    · simpa [PrefixRankAppend.wire,List.flatMap_cons,List.reverse_append,List.append_assoc] using ticks_join h1 h2
end SharpSparseBases.Algorithm.Binary.TwoRankDenseRow

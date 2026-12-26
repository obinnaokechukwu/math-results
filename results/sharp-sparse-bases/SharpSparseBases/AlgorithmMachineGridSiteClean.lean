module
public import SharpSparseBases.AlgorithmMachineGridSiteEval
public import SharpSparseBases.AlgorithmMachineLocalRouteDrain

/-! Actual site query followed by charged physical mark/bit archival and
cleanup. All original input owners are restored for the next odometer
state; no free reset of selected ranks or singleton-membership scratch. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSiteClean
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank (H:ℕ) | site (k:GridSiteEval.Bank H) | revMarks | revHit | clearWork
deriving DecidableEq, Repr, Fintype
inductive Phase (H:ℕ) | site (p:GridSiteEval.Phase H) | moveMarks | moveHit | clear (p:LocalRouteDrain.Phase (H+2)) | done
deriving DecidableEq, Repr
abbrev Alphabet {H:ℕ} (_:Bank H):=Bool
abbrev Reg:=Option Bool
abbrev Stmt (H:ℕ):=TM2.Stmt (Alphabet (H:=H)) (Phase H) Reg
abbrev Cfg (H:ℕ):=TM2.Cfg (Alphabet (H:=H)) (Phase H) Reg
def marksBank {H:ℕ}:GridSiteEval.Bank H:=.marks (.read (.read .marks))
def hitBank {H:ℕ}:GridSiteEval.Bank H:=.hit .out
def zeroBank {H:ℕ}:GridSiteEval.Bank H:=.marks (.read .zero)
def rowBank {H:ℕ}:GridSiteEval.Bank H:=.marks (.read (.read (.read .data)))
def clearBank (H:ℕ):Fin (H+2)→GridSiteEval.Bank H:=Fin.addCases (fun i=>.select (.rank i)) (fun j=>if j=0 then zeroBank else rowBank)
theorem clearBank_inj (H:ℕ):Function.Injective (clearBank H):=by
  intro i
  refine Fin.addCases (fun a=>?_) (fun a=>?_) i
  · intro j
    refine Fin.addCases (fun b=>?_) (fun b=>?_) j
    · intro h;simp [clearBank] at h;rw [h]
    · intro h;fin_cases b <;> simp [clearBank,zeroBank,rowBank] at h
  · intro j
    refine Fin.addCases (fun b=>?_) (fun b=>?_) j
    · intro h;fin_cases a <;> simp [clearBank,zeroBank,rowBank] at h
    · intro h;fin_cases a <;> fin_cases b <;> simp [clearBank,zeroBank,rowBank] at *
def siteLayout (H:ℕ):Layout (GridSiteEval.Alphabet (H:=H)) (Alphabet (H:=H)):=⟨⟨Bank.site,fun _ _ h=>Bank.site.inj h⟩,fun _=>Equiv.refl Bool⟩
def clearSlot {H:ℕ}:LocalRouteDrain.Bank 0 (H+2)→Bank H
 | .source j=>Fin.elim0 j | .dest j=>.site (clearBank H j) | .work=>.clearWork
def clearLayout (H:ℕ):Layout (LocalRouteDrain.Alphabet (S:=0) (D:=H+2)) (Alphabet (H:=H)):=
 ⟨⟨clearSlot,by
   intro k l h
   cases k with
   | source j=>exact Fin.elim0 j
   | dest k=>cases l with
     | source j=>exact Fin.elim0 j
     | dest l=>exact congrArg LocalRouteCopy.Bank.dest (clearBank_inj H (Bank.site.inj h))
     | work=>cases h
   | work=>cases l with
     | source j=>exact Fin.elim0 j
     | dest l=>cases h
     | work=>rfl⟩,fun _=>Equiv.refl Bool⟩
def pop {H:ℕ} (k:Bank H) (p:Stmt H):Stmt H:=.pop k (fun _ x=>x) p
def put {H:ℕ} (k:Bank H) (p:Stmt H):Stmt H:=.push k (fun r=>r.getD false) p
def go {H:ℕ} (p:Phase H):Stmt H:=.goto fun _=>p
def machine {H:ℕ} (hH:0<H):Phase H→Stmt H
 | .site p=>relocate (siteLayout H) Phase.site (fun _=>.moveMarks) (GridSiteEval.machine hH p)
 | .moveMarks=>pop (.site marksBank) (.branch Option.isSome (put .revMarks (go .moveMarks)) (go .moveHit))
 | .moveHit=>pop (.site hitBank) (.branch Option.isSome (put .revHit (go .moveHit)) (go (.clear (LocalRouteDrain.first (H+2)))))
 | .clear p=>relocate (clearLayout H) Phase.clear (fun _=>.done) (LocalRouteDrain.machine (S:=0) p)
 | .done=>.halt

def owners {H:ℕ} (s:GridSiteEval.Bank H→List Bool) (marks hit:List Bool):Bank H→List Bool
 | .site k=>s k | .revMarks=>marks | .revHit=>hit | .clearWork=>[]
def cfg {H:ℕ} (p:Phase H) (r:Reg) (s:GridSiteEval.Bank H→List Bool) (marks hit:List Bool):Cfg H:=⟨some p,r,owners s marks hit⟩
theorem stack_calls {H:ℕ} (hH:0<H) (p:Phase H):stackCalls (machine hH p)≤4:=by
  cases p with
  | site p=>rw [machine,relocate_calls];exact GridSiteEval.stack_calls hH p
  | clear p=>rw [machine,relocate_calls];exact (LocalRouteDrain.stack_calls (S:=0) p).trans (by decide)
  | moveMarks | moveHit | done=>simp [machine,pop,put,go,stackCalls]

set_option linter.unusedSimpArgs false in
theorem move_marks {H:ℕ} (hH:0<H) (s:GridSiteEval.Bank H→List Bool) (word marks hit : List Bool) (r:Reg) (he:s marksBank=word):
    Ticks (TM2.step (machine hH)) (word.length+1) (cfg .moveMarks r s marks hit)
      (cfg .moveHit none (Function.update s marksBank []) (word.reverse++marks) hit) := by
  induction word generalizing s marks r with
  | nil=>
    have h:Function.update s marksBank []=s:=by funext k;by_cases hk:k=marksBank <;> simp_all
    rw [h];apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,go,he]
  | cons x xs ih=>
    have h:TM2.step (machine hH) (cfg .moveMarks r s marks hit)=some (cfg .moveMarks (some x) (Function.update s marksBank xs) (x::marks) hit):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,he,Function.update];funext k;cases k <;> simp [owners,Function.update]
    have h':=ih (Function.update s marksBank xs) (x::marks) (some x) (by simp)
    simpa [Function.update_idem,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm] using Ticks.cons h h'

set_option linter.unusedSimpArgs false in
theorem move_hit {H:ℕ} (hH:0<H) (s:GridSiteEval.Bank H→List Bool) (word marks hit : List Bool) (r:Reg) (he:s hitBank=word):
    Ticks (TM2.step (machine hH)) (word.length+1) (cfg .moveHit r s marks hit)
      (cfg (.clear (LocalRouteDrain.first (H+2))) none (Function.update s hitBank []) marks (word.reverse++hit)) := by
  induction word generalizing s hit r with
  | nil=>
    have h:Function.update s hitBank []=s:=by funext k;by_cases hk:k=hitBank <;> simp_all
    rw [h];apply ticks_one;simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,go,he]
  | cons x xs ih=>
    have h:TM2.step (machine hH) (cfg .moveHit r s marks hit)=some (cfg .moveHit (some x) (Function.update s hitBank xs) marks (x::hit)):=by
      simp [TM2.step,TM2.stepAux,machine,cfg,owners,pop,put,go,he,Function.update];funext k;cases k <;> simp [owners,Function.update]
    have h':=ih (Function.update s hitBank xs) (x::hit) (some x) (by simp)
    simpa [Function.update_idem,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm] using Ticks.cons h h'

def cleared {H:ℕ} (s:GridSiteEval.Bank H→List Bool):GridSiteEval.Bank H→List Bool:=fun k=>if ∃i,k=clearBank H i then [] else s k
set_option linter.unusedSimpArgs false in
theorem drain {H:ℕ} (hH:0<H) (s:GridSiteEval.Bank H→List Bool) (marks hit:List Bool):
    Ticks (TM2.step (machine hH)) (LocalRouteDrain.priceFrom (⟨0,by omega⟩:Fin (H+2)) (fun i=>s (clearBank H i)))
      (cfg (.clear (LocalRouteDrain.first (H+2))) none s marks hit)
      (cfg .done none (cleared s) marks hit) := by
  let dest:=fun i=>s (clearBank H i)
  let src:Fin 0→List Bool:=Fin.elim0
  let j:Fin (H+2):=⟨0,by omega⟩
  have hd:=LocalRouteDrain.encoded_from j src dest none
  have hr:Related (clearLayout H) Phase.clear (fun _=>.done) (LocalRouteDrain.cfg (some (.clear j)) none src dest)
    (cfg (.clear (LocalRouteDrain.first (H+2))) none s marks hit):=by
    refine ⟨by rfl,rfl,?_⟩
    funext k;cases k with
    | source i=>exact Fin.elim0 i
    | dest i=>simp [project,clearLayout,clearSlot,cfg,owners,LocalRouteDrain.cfg,LocalRouteCopy.owners,dest]
    | work=>rfl
  obtain ⟨z,h,hv,hf⟩:=halt_to_next (clearLayout H) Phase.clear (fun _=>.done)
    (LocalRouteDrain.machine (S:=0)) (machine hH) (fun _=>rfl) hd hr
  have he:z=owners (cleared s) marks hit:=by
    funext k
    cases k with
    | site k=>
      by_cases hk:∃i,k=clearBank H i
      · obtain ⟨i,rfl⟩:=hk
        have hh:=congrFun hv (.dest i);change (z (.site (clearBank H i))).map id=_ at hh
        simpa [LocalRouteDrain.cfg,LocalRouteCopy.owners,j,owners,cleared] using hh
      · have hh:=hf (.site k) (by intro j;cases j with | source i=>exact Fin.elim0 i | dest i=>intro h;exact hk ⟨i,Bank.site.inj h⟩ | work=>simp [clearLayout,clearSlot])
        simpa [cfg,owners,cleared,hk] using hh
    | revMarks | revHit=>apply hf;intro j;cases j with | source i=>exact Fin.elim0 i | dest i=>simp [clearLayout,clearSlot] | work=>simp [clearLayout,clearSlot]
    | clearWork=>have hh:=congrFun hv LocalRouteCopy.Bank.work;change (z .clearWork).map id=_ at hh;simpa [LocalRouteDrain.cfg,LocalRouteCopy.owners,owners] using hh
  subst z
  exact h
theorem clearBank_mem {H:ℕ} (k:GridSiteEval.Bank H):
    (∃ i,k=clearBank H i)↔(∃ j:Fin H,k=.select (.rank j)) ∨ k=zeroBank ∨ k=rowBank := by
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.addCases (fun a=>?_) (fun a=>?_) i
    · exact Or.inl ⟨a,by simp [clearBank]⟩
    · fin_cases a
      · exact Or.inr (Or.inl (by simp [clearBank]))
      · exact Or.inr (Or.inr (by simp [clearBank]))
  · rintro (⟨j,rfl⟩|rfl|rfl)
    · exact ⟨Fin.castAdd 2 j,by simp [clearBank]⟩
    · exact ⟨Fin.natAdd H (0:Fin 2),by simp [clearBank]⟩
    · exact ⟨Fin.natAdd H (1:Fin 2),by simp [clearBank]⟩

set_option linter.unusedSimpArgs false in
theorem clean_exact {H:ℕ} (hH:0<H) (idx sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀ i,idx i<(axes i).length)
    (E:List Recount.Request) (P:List ℕ→Bool):
    cleared (Function.update (Function.update (GridSiteEval.output hH idx sizes axes hv E P).stk marksBank []) hitBank [])=
      (GridSiteEval.input hH idx sizes axes E P).stk := by
  funext k
  simp only [cleared,clearBank_mem,GridSiteEval.output,GridSiteEval.input]
  cases k with
  | select k=>cases k <;> simp [GridSiteEval.owners,GridRankSelection.owners,zeroBank,rowBank,marksBank,hitBank,Function.update]
  | marks k=>cases k with
    | addr k=>cases k <;> simp [GridSiteEval.owners,CellAddressRecount.output,CellAddressRecount.input,CellAddressRecount.owners,CellAddressWriter.owners,zeroBank,rowBank,marksBank,hitBank,Function.update]
    | read k=>cases k with
      | mask k=>cases k <;> simp [GridSiteEval.owners,CellAddressRecount.output,CellAddressRecount.input,CellAddressRecount.owners,CellMaskRecount.output,CellMaskRecount.owners,CellMaskSet.owners,zeroBank,rowBank,marksBank,hitBank,Function.update]
      | read k=>cases k with
        | read k=>cases k <;> simp [GridSiteEval.owners,CellAddressRecount.output,CellAddressRecount.input,CellAddressRecount.owners,CellMaskRecount.output,CellMaskRecount.owners,Recount.owners,RowLookup.owners,zeroBank,rowBank,marksBank,hitBank,Function.update]
        | stream | marksRev | marks=>simp [GridSiteEval.owners,CellAddressRecount.output,CellAddressRecount.input,CellAddressRecount.owners,CellMaskRecount.output,CellMaskRecount.owners,Recount.owners,RowLookup.owners,zeroBank,rowBank,marksBank,hitBank,Function.update]
      | zero | incidence | scratch=>simp [GridSiteEval.owners,CellAddressRecount.output,CellAddressRecount.input,CellAddressRecount.owners,CellMaskRecount.output,CellMaskRecount.owners,CellMaskSet.owners,zeroBank,rowBank,marksBank,hitBank,Function.update]
  | hit k=>cases k with
    | addr k=>cases k <;> simp [GridSiteEval.owners,LocalAddressLookup.owners,LocalAddressChain.owners,LocalAddressChain.tokens,LocalUnaryAddress.tokens,zeroBank,rowBank,marksBank,hitBank,Function.update]
    | data | width | work | reversed | out=>simp [GridSiteEval.owners,LocalAddressLookup.owners,zeroBank,rowBank,marksBank,hitBank,Function.update]

def input {H:ℕ} (hH:0<H) (idx sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (E:List Recount.Request) (P:List ℕ→Bool) (marks hit:List Bool):Cfg H:=
  cfg (.site (.select (.read ⟨0,hH⟩ .skip))) none (GridSiteEval.input hH idx sizes axes E P).stk marks hit

def siteMarks {H:ℕ} (hH:0<H) (idx sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀ i,idx i<(axes i).length) (E:List Recount.Request):List Bool:=
  (CellAddressRecount.output hH sizes (GridRankSelection.selected idx axes hv) E).stk (.read (.read .marks))
def price {H:ℕ} (hH:0<H) (idx sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀ i,idx i<(axes i).length) (E:List Recount.Request) (P:List ℕ→Bool):ℕ:=
  let s:=(GridSiteEval.output hH idx sizes axes hv E P).stk
  let s':=Function.update (Function.update s marksBank []) hitBank []
  GridSiteEval.price hH idx sizes axes hv E+(siteMarks hH idx sizes axes hv E).length+1+2+
    LocalRouteDrain.priceFrom (⟨0,by omega⟩:Fin (H+2)) (fun i=>s' (clearBank H i))+1
set_option linter.unusedSimpArgs false in
theorem encoded {H:ℕ} (hH:0<H) (idx sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀ i,idx i<(axes i).length)
    (E:List Recount.Request) (P:List ℕ→Bool) (marks hit:List Bool)
    (hc:∀ i∈CellAddressRecount.cell hH sizes (GridRankSelection.selected idx axes hv),i<CellAddressRecount.width hH sizes)
    (hE:∀ q∈E,∀ a∈q,∀ i∈a,i<CellAddressRecount.width hH sizes)
    (hP:LocalDense.Valid (List.ofFn sizes) (List.ofFn (GridRankSelection.selected idx axes hv))):
    Ticks (TM2.step (machine hH)) (price hH idx sizes axes hv E P) (input hH idx sizes axes E P marks hit)
      ⟨none,none,owners (GridSiteEval.input hH idx sizes axes E P).stk ((siteMarks hH idx sizes axes hv E).reverse++marks)
        (P (List.ofFn (GridRankSelection.selected idx axes hv))::hit)⟩ := by
  let X:=input hH idx sizes axes E P marks hit
  let s:=(GridSiteEval.output hH idx sizes axes hv E P).stk
  let m:=siteMarks hH idx sizes axes hv E
  let v:=P (List.ofFn (GridRankSelection.selected idx axes hv))
  obtain ⟨out,h,he,_,hm,hv',_⟩:=GridSiteEval.encoded hH idx sizes axes hv E P hc hE hP
  rw [he] at h hm hv'
  have hr:Related (siteLayout H) Phase.site (fun _=>.moveMarks) (GridSiteEval.input hH idx sizes axes E P) X:=by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((GridSiteEval.input hH idx sizes axes E P).stk k).map id=_;rw [List.map_id]
  obtain ⟨z,h0,hz,hf⟩:=halt_to_next (siteLayout H) Phase.site (fun _=>.moveMarks) (GridSiteEval.machine hH) (machine hH) (fun _=>rfl) h hr
  have heq:z=owners s marks hit:=by
    funext k;cases k with
    | site k=>have hh:=congrFun hz k;change (z (.site k)).map id=_ at hh;rw [List.map_id] at hh;exact hh
    | revMarks | revHit | clearWork=>apply hf;intro j;cases j <;> simp [siteLayout]
  subst z
  have hms:s marksBank=m:=by
    have hh:=congrFun hm (CellAddressRecount.Bank.read (.read .marks));change (s marksBank).map id=_ at hh;rw [List.map_id] at hh;exact hh
  have hhs:s hitBank=[v]:=hv'
  have h1:=move_marks hH s m marks hit none hms
  have hneq:(hitBank:GridSiteEval.Bank H)≠marksBank:=by simp [hitBank,marksBank]
  have h2:=move_hit hH (Function.update s marksBank []) [v] (m.reverse++marks) hit none (by rw [Function.update_of_ne hneq];exact hhs)
  have h3:=drain hH (Function.update (Function.update s marksBank []) hitBank []) (m.reverse++marks) (v::hit)
  rw [clean_exact] at h3
  have h4:TM2.step (machine hH) (cfg .done none (GridSiteEval.input hH idx sizes axes E P).stk (m.reverse++marks) (v::hit))=
    some ⟨none,none,owners (GridSiteEval.input hH idx sizes axes E P).stk (m.reverse++marks) (v::hit)⟩:=rfl
  have hh:=ticks_join (ticks_join (ticks_join (ticks_join h0 h1) h2) h3) (ticks_one h4)
  simpa [price,s,m,v,X,List.reverse_cons,Nat.add_assoc] using hh
end SharpSparseBases.Algorithm.Binary.GridSiteClean

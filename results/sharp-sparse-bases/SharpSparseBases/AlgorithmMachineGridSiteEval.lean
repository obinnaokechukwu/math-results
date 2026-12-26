module
public import SharpSparseBases.AlgorithmMachineGridRankSelection
public import SharpSparseBases.AlgorithmMachineCellAddressSource
public import SharpSparseBases.AlgorithmMachineLocalGridLookup

/-! Actual selected-grid site query. Raw chosen axis lists and unary
odometer indices produce the actual canonical coordinate ranks. These
are physically shared by original raw E cell membership and the class
dense F one-bit lookup, not supplied as postcomputed cell addresses. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSiteEval
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank (H:ℕ) | select (k:GridRankSelection.Bank H) | marks (k:CellAddressRecount.Bank H) | hit (k:LocalAddressLookup.Bank H)
deriving DecidableEq, Repr, Fintype
inductive Phase (H:ℕ) | select (p:GridRankSelection.Phase H) | marks (p:CellAddressRecount.Phase H) | hit (p:LocalAddressLookup.Phase H) | done
deriving DecidableEq, Repr
abbrev Alphabet {H:ℕ} (_:Bank H):=Bool
abbrev Reg:=Option Bool
abbrev Stmt (H:ℕ):=TM2.Stmt (Alphabet (H:=H)) (Phase H) Reg
abbrev Cfg (H:ℕ):=TM2.Cfg (Alphabet (H:=H)) (Phase H) Reg
def markSlot {H:ℕ} : CellAddressRecount.Bank H→Bank H
 | .addr (.rank i)=>.select (.rank i) | k=>.marks k
def hitSlot {H:ℕ} : LocalAddressLookup.Bank H→Bank H
 | .addr (.radix i)=>.marks (.addr (.size i)) | .addr (.digit i)=>.select (.rank i) | k=>.hit k
def selectLayout (H:ℕ):Layout (GridRankSelection.Alphabet (H:=H)) (Alphabet (H:=H)):=⟨⟨Bank.select,fun _ _ h=>Bank.select.inj h⟩,fun _=>Equiv.refl Bool⟩
def markInv {H:ℕ} : Bank H→CellAddressRecount.Bank H
 | .select (.rank i)=>.addr (.rank i) | .marks k=>k | _=>.read .zero
def markLayout (H:ℕ):Layout (CellAddressRecount.Alphabet (H:=H)) (Alphabet (H:=H)):=
 ⟨⟨markSlot,by
   have h:Function.LeftInverse (markInv (H:=H)) markSlot:=by intro k;cases k with | addr k=>cases k <;> rfl | read k=>rfl
   exact h.injective⟩,fun _=>Equiv.refl Bool⟩
def hitInv {H:ℕ} : Bank H→LocalAddressLookup.Bank H
 | .marks (.addr (.size i))=>.addr (.radix i) | .select (.rank i)=>.addr (.digit i) | .hit k=>k | _=>.out
def hitLayout (H:ℕ):Layout (LocalAddressLookup.Alphabet (K:=H)) (Alphabet (H:=H)):=
 ⟨⟨hitSlot,by
   have h:Function.LeftInverse (hitInv (H:=H)) hitSlot:=by intro k;cases k with | addr k=>cases k <;> rfl | _=>rfl
   exact h.injective⟩,fun _=>Equiv.refl Bool⟩
def machine {H:ℕ} (hH:0<H):Phase H→Stmt H
 | .select p=>relocate (selectLayout H) Phase.select (fun _=>.marks (.addr (.start ⟨0,hH⟩))) (GridRankSelection.machine p)
 | .marks p=>relocate (markLayout H) Phase.marks (fun _=>.hit (.address (.run ⟨0,hH⟩ false .outer))) (CellAddressRecount.machine p)
 | .hit p=>relocate (hitLayout H) Phase.hit (fun _=>.done) (LocalAddressLookup.machine p)
 | .done=>.halt

def owners {H:ℕ} (sel : GridRankSelection.Bank H→List Bool) (mark : CellAddressRecount.Bank H→List Bool) (hit : LocalAddressLookup.Bank H→List Bool):Bank H→List Bool
 | .select k=>sel k | .marks (.addr (.rank _))=>[] | .marks k=>mark k
 | .hit (.addr (.radix _)) | .hit (.addr (.digit _))=>[] | .hit k=>hit k

def input {H:ℕ} (hH:0<H) (idx sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (E:List Recount.Request) (P:List ℕ→Bool):Cfg H:=
  ⟨some (.select (.read ⟨0,hH⟩ .skip)),none,owners (GridRankSelection.owners idx axes (fun _=>[]))
    (CellAddressRecount.input hH sizes (fun _=>0) E).stk (LocalAddressLookup.owners false 0 sizes (fun _=>0) (LocalDense.table P (List.ofFn sizes)) [] [])⟩
def output {H:ℕ} (hH:0<H) (idx sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀ i,idx i<(axes i).length) (E:List Recount.Request) (P:List ℕ→Bool):Cfg H:=
  let rank:=GridRankSelection.selected idx axes hv
  let q:=LocalAddressChain.ownerFrom (⟨0,hH⟩:Fin H) false
  ⟨none,none,owners (GridRankSelection.owners idx axes (fun i=>RowLookup.tokens (rank i)))
    (CellAddressRecount.output hH sizes rank E).stk (LocalAddressLookup.owners q 0 sizes rank (LocalDense.table P (List.ofFn sizes)) [] [P (List.ofFn rank)])⟩
def price {H:ℕ} (hH:0<H) (idx sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀ i,idx i<(axes i).length) (E:List Recount.Request):ℕ:=
  let rank:=GridRankSelection.selected idx axes hv
  GridRankSelection.suffixPrice ⟨0,hH⟩ idx axes hv+1+CellAddressRecount.price hH sizes rank E+
    (LocalAddressChain.priceFrom ⟨0,hH⟩ 0 sizes rank+2*LocalDense.address (List.ofFn sizes) (List.ofFn rank)+11)+1

theorem stack_calls {H:ℕ} (hH:0<H) (p:Phase H):stackCalls (machine hH p)≤4:=by
  cases p with
  | select p=>rw [machine,relocate_calls];exact (GridRankSelection.stack_calls p).trans (by decide)
  | marks p=>rw [machine,relocate_calls];exact CellAddressRecount.stack_calls p
  | hit p=>rw [machine,relocate_calls];exact LocalAddressLookup.stack_calls p
  | done=>simp [machine,stackCalls]

set_option linter.unusedSimpArgs false in
theorem encoded {H:ℕ} (hH:0<H) (idx sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (hv:∀ i,idx i<(axes i).length)
    (E:List Recount.Request) (P:List ℕ→Bool)
    (hc:∀ i∈CellAddressRecount.cell hH sizes (GridRankSelection.selected idx axes hv),i<CellAddressRecount.width hH sizes)
    (hE:∀ q∈E,∀ a∈q,∀ i∈a,i<CellAddressRecount.width hH sizes)
    (hP:LocalDense.Valid (List.ofFn sizes) (List.ofFn (GridRankSelection.selected idx axes hv))):
    ∃ out:Cfg H,Ticks (TM2.step (machine hH)) (price hH idx sizes axes hv E) (input hH idx sizes axes E P) out ∧ out=output hH idx sizes axes hv E P ∧
      project (selectLayout H) out.stk=GridRankSelection.owners idx axes (fun i=>RowLookup.tokens (GridRankSelection.selected idx axes hv i)) ∧
      project (markLayout H) out.stk=(CellAddressRecount.output hH sizes (GridRankSelection.selected idx axes hv) E).stk ∧
      out.stk (.hit .out)=[P (List.ofFn (GridRankSelection.selected idx axes hv))] ∧
      out.stk (.hit .data)=LocalDense.table P (List.ofFn sizes) := by
  let rank:=GridRankSelection.selected idx axes hv
  let X:=input hH idx sizes axes E P
  let data:=LocalDense.table P (List.ofFn sizes)
  let startMark:Phase H:=.marks (.addr (.start ⟨0,hH⟩))
  let startHit:Phase H:=.hit (.address (.run ⟨0,hH⟩ false .outer))
  have h0:=GridRankSelection.encoded hH idx axes hv
  have hr0:Related (selectLayout H) Phase.select (fun _=>startMark)
    (GridRankSelection.cfg (.read ⟨0,hH⟩ .skip) idx axes (fun _=>[])) X:=by
    refine ⟨rfl,rfl,?_⟩;funext k;change (GridRankSelection.owners idx axes (fun _=>[]) k).map id=_;rw [List.map_id];rfl
  obtain ⟨s0,hs0,hv0,hf0⟩:=halt_to_next (selectLayout H) Phase.select (fun _=>startMark)
    GridRankSelection.machine (machine hH) (fun _=>rfl) h0 hr0
  have g0 (k:GridRankSelection.Bank H):s0 (.select k)=GridRankSelection.owners idx axes (fun i=>RowLookup.tokens (rank i)) k:=by
    have h:=congrFun hv0 k;change (s0 (.select k)).map id=_ at h;rw [List.map_id] at h;exact h
  have h1:=CellAddressRecount.encoded hH sizes rank E hc hE
  have hr1:Related (markLayout H) Phase.marks (fun _=>startHit) (CellAddressRecount.input hH sizes rank E) ⟨some startMark,none,s0⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (s0 (markSlot k)).map id=_;rw [List.map_id]
    cases k with
    | addr k=>cases k with
      | rank j=>exact g0 (.rank j)
      | size j | work | rev | base | out=>
        rw [show s0 (markSlot _)=X.stk (markSlot _) from hf0 _ (by intro j;cases j <;> simp [selectLayout,markSlot])];rfl
    | read k=>rw [hf0 _ (by intro j;cases j <;> simp [selectLayout,markSlot])];rfl
  obtain ⟨s1,hs1,hv1,hf1⟩:=halt_to_next (markLayout H) Phase.marks (fun _=>startHit)
    CellAddressRecount.machine (machine hH) (fun _=>rfl) h1 hr1
  change ∀ j,(∀ k,j≠(markLayout H).slot k)→s1 j=s0 j at hf1
  have g1 (k:CellAddressRecount.Bank H):s1 (markSlot k)=(CellAddressRecount.output hH sizes rank E).stk k:=by
    have h:=congrFun hv1 k;change (s1 (markSlot k)).map id=_ at h;rw [List.map_id] at h;exact h
  let Q:=LocalAddressLookup.cfg (some (.address (.run ⟨0,hH⟩ false .outer))) none false 0 sizes rank data [] []
  have h2:=LocalAddressLookup.encoded_lookup hH sizes rank P hP
  have hr2:Related (hitLayout H) Phase.hit (fun _=>.done) Q ⟨some startHit,none,s1⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (s1 (hitSlot k)).map id=_;rw [List.map_id]
    cases k with
    | addr k=>cases k with
      | radix j=>exact g1 (.addr (.size j))
      | digit j=>exact g1 (.addr (.rank j))
      | acc b | scratch=>
        rw [hf1 _ (by intro z;cases z with | addr z=>cases z <;> simp [markLayout,markSlot,hitSlot] | read z=>simp [markLayout,markSlot,hitSlot]),hf0 _ (by intro z;cases z <;> simp [selectLayout,hitSlot])];rfl
    | data | width | work | reversed | out=>
      rw [hf1 _ (by intro z;cases z with | addr z=>cases z <;> simp [markLayout,markSlot,hitSlot] | read z=>simp [markLayout,markSlot,hitSlot]),hf0 _ (by intro z;cases z <;> simp [selectLayout,hitSlot])];rfl
  obtain ⟨s2,hs2,hv2,hf2⟩:=halt_to_next (hitLayout H) Phase.hit (fun _=>.done)
    LocalAddressLookup.machine (machine hH) (fun _=>rfl) h2 hr2
  change ∀ j,(∀ k,j≠(hitLayout H).slot k)→s2 j=s1 j at hf2
  let q:=LocalAddressChain.ownerFrom (⟨0,hH⟩:Fin H) false
  have g2 (k:LocalAddressLookup.Bank H):s2 (hitSlot k)=LocalAddressLookup.owners q 0 sizes rank data [] [P (List.ofFn rank)] k:=by
    have h:=congrFun hv2 k;change (s2 (hitSlot k)).map id=_ at h;rw [List.map_id] at h;exact h
  let out:Cfg H:=⟨none,none,s2⟩
  have he:TM2.step (machine hH) ⟨some .done,none,s2⟩=some out:=rfl
  have hout:out=output hH idx sizes axes hv E P:=by
    change (⟨none,none,s2⟩:Cfg H)=_
    congr 1
    funext k
    cases k with
    | select k=>cases k with
      | rank j=>exact g2 (.addr (.digit j))
      | index j | axis j | used | saved=>
        rw [hf2 _ (by intro z;cases z with | addr z=>cases z <;> simp [hitLayout,hitSlot] | _=>simp [hitLayout,hitSlot]),hf1 _ (by intro z;cases z with | addr z=>cases z <;> simp [markLayout,markSlot] | read z=>simp [markLayout,markSlot])]
        exact g0 _
    | marks k=>cases k with
      | addr k=>cases k with
        | rank j=>
          rw [hf2 _ (by intro z;cases z with | addr z=>cases z <;> simp [hitLayout,hitSlot] | _=>simp [hitLayout,hitSlot]),hf1 _ (by intro z;cases z with | addr z=>cases z <;> simp [markLayout,markSlot] | read z=>simp [markLayout,markSlot]),hf0 _ (by intro z;cases z <;> simp [selectLayout])];rfl
        | size j=>exact g2 (.addr (.radix j))
        | work | rev | base | out=>
          rw [hf2 _ (by intro z;cases z with | addr z=>cases z <;> simp [hitLayout,hitSlot] | _=>simp [hitLayout,hitSlot])]
          first | exact g1 (.addr .work) | exact g1 (.addr .rev) | exact g1 (.addr .base) | exact g1 (.addr .out)
      | read k=>
        rw [hf2 _ (by intro z;cases z with | addr z=>cases z <;> simp [hitLayout,hitSlot] | _=>simp [hitLayout,hitSlot])]
        exact g1 (.read k)
    | hit k=>cases k with
      | addr k=>cases k with
        | radix j | digit j=>
          rw [hf2 _ (by intro z;cases z with | addr z=>cases z <;> simp [hitLayout,hitSlot] | _=>simp [hitLayout,hitSlot]),hf1 _ (by intro z;cases z with | addr z=>cases z <;> simp [markLayout,markSlot] | read z=>simp [markLayout,markSlot]),hf0 _ (by intro z;cases z <;> simp [selectLayout])];rfl
        | acc b=>exact g2 (.addr (.acc b))
        | scratch=>exact g2 (.addr .scratch)
      | data=>exact g2 .data
      | width=>exact g2 .width
      | work=>exact g2 .work
      | reversed=>exact g2 .reversed
      | out=>exact g2 .out
  refine ⟨out,ticks_join (ticks_join (ticks_join hs0 hs1) hs2) (ticks_one he),hout,?_,?_,g2 .out,g2 .data⟩
  · funext k
    change (s2 (.select k)).map id=_;rw [List.map_id]
    cases k with
    | rank j=>exact g2 (.addr (.digit j))
    | index j | axis j | used | saved=>
      rw [hf2 _ (by intro z;cases z with | addr z=>cases z <;> simp [hitLayout,hitSlot] | _=>simp [hitLayout,hitSlot]),hf1 _ (by intro z;cases z with | addr z=>cases z <;> simp [markLayout,markSlot] | read z=>simp [markLayout,markSlot])]
      exact g0 _
  · funext k
    change (s2 (markSlot k)).map id=_;rw [List.map_id]
    cases k with
    | addr k=>cases k with
      | rank j=>exact g2 (.addr (.digit j))
      | size j=>exact g2 (.addr (.radix j))
      | work | rev | base | out=>
        rw [hf2 _ (by intro z;cases z with | addr z=>cases z <;> simp [hitLayout,hitSlot,markSlot] | _=>simp [hitLayout,hitSlot,markSlot])]
        exact g1 _
    | read k=>
      rw [hf2 _ (by intro z;cases z with | addr z=>cases z <;> simp [hitLayout,hitSlot,markSlot] | _=>simp [hitLayout,hitSlot,markSlot])]
      exact g1 _
end SharpSparseBases.Algorithm.Binary.GridSiteEval

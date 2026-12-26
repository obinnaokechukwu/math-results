module
public import SharpSparseBases.AlgorithmMachineCellAddressWriter
public import SharpSparseBases.AlgorithmMachineCellMaskSource

/-! Actual raw E cell membership from raw axis size and coordinate
rank owners: the physically computed total label width and literal
cell-address wire are aliased into singleton-mask Recount, so neither
absolute indices nor a ready width nor singleton mask are supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CellAddressRecount
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank (H : ℕ) | addr (k : CellAddressWriter.Bank H) | read (k : CellMaskRecount.Bank)
deriving DecidableEq, Repr, Fintype
abbrev Alphabet {H : ℕ} (_ : Bank H):=Bool
abbrev Reg:=Option Bool
inductive Phase (H : ℕ) | addr (p : CellAddressWriter.Phase H) | read (p : CellMaskRecount.Phase) | done
deriving DecidableEq, Repr
abbrev Stmt (H : ℕ):=TM2.Stmt (Alphabet (H:=H)) (Phase H) Reg
abbrev Cfg (H : ℕ):=TM2.Cfg (Alphabet (H:=H)) (Phase H) Reg
def addrSlot {H : ℕ}:CellAddressWriter.Bank H→Bank H
 | .base=>.read .zero
 | .out=>.read (.mask .stream)
 | k=>.addr k
def addrLayout (H : ℕ):Layout (CellAddressWriter.Alphabet (H:=H)) (Alphabet (H:=H)):=
  ⟨⟨addrSlot,by intro k l h;cases k <;> cases l <;> simp_all [addrSlot]⟩,fun _=>Equiv.refl Bool⟩
def readLayout (H : ℕ):Layout CellMaskRecount.Alphabet (Alphabet (H:=H)):=
  ⟨⟨Bank.read,fun _ _ h=>Bank.read.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine {H : ℕ} : Phase H→Stmt H
 | .addr p=>relocate (addrLayout H) Phase.addr (fun _=>.read (.zero .take)) (CellAddressWriter.machine p)
 | .read p=>relocate (readLayout H) Phase.read (fun _=>.done) (CellMaskRecount.machine p)
 | .done=>.halt
def owners {H : ℕ} (sizes ranks : Fin H→ℕ) (read : CellMaskRecount.Bank→List Bool):Bank H→List Bool
 | .addr k=>CellAddressWriter.owners sizes ranks [] [] [] k
 | .read k=>read k
def input {H : ℕ} (hH : 0<H) (sizes ranks : Fin H→ℕ) (E : List Recount.Request):Cfg H:=
  ⟨some (.addr (.start ⟨0,hH⟩)),none,owners sizes ranks (CellMaskRecount.owners [] (Recount.recountWire E) [] [] [] [])⟩
def width {H : ℕ} (hH : 0<H) (sizes : Fin H→ℕ):ℕ:=CellAddressWriter.baseFrom ⟨0,hH⟩ sizes 0
def cell {H : ℕ} (hH : 0<H) (sizes ranks : Fin H→ℕ):List ℕ:=CellAddressWriter.addressesFrom ⟨0,hH⟩ sizes ranks 0
def output {H : ℕ} (hH : 0<H) (sizes ranks : Fin H→ℕ) (E : List Recount.Request):Cfg H:=
  ⟨none,none,owners sizes ranks (CellMaskRecount.output (width hH sizes) (cell hH sizes ranks) E).stk⟩
def price {H : ℕ} (hH : 0<H) (sizes ranks : Fin H→ℕ) (E : List Recount.Request):ℕ:=
  CellAddressWriter.priceFrom ⟨0,hH⟩ sizes ranks 0+(Recount.cellWire (cell hH sizes ranks)).length+2+
  (2*width hH sizes+3+(CellMaskSet.price (cell hH sizes ranks)+2)+
    (2*(Recount.recountWire E).length+3)+Recount.clock E+1)+1
theorem stack_calls {H : ℕ} (p : Phase H):stackCalls (machine p)≤4:=by
  cases p with
  | addr p=>rw [machine,relocate_calls];exact (CellAddressWriter.stack_calls p).trans (by decide)
  | read p=>rw [machine,relocate_calls];exact CellMaskRecount.stack_calls p
  | done=>simp [machine,stackCalls]
theorem encoded {H : ℕ} (hH : 0<H) (sizes ranks : Fin H→ℕ) (E : List Recount.Request)
    (hc : ∀ i∈cell hH sizes ranks,i<width hH sizes)
    (hE : ∀ q∈E,∀ a∈q,∀ i∈a,i<width hH sizes) :
    Ticks (TM2.step machine) (price hH sizes ranks E) (input hH sizes ranks E) (output hH sizes ranks E) := by
  let L:=width hH sizes
  let c:=cell hH sizes ranks
  let inc:=Recount.recountWire E
  have hA:=CellAddressWriter.encoded hH sizes ranks
  have hr : Related (addrLayout H) Phase.addr (fun _=>.read (.zero .take))
    (CellAddressWriter.input hH sizes ranks) (input hH sizes ranks E) := by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,addrLayout,addrSlot,input,owners,CellAddressWriter.input,CellAddressWriter.cfg,CellAddressWriter.owners,CellMaskRecount.owners,CellMaskSet.owners]
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next (addrLayout H) Phase.addr (fun _=>.read (.zero .take))
    CellAddressWriter.machine machine (fun _=>rfl) hA hr
  have he:s=owners sizes ranks (CellMaskRecount.input L c E).stk:=by
    funext k
    have hg (j : CellAddressWriter.Bank H):s (addrSlot j)=(CellAddressWriter.output hH sizes ranks).stk j:=by
      have hh:=congrFun hsv j;change (s (addrSlot j)).map id=_ at hh;simpa [CellAddressWriter.output] using hh
    cases k with
    | addr k=>cases k with
      | size j=>exact hg (.size j)
      | rank j=>exact hg (.rank j)
      | work=>exact hg .work
      | rev=>exact hg .rev
      | base | out=>apply hsf;intro j;cases j <;> simp [addrLayout,addrSlot]
    | read k=>cases k with
      | zero=>exact hg .base
      | mask k=>cases k with
        | stream=>exact hg .out
        | row | skip | work=>apply hsf;intro j;cases j <;> simp [addrLayout,addrSlot]
      | read k=>apply hsf;intro j;cases j <;> simp [addrLayout,addrSlot]
      | incidence | scratch=>apply hsf;intro j;cases j <;> simp [addrLayout,addrSlot]
  subst s
  have hR:=CellMaskRecount.encoded L c E hc hE
  have hrR : Related (readLayout H) (Phase.read (H:=H)) (fun _=>.done)
    (CellMaskRecount.input L c E) ⟨some (.read (.zero .take)),none,owners sizes ranks (CellMaskRecount.input L c E).stk⟩ := by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((CellMaskRecount.input L c E).stk k).map id=_;rw [List.map_id]
  obtain ⟨s,ht,htv,htf⟩:=halt_to_next (readLayout H) Phase.read (fun _=>.done)
    CellMaskRecount.machine machine (fun _=>rfl) hR hrR
  have he:s=(output hH sizes ranks E).stk:=by
    funext k
    cases k with
    | addr k=>apply htf;intro j;cases j <;> simp [readLayout]
    | read k=>have hh:=congrFun htv k;change (s (.read k)).map id=_ at hh;simpa [output,owners,width,cell,CellMaskRecount.output,L,c] using hh
  subst s
  have hEnd : TM2.step machine ⟨some .done,none,(output hH sizes ranks E).stk⟩=some (output hH sizes ranks E):=rfl
  have h:=ticks_join (ticks_join hs ht) (ticks_one hEnd)
  exact h
end SharpSparseBases.Algorithm.Binary.CellAddressRecount

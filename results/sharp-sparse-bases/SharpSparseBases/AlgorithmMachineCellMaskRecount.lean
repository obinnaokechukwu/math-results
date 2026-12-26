module
public import SharpSparseBases.AlgorithmMachineCellMaskSet
public import SharpSparseBases.AlgorithmMachineCompactCopy

/-! Original raw incidence E is read only through a physical copy into
Recount. The actual source candidate coordinate-address record is
converted into a singleton label mask in zero-template storage; then
all original marks containing the candidate are computed and source
incidence and zero-width template remain physically preserved. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CellMaskRecount
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank | mask (k : CellMaskSet.Bank) | read (k : Recount.Bank) | zero | incidence | scratch
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | zero (p : CompactCopy.Phase) | mask (p : CellMaskSet.Phase)
 | copy (p : CompactCopy.Phase) | read (p : Recount.Phase) | done
deriving DecidableEq, Repr
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def rowBank : Bank:=.read (.read .data)
def maskSlot : CellMaskSet.Bank→Bank
 | .row=>rowBank
 | k=>.mask k
def maskLayout : Layout CellMaskSet.Alphabet Alphabet:=
  ⟨⟨maskSlot,by intro k l h;cases k <;> cases l <;> simp_all [maskSlot,rowBank]⟩,fun _=>Equiv.refl Bool⟩
def readLayout : Layout Recount.Alphabet Alphabet:=⟨⟨Bank.read,fun _ _ h=>Bank.read.inj h⟩,fun _=>Equiv.refl Bool⟩
def zeroSlot : CompactCopy.Bank→Bank | .source=>.zero | .work=>.scratch | .out=>rowBank
def copySlot : CompactCopy.Bank→Bank | .source=>.incidence | .work=>.scratch | .out=>.read .stream
def zeroLayout : Layout CompactCopy.Alphabet Alphabet:=
 ⟨⟨zeroSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def copyLayout : Layout CompactCopy.Alphabet Alphabet:=
 ⟨⟨copySlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
 | .zero p=>relocate zeroLayout Phase.zero (fun _=>.mask .next) (CompactCopy.machine p)
 | .mask p=>relocate maskLayout Phase.mask (fun _=>.copy .take) (CellMaskSet.machine p)
 | .copy p=>relocate copyLayout Phase.copy (fun _=>.read .request) (CompactCopy.machine p)
 | .read p=>relocate readLayout Phase.read (fun _=>.done) (Recount.machine p)
 | .done=>.halt
def owners (zero inc candidate row req marks : List Bool) : Bank→List Bool
 | .mask k=>CellMaskSet.owners [] candidate [] [] k
 | .read k=>Recount.owners row [] [] [] [] [] req [] marks k
 | .zero=>zero | .incidence=>inc | .scratch=>[]
def cfg (p : Phase) (r : Reg) (zero inc candidate row req marks : List Bool):Cfg:=
 ⟨some p,r,owners zero inc candidate row req marks⟩
def input (L : ℕ) (c : List ℕ) (E : List Recount.Request) : Cfg:=
  cfg (.zero .take) none (List.replicate L false) (Recount.recountWire E) (Recount.cellWire c) [] [] []
def output (L : ℕ) (c : List ℕ) (E : List Recount.Request) : Cfg:=
  let row:=CellMaskSet.setAll (List.replicate L false) c
  ⟨none,none,owners (List.replicate L false) (Recount.recountWire E) [] row [] (E.map (Recount.requestHit row))⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | zero p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | copy p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | mask p=>rw [machine,relocate_calls];exact (CellMaskSet.stack_calls p).trans (by decide)
  | read p=>rw [machine,relocate_calls];exact Recount.stack_calls p
  | done=>decide

theorem encoded (L : ℕ) (c : List ℕ) (E : List Recount.Request)
    (hc : ∀ i∈c,i<L) (hE : ∀ q∈E,∀ s∈q,∀ i∈s,i<L) :
    Ticks (TM2.step machine) (2*L+3+(CellMaskSet.price c+2)+(2*(Recount.recountWire E).length+3)+Recount.clock E+1)
      (input L c E) (output L c E) := by
  let zero:=List.replicate L false
  let inc:=Recount.recountWire E
  let cand:=Recount.cellWire c
  let row:=CellMaskSet.setAll zero c
  have h0:=CompactCopy.encoded_copy zero [] none
  have hr : Related zeroLayout Phase.zero (fun _=>.mask .next)
    (CompactCopy.cfg .take none zero [] []) (input L c E) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((input L c E).stk (zeroSlot k)).map id=_;rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next zeroLayout Phase.zero (fun _=>.mask .next)
    CompactCopy.machine machine (fun _=>rfl) h0 hr
  have he:s=owners zero inc cand zero [] []:=by
    funext k
    have hg (j : CompactCopy.Bank):s (zeroSlot j)=CompactCopy.owners zero [] zero j:=by
      have hh:=congrFun hsv j;change (s (zeroSlot j)).map id=_ at hh;simpa using hh
    cases k with
    | zero=>exact hg .source
    | scratch=>exact hg .work
    | read k=>cases k with
      | read k=>cases k with
        | data=>exact hg .out
        | skip | width | work | reversed | out=>apply hsf;intro j;cases j <;> decide
      | stream | marksRev | marks=>apply hsf;intro j;cases j <;> decide
    | mask k=>apply hsf;intro j;cases j <;> decide +revert
    | incidence=>apply hsf;intro j;cases j <;> decide
  subst s
  have hM:=CellMaskSet.encoded zero c (by simpa [zero] using hc)
  have hrM : Related maskLayout Phase.mask (fun _=>.copy .take)
    (CellMaskSet.input zero c) (cfg (.mask .next) none zero inc cand zero [] []) := by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,maskLayout,maskSlot,rowBank,cfg,owners,CellMaskSet.input,CellMaskSet.cfg,CellMaskSet.owners,Recount.owners,RowLookup.owners,cand]
  obtain ⟨s,hm,hmv,hmf⟩:=halt_to_next maskLayout Phase.mask (fun _=>.copy .take)
    CellMaskSet.machine machine (fun _=>rfl) hM hrM
  have he:s=owners zero inc [] row [] []:=by
    funext k
    have hg (j : CellMaskSet.Bank):s (maskSlot j)=CellMaskSet.owners row [] [] [] j:=by
      have hh:=congrFun hmv j;change (s (maskSlot j)).map id=_ at hh;simpa [row] using hh
    cases k with
    | mask k=>cases k with
      | row=>apply hmf;intro j;cases j <;> decide
      | stream=>exact hg .stream
      | skip=>exact hg .skip
      | work=>exact hg .work
    | read k=>cases k with
      | read k=>cases k with
        | data=>exact hg .row
        | skip | width | work | reversed | out=>apply hmf;intro j;cases j <;> decide
      | stream | marksRev | marks=>apply hmf;intro j;cases j <;> decide
    | zero | incidence | scratch=>apply hmf;intro j;cases j <;> decide
  subst s
  have hC:=CompactCopy.encoded_copy inc [] (some false)
  have hrC : Related copyLayout Phase.copy (fun _=>.read .request)
    (CompactCopy.cfg .take (some false) inc [] []) (cfg (.copy .take) (some false) zero inc [] row [] []) := by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,copyLayout,copySlot,cfg,owners,CompactCopy.cfg,CompactCopy.owners,Recount.owners]
  obtain ⟨s,hc',hcv,hcf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.read .request)
    CompactCopy.machine machine (fun _=>rfl) hC hrC
  have he:s=owners zero inc [] row inc []:=by
    funext k
    have hg (j : CompactCopy.Bank):s (copySlot j)=CompactCopy.owners inc [] inc j:=by
      have hh:=congrFun hcv j;change (s (copySlot j)).map id=_ at hh;simpa using hh
    cases k with
    | incidence=>exact hg .source
    | scratch=>exact hg .work
    | read k=>cases k with
      | stream=>exact hg .out
      | read k=>apply hcf;intro j;cases j <;> decide +revert
      | marksRev | marks=>apply hcf;intro j;cases j <;> decide
    | zero | mask k=>apply hcf;intro j;cases j <;> decide +revert
  subst s
  have hR:=Recount.encoded_recount row E (by intro q hq a ha i hi;unfold row;rw [CellMaskSet.setAll_length,List.length_replicate];exact hE q hq a ha i hi)
  have hrR : Related readLayout Phase.read (fun _=>.done)
    (Recount.input row E) (cfg (.read .request) none zero inc [] row inc []) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((Recount.input row E).stk k).map id=_;rw [List.map_id]
  obtain ⟨s,hrr,hrv,hrf⟩:=halt_to_next readLayout Phase.read (fun _=>.done)
    Recount.machine machine (fun _=>rfl) hR hrR
  have e:s=(output L c E).stk:=by
    funext k
    cases k with
    | read k=>have hh:=congrFun hrv k;change (s (.read k)).map id=_ at hh;simpa [output,owners,row,zero,inc,Recount.clean,Recount.cfg] using hh
    | zero | incidence | scratch=>apply hrf;intro j;cases j <;> decide +revert
    | mask k=>apply hrf;intro j;cases j <;> decide +revert
  subst s
  have hEnd : TM2.step machine ⟨some .done,none,(output L c E).stk⟩=some (output L c E):=rfl
  have h:=ticks_join (ticks_join (ticks_join (ticks_join hs hm) hc') hrr) (ticks_one hEnd)
  simpa [zero,inc,List.length_replicate,Nat.add_assoc] using h
end SharpSparseBases.Algorithm.Binary.CellMaskRecount

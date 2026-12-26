module
public import SharpSparseBases.AlgorithmMachineLocalUnaryAddress
public import SharpSparseBases.AlgorithmMachineCompactCopy
public import SharpSparseBases.AlgorithmMachineLookup

/-! Physical row-block extraction from a dense row-major incidence
table. The unary index is copied and kept, the actual offset row*N
is calculated by a paid Horner traversal, width is physically copied,
and the selected whole row is read with restoration of the source. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DenseRowRead
open Turing ConditionalTM2 CountedStackCompiler StackLinker
inductive Bank | horner (k : LocalUnaryAddress.Bank) | row | copyScratch
 | table | width | seekWork | seekRev | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | index (p : CompactCopy.Phase) | address (p : LocalUnaryAddress.Phase)
 | width (p : CompactCopy.Phase) | read (p : RowLookup.Phase) | done
deriving DecidableEq, Repr, Fintype
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def indexSlot : CompactCopy.Bank→Bank
 | .source=>.row | .work=>.copyScratch | .out=>.horner .prefix
def widthSlot : CompactCopy.Bank→Bank
 | .source=>.horner .radix | .work=>.copyScratch | .out=>.width
def indexLayout : Layout CompactCopy.Alphabet Alphabet:=
 ⟨⟨indexSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def widthLayout : Layout CompactCopy.Alphabet Alphabet:=
 ⟨⟨widthSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def addrLayout : Layout LocalUnaryAddress.Alphabet Alphabet:=
 ⟨⟨Bank.horner,fun _ _ h=>Bank.horner.inj h⟩,fun _=>Equiv.refl Bool⟩
def readSlot : RowLookup.Bank→Bank
 | .data=>.table | .skip=>.horner .output | .width=>.width | .work=>.seekWork | .reversed=>.seekRev | .out=>.out
def readLayout : Layout RowLookup.Alphabet Alphabet:=
 ⟨⟨readSlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
 | .index p=>relocate indexLayout Phase.index (fun _=>.address .outer) (CompactCopy.machine p)
 | .address p=>relocate addrLayout Phase.address (fun _=>.width .take) (LocalUnaryAddress.machine p)
 | .width p=>relocate widthLayout Phase.width (fun _=>.read .seek) (CompactCopy.machine p)
 | .read p=>relocate readLayout Phase.read (fun _=>.done) (RowLookup.machine p)
 | .done=>.halt
abbrev tokens:=RowLookup.tokens
def owners (p w pre skip : List Bool) (data width out : List Bool) : Bank→List Bool
 | .horner k=>LocalUnaryAddress.owners pre w [] [] skip k
 | .row=>p | .table=>data | .width=>width | .out=>out | _=>[]
def cfg (q : Phase) (r : Reg) (p w pre skip data width out : List Bool):Cfg:=
 ⟨some q,r,owners p w pre skip data width out⟩
def input (i w : ℕ) (data : List Bool) : Cfg:=cfg (.index .take) none (tokens i) (tokens w) [] [] data [] []
def output (i w : ℕ) (data row : List Bool) : Cfg:=⟨none,none,owners (tokens i) (tokens w) [] [] data [] row⟩
theorem stack_calls (p : Phase) : stackCalls (machine p)≤4 := by
  cases p with
  | index p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | width p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | address p=>rw [machine,relocate_calls];exact (LocalUnaryAddress.stack_calls p).trans (by decide)
  | read p=>rw [machine,relocate_calls];exact RowLookup.stack_calls p
  | done=>decide

theorem encoded (i w : ℕ) (pre row tail : List Bool) (hp : pre.length=i*w) (hw : row.length=w) :
    Ticks (TM2.step machine) (2*i+3+(i*(2*w+3)+4)+(2*w+3)+(2*pre.length+3*row.length+5)+1)
      (input i w (pre++row++tail)) (output i w (pre++row++tail) row) := by
  let data:=pre++row++tail
  let a:=tokens i
  let b:=tokens w
  have hI:=CompactCopy.encoded_copy a [] none
  have hr : Related indexLayout Phase.index (fun _=>.address .outer)
    (CompactCopy.cfg .take none a [] []) (input i w data) := by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,indexLayout,indexSlot,input,cfg,owners,CompactCopy.cfg,CompactCopy.owners,LocalUnaryAddress.owners,a]
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next indexLayout Phase.index (fun _=>.address .outer)
    CompactCopy.machine machine (fun _=>rfl) hI hr
  have he:s=owners a b a [] data [] []:=by
    funext k
    have hg (j : CompactCopy.Bank):s (indexSlot j)=CompactCopy.owners a [] a j:=by
      have hh:=congrFun hsv j;change (s (indexSlot j)).map id=_ at hh;simpa using hh
    cases k with
    | row=>exact hg .source
    | copyScratch=>exact hg .work
    | horner k=>cases k with
      | «prefix»=>exact hg .out
      | radix | digit | scratch | output=>apply hsf;intro j;cases j <;> decide
    | table | width | seekWork | seekRev | out=>apply hsf;intro j;cases j <;> decide
  subst s
  have hA:=LocalUnaryAddress.unary_horner i w 0 [] none
  have ha : Related addrLayout Phase.address (fun _=>.width .take)
    (LocalUnaryAddress.cfg .outer none (LocalUnaryAddress.tokens i) (LocalUnaryAddress.tokens w) [] [] [])
    (cfg (.address .outer) none a b a [] data [] []) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((owners a b a [] data [] []) (.horner k)).map id=_;rw [List.map_id];cases k <;> rfl
  obtain ⟨s,ha',hav,haf⟩:=halt_to_next addrLayout Phase.address (fun _=>.width .take)
    LocalUnaryAddress.machine machine (fun _=>rfl) hA ha
  have hskip:s=owners a b [] (tokens (i*w)) data [] []:=by
    funext k
    cases k with
    | horner k=>
      have hh:=congrFun hav k;change (s (.horner k)).map id=_ at hh
      simpa [owners,b,tokens,LocalUnaryAddress.tokens,LocalUnaryAddress.owners,RowLookup.tokens] using hh
    | row | copyScratch | table | width | seekWork | seekRev | out=>apply haf;intro j;cases j <;> decide
  subst s
  have hW:=CompactCopy.encoded_copy b [] none
  have hwR : Related widthLayout Phase.width (fun _=>.read .seek)
    (CompactCopy.cfg .take none b [] []) (cfg (.width .take) none a b [] (tokens (i*w)) data [] []) := by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,widthLayout,widthSlot,cfg,owners,LocalUnaryAddress.owners,CompactCopy.cfg,CompactCopy.owners]
  obtain ⟨s,hw',hwv,hwf⟩:=halt_to_next widthLayout Phase.width (fun _=>.read .seek)
    CompactCopy.machine machine (fun _=>rfl) hW hwR
  have he:s=owners a b [] (tokens (i*w)) data b []:=by
    funext k
    have hg (j : CompactCopy.Bank):s (widthSlot j)=CompactCopy.owners b [] b j:=by
      have hh:=congrFun hwv j;change (s (widthSlot j)).map id=_ at hh;simpa using hh
    cases k with
    | width=>exact hg .out
    | copyScratch=>exact hg .work
    | horner k=>cases k with
      | radix=>exact hg .source
      | «prefix» | digit | scratch | output=>apply hwf;intro j;cases j <;> decide
    | row | table | seekWork | seekRev | out=>apply hwf;intro j;cases j <;> decide
  subst s
  have hR:=RowLookup.lookup_run pre row tail
  have hrR : Related readLayout Phase.read (fun _=>.done)
    (RowLookup.cfg (some .seek) none data (tokens pre.length) (tokens row.length) [] [] [])
    (cfg (.read .seek) none a b [] (tokens (i*w)) data b []) := by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,readLayout,readSlot,cfg,owners,LocalUnaryAddress.owners,RowLookup.cfg,RowLookup.owners,hp,hw,b]
  obtain ⟨s,hr',hrv,hrf⟩:=halt_to_next readLayout Phase.read (fun _=>.done)
    RowLookup.machine machine (fun _=>rfl) hR hrR
  have e:s=(output i w data row).stk:=by
    funext k
    have hg (j : RowLookup.Bank):s (readSlot j)=RowLookup.owners data [] [] [] [] row j:=by
      have hh:=congrFun hrv j;change (s (readSlot j)).map id=_ at hh;simpa [data,RowLookup.owners] using hh
    cases k with
    | table=>exact hg .data
    | width=>exact hg .width
    | seekWork=>exact hg .work
    | seekRev=>exact hg .reversed
    | out=>exact hg .out
    | horner k=>cases k with
      | output=>exact hg .skip
      | «prefix» | radix | digit | scratch=>apply hrf;intro j;cases j <;> decide
    | row | copyScratch=>apply hrf;intro j;cases j <;> decide
  subst s
  have hEnd : TM2.step machine ⟨some .done,none,(output i w data row).stk⟩=some (output i w data row):=rfl
  have ht:=ticks_join (ticks_join (ticks_join (ticks_join hs ha') hw') hr') (ticks_one hEnd)
  simp only [a,b,RowLookup.tokens,List.length_replicate] at ht
  exact ht
end SharpSparseBases.Algorithm.Binary.DenseRowRead

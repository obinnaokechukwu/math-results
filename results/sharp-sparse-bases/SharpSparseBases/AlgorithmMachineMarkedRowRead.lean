module
public import SharpSparseBases.AlgorithmMachineDenseRowSource

/-! Physical mark-row selection. Unary row x, mark c and mark count C
are retained; the actual product-index x*C+c is computed in a separate
owner, then the marked dense incidence row is physically extracted
from original shared table. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.MarkedRowRead
open Turing ConditionalTM2 CountedStackCompiler StackLinker
abbrev tokens:=RowLookup.tokens
inductive Bank | address (k : LocalUnaryAddress.Bank) | dense (k : DenseRowRead.Bank) | row | scratch
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_ : Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | copy (p : CompactCopy.Phase) | address (p : LocalUnaryAddress.Phase)
 | dense (p : DenseRowRead.Phase) | drain | done
deriving DecidableEq, Repr, Fintype
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
def copySlot : CompactCopy.Bank→Bank | .source=>.row | .work=>.scratch | .out=>.address .prefix
def copyLayout : Layout CompactCopy.Alphabet Alphabet:=
 ⟨⟨copySlot,by intro k l h;cases k <;> cases l <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def addrLayout : Layout LocalUnaryAddress.Alphabet Alphabet:=⟨⟨Bank.address,fun _ _ h=>Bank.address.inj h⟩,fun _=>Equiv.refl Bool⟩
def denseSlot : DenseRowRead.Bank→Bank | .row=>.address .output | k=>.dense k
def denseLayout : Layout DenseRowRead.Alphabet Alphabet:=
 ⟨⟨denseSlot,by intro k l h;cases k <;> cases l <;> simp_all [denseSlot]⟩,fun _=>Equiv.refl Bool⟩
def machine : Phase→Stmt
 | .copy p=>relocate copyLayout Phase.copy (fun _=>.address .outer) (CompactCopy.machine p)
 | .address p=>relocate addrLayout Phase.address (fun _=>.dense (.index .take)) (LocalUnaryAddress.machine p)
 | .dense p=>relocate denseLayout Phase.dense (fun _=>.drain) (DenseRowRead.machine p)
 | .drain=>.pop (.address .output) (fun _ x=>x) (.goto fun r=>if r.isSome then .drain else .done)
 | .done=>.halt
def owners (x C c pre index N data out : List Bool):Bank→List Bool
 | .address k=>LocalUnaryAddress.owners pre C c [] index k
 | .dense k=>DenseRowRead.owners [] N [] [] data [] out k
 | .row=>x
 | .scratch=>[]
def cfg (p : Phase) (r : Reg) (x C c pre index N data out : List Bool):Cfg:=⟨some p,r,owners x C c pre index N data out⟩
def input (x C c N : ℕ) (data : List Bool):Cfg:=cfg (.copy .take) none (tokens x) (tokens C) (tokens c) [] [] (tokens N) data []
def output (x C c N : ℕ) (data row : List Bool):Cfg:=⟨none,none,owners (tokens x) (tokens C) (tokens c) [] [] (tokens N) data row⟩
theorem stack_calls (p : Phase):stackCalls (machine p)≤4:=by
  cases p with
  | copy p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | address p=>rw [machine,relocate_calls];exact (LocalUnaryAddress.stack_calls p).trans (by decide)
  | dense p=>rw [machine,relocate_calls];exact DenseRowRead.stack_calls p
  | drain | done=>decide
set_option linter.unusedSimpArgs false in
theorem drain_step (z : Bool) (x C c idx N data out : List Bool) (r : Reg):
    TM2.step machine (cfg .drain r x C c [] (z::idx) N data out)=
      some (cfg .drain (some z) x C c [] idx N data out):=by
  simp [TM2.step,TM2.stepAux,machine,cfg,owners,LocalUnaryAddress.owners,Function.update]
  funext k;cases k with
  | address k=>cases k <;> rfl
  | _=>rfl
theorem drain_run (x C c idx N data out : List Bool) (r : Reg):
    ∃ z,Ticks (TM2.step machine) idx.length (cfg .drain r x C c [] idx N data out)
      (cfg .drain z x C c [] [] N data out) := by
  induction idx generalizing r with
  | nil=>exact ⟨r,.nil _⟩
  | cons y ys ih=>obtain ⟨z,h⟩:=ih (some y);exact ⟨z,Ticks.cons (drain_step y x C c ys N data out r) h⟩
def densePrice (i w : ℕ):ℕ:=2*i+3+(i*(2*w+3)+4)+(2*w+3)+(2*(i*w)+3*w+5)+1
def price (x C c N : ℕ):ℕ:=
  2*x+3+(x*(2*C+3)+2*c+4)+densePrice (x*C+c) N+(x*C+c)+2

theorem encoded (x C c N : ℕ) (pre row tail : List Bool) (hp : pre.length=(x*C+c)*N) (hw : row.length=N):
    Ticks (TM2.step machine) (price x C c N) (input x C c N (pre++row++tail)) (output x C c N (pre++row++tail) row) := by
  let X:=tokens x
  let A:=tokens C
  let Y:=tokens c
  let W:=tokens N
  let I:=tokens (x*C+c)
  let data:=pre++row++tail
  have h1:=CompactCopy.encoded_copy X [] none
  have hr : Related copyLayout Phase.copy (fun _=>.address .outer)
    (CompactCopy.cfg .take none X [] []) (input x C c N data) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((owners X A Y [] [] W data []) (copySlot k)).map id=_;rw [List.map_id];cases k <;> rfl
  obtain ⟨s,hs,hsv,hsf⟩:=halt_to_next copyLayout Phase.copy (fun _=>.address .outer)
    CompactCopy.machine machine (fun _=>rfl) h1 hr
  have e:s=owners X A Y X [] W data []:=by
    funext k
    have hg (j : CompactCopy.Bank):s (copySlot j)=CompactCopy.owners X [] X j:=by
      have hh:=congrFun hsv j;change (s (copySlot j)).map id=_ at hh;simpa using hh
    cases k with
    | row=>exact hg .source
    | scratch=>exact hg .work
    | address k=>cases k with
      | «prefix»=>exact hg .out
      | radix | digit | scratch | output=>apply hsf;intro j;cases j <;> decide
    | dense k=>apply hsf;intro j;cases j <;> decide +revert
  subst s
  have h2:=LocalUnaryAddress.unary_horner x C c [] none
  have hr2 : Related addrLayout Phase.address (fun _=>.dense (.index .take))
    (LocalUnaryAddress.cfg .outer none X A Y [] [])
    (cfg (.address .outer) none X A Y X [] W data []) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((owners X A Y X [] W data []) (.address k)).map id=_;rw [List.map_id];cases k <;> rfl
  obtain ⟨s,ha,hav,haf⟩:=halt_to_next addrLayout Phase.address (fun _=>.dense (.index .take))
    LocalUnaryAddress.machine machine (fun _=>rfl) h2 hr2
  have e:s=owners X A Y [] I W data []:=by
    funext k
    cases k with
    | address k=>have hh:=congrFun hav k;change (s (.address k)).map id=_ at hh;simpa [owners,LocalUnaryAddress.owners,LocalUnaryAddress.tokens,RowLookup.tokens,A,Y,I] using hh
    | row | scratch | dense k=>apply haf;intro j;cases j <;> decide +revert
  subst s
  have h3:=DenseRowRead.encoded (x*C+c) N pre row tail hp hw
  rw [hp,hw] at h3
  have hr3 : Related denseLayout Phase.dense (fun _=>.drain)
    (DenseRowRead.input (x*C+c) N data)
    (cfg (.dense (.index .take)) none X A Y [] I W data []) := by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,denseLayout,denseSlot,cfg,owners,DenseRowRead.input,DenseRowRead.cfg,DenseRowRead.owners,LocalUnaryAddress.owners,I,W]
  obtain ⟨s,hd,hdv,hdf⟩:=halt_to_next denseLayout Phase.dense (fun _=>.drain)
    DenseRowRead.machine machine (fun _=>rfl) h3 hr3
  have e:s=owners X A Y [] I W data row:=by
    funext k
    have hg (j : DenseRowRead.Bank):s (denseSlot j)=(DenseRowRead.output (x*C+c) N data row).stk j:=by
      have hh:=congrFun hdv j;change (s (denseSlot j)).map id=_ at hh;simpa [DenseRowRead.output,data,List.append_assoc] using hh
    cases k with
    | address k=>cases k with
      | output=>exact hg .row
      | «prefix» | radix | digit | scratch=>apply hdf;intro j;cases j <;> decide +revert
    | dense k=>cases k with
      | row=>apply hdf;intro j;cases j <;> decide +revert
      | horner j=>exact hg (.horner j)
      | copyScratch=>exact hg .copyScratch
      | table=>exact hg .table
      | width=>exact hg .width
      | seekWork=>exact hg .seekWork
      | seekRev=>exact hg .seekRev
      | out=>exact hg .out
    | row | scratch=>apply hdf;intro j;cases j <;> decide +revert
  subst s
  obtain ⟨z,h4⟩:=drain_run X A Y I W data row none
  have h5 : TM2.step machine (cfg .drain z X A Y [] [] W data row)=
     some (cfg .done none X A Y [] [] W data row):=by simp [TM2.step,TM2.stepAux,machine,cfg,owners,LocalUnaryAddress.owners]
  have h6 : TM2.step machine (cfg .done none X A Y [] [] W data row)=some (output x C c N data row):=rfl
  have h:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join hs ha) hd) h4) (ticks_one h5)) (ticks_one h6)
  simp only [X,I,RowLookup.tokens,List.length_replicate] at h
  simpa [price,densePrice,Nat.add_assoc,data,List.append_assoc] using h


theorem encoded_source {R C N : ℕ} (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x : Fin R) (c : Fin C):
    Ticks (TM2.step machine) (price x.val C c.val N)
      (input x.val C c.val N (DenseRowRead.markedDense I marks))
      (output x.val C c.val N (DenseRowRead.markedDense I marks) (DenseRowRead.rowBits (WeightedGreedy.markColumns (I x) (marks x) c))) := by
  let z:=(finProdFinEquiv : Fin R × Fin C ≃ Fin (R*C)) (x,c)
  have hz:z.val=x.val*C+c.val:=by simp [z,Nat.mul_comm,Nat.add_comm]
  obtain ⟨pre,tail,hp,he⟩:=DenseRowRead.dense_split (DenseRowRead.marked I marks) z
  have hr : DenseRowRead.marked I marks z=WeightedGreedy.markColumns (I x) (marks x) c:=by simp [DenseRowRead.marked,z]
  rw [hz] at hp
  rw [hr] at he
  have hm:=encoded x.val C c.val N pre (DenseRowRead.rowBits (WeightedGreedy.markColumns (I x) (marks x) c)) tail hp (DenseRowRead.row_length _)
  rw [←he] at hm
  exact hm

end SharpSparseBases.Algorithm.Binary.MarkedRowRead

module
public import SharpSparseBases.AlgorithmMachineDenseRowRead
public import SharpSparseBases.AlgorithmMachineRowCoverIntersect

/-! Actual one row-target cover query from the two original dense
row-major I/mark tables and selected sample membership bitmap. The
two extracted row copies are consumed by the literal intersection
scan; the original dense tables, both unary indices and width owners,
and selected bitmap are retained. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RowCoverSite
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | read (side:Bool) (b:DenseRowRead.Bank) | selected | saved
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | read (side:Bool) (p:DenseRowRead.Phase) | intersect (p:RowCoverIntersect.Phase) | done
deriving DecidableEq, Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def readLayout (side:Bool):Layout DenseRowRead.Alphabet Alphabet:=
  ⟨⟨Bank.read side,fun _ _ h=>(Bank.read.inj h).2⟩,fun _=>Equiv.refl Bool⟩
def intSlot:RowCoverIntersect.Bank→Bank
  | .selected=>.selected | .saved=>.saved | .row=>.read false .out | .mark=>.read true .out
def intLayout:Layout RowCoverIntersect.Alphabet Alphabet:=
  ⟨⟨intSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def initRead:DenseRowRead.Phase:=.index .take
def readNext (side:Bool) (_:Register):Phase:=if side then .intersect (.selected false) else .read true initRead
def machine:Phase→Stmt
  | .read s p=>relocate (readLayout s) (Phase.read s) (readNext s) (DenseRowRead.machine p)
  | .intersect p=>relocate intLayout Phase.intersect (fun _=>.done) (RowCoverIntersect.machine p)
  | .done=>.halt
def owners (l r:DenseRowRead.Bank→List Bool) (s saved:List Bool):∀ k:Bank,List (Alphabet k)
  | .read false k=>l k | .read true k=>r k | .selected=>s | .saved=>saved
def cfg (p:Option Phase) (r:Register) (l m:DenseRowRead.Bank→List Bool) (s saved:List Bool):Cfg:=
  ⟨p,r,owners l m s saved⟩
def input (x q N:ℕ) (I marks selected:List Bool):Cfg:=
  cfg (some (.read false initRead)) none (DenseRowRead.input x N I).stk (DenseRowRead.input q N marks).stk selected []
def output (x q N:ℕ) (I marks selected:List Bool) (hit:Bool):Cfg:=
  cfg none (some hit) (DenseRowRead.input x N I).stk (DenseRowRead.input q N marks).stk selected []
def readPrice (i w:ℕ):ℕ:=2*i+3+(i*(2*w+3)+4)+(2*w+3)+(2*(i*w)+3*w+5)+1
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | read s p=>rw [machine,relocate_calls];exact DenseRowRead.stack_calls p
  | intersect p=>rw [machine,relocate_calls];exact (RowCoverIntersect.stack_calls p).trans (by decide)
  | done=>decide
theorem read_stage (side:Bool) (i w:ℕ) (pre row tail:List Bool) (other:DenseRowRead.Bank→List Bool)
    (selected:List Bool) (hp:pre.length=i*w) (hr:row.length=w):
    let D:=pre++row++tail
    let a:=(DenseRowRead.input i w D).stk
    let b:=(DenseRowRead.output i w D row).stk
    Ticks (TM2.step machine) (readPrice i w)
      (cfg (some (.read side initRead)) none (if side then other else a) (if side then a else other) selected [])
      (cfg (some (readNext side none)) none (if side then other else b) (if side then b else other) selected []) := by
  intro D a b
  have hrel:Related (readLayout side) (Phase.read side) (readNext side) (DenseRowRead.input i w D)
      (cfg (some (.read side initRead)) none (if side then other else a) (if side then a else other) selected []):=by
    refine ⟨rfl,rfl,?_⟩
    funext k
    change List.map id (owners (if side then other else a) (if side then a else other) selected [] (.read side k))=a k
    simp only [List.map_id_fun,id_eq]
    cases side <;> rfl
  have ht:=DenseRowRead.encoded i w pre row tail hp hr
  rw [hp,hr] at ht
  obtain ⟨u,hu,hp',hf⟩:=halt_to_next (readLayout side) (Phase.read side) (readNext side)
    DenseRowRead.machine machine (fun _=>rfl) ht hrel
  have he:u=owners (if side then other else b) (if side then b else other) selected []:=by
    funext k
    cases k with
    | read s k=>
      by_cases h:s=side
      · subst s
        have hh:=congrFun hp' k
        change (u (.read side k)).map id=b k at hh
        simp only [List.map_id_fun,id_eq] at hh
        cases side <;> exact hh
      · rw [hf _ (by intro k e;exact h (Bank.read.inj e).1)]
        cases s <;> cases side <;> first | contradiction | rfl
    | selected=>exact hf _ (by intro k e;cases e)
    | saved=>exact hf _ (by intro k e;cases e)
  rw [he] at hu
  exact hu

theorem intersect_stage (x q N:ℕ) (I marks row mark selected:List Bool)
    (hr:selected.length=row.length) (hm:selected.length=mark.length):
    Ticks (TM2.step machine) (4*selected.length+4)
      (cfg (some (.intersect (.selected false))) none (DenseRowRead.output x N I row).stk (DenseRowRead.output q N marks mark).stk selected [])
      (cfg (some .done) (some (RowCoverIntersect.hit selected row mark))
        (DenseRowRead.input x N I).stk (DenseRowRead.input q N marks).stk selected []) := by
  let L:=(DenseRowRead.output x N I row).stk
  let R:=(DenseRowRead.output q N marks mark).stk
  have hrel:Related intLayout Phase.intersect (fun _=>.done)
      (RowCoverIntersect.cfg (some (.selected false)) none selected row mark [])
      (cfg (some (.intersect (.selected false))) none L R selected []):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change List.map id _=RowCoverIntersect.owners selected row mark [] k
    simp only [List.map_id_fun,id_eq]
    cases k <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next intLayout Phase.intersect (fun _=>.done)
    RowCoverIntersect.machine machine (fun _=>rfl) (RowCoverIntersect.encoded selected row mark none hr hm) hrel
  have he:u=owners (DenseRowRead.input x N I).stk (DenseRowRead.input q N marks).stk selected []:=by
    funext k
    by_cases hk:∃ b,k=intSlot b
    · obtain ⟨b,rfl⟩:=hk
      have h:=congrFun hp b
      change (u (intSlot b)).map id=RowCoverIntersect.owners selected [] [] [] b at h
      simp only [List.map_id_fun,id_eq] at h
      cases b <;> exact h
    · rw [hf _ (fun b e=>hk ⟨b,e⟩)]
      cases k with
      | read s k=>cases s <;> cases k <;> first | rfl | exact False.elim (hk ⟨.row,rfl⟩) | exact False.elim (hk ⟨.mark,rfl⟩)
      | selected=>exact False.elim (hk ⟨.selected,rfl⟩)
      | saved=>exact False.elim (hk ⟨.saved,rfl⟩)
  rw [he] at hu
  exact hu

theorem encoded (x q N:ℕ) (a row b c mark d selected:List Bool)
    (ha:a.length=x*N) (hc:c.length=q*N) (hr:row.length=N) (hm:mark.length=N) (hs:selected.length=N):
    Ticks (TM2.step machine) (readPrice x N+readPrice q N+4*N+5)
      (input x q N (a++row++b) (c++mark++d) selected)
      (output x q N (a++row++b) (c++mark++d) selected (RowCoverIntersect.hit selected row mark)) := by
  let I:=a++row++b
  let M:=c++mark++d
  have h₁:=read_stage false x N a row b (DenseRowRead.input q N M).stk selected ha hr
  have h₂:=read_stage true q N c mark d (DenseRowRead.output x N I row).stk selected hc hm
  have h₃:=intersect_stage x q N I M row mark selected (hs.trans hr.symm) (hs.trans hm.symm)
  rw [hs] at h₃
  have h₄:TM2.step machine (cfg (some .done) (some (RowCoverIntersect.hit selected row mark))
      (DenseRowRead.input x N I).stk (DenseRowRead.input q N M).stk selected [])=
      some (output x q N I M selected (RowCoverIntersect.hit selected row mark)):=rfl
  have hh:=ticks_join (ticks_join (ticks_join h₁ h₂) h₃) (ticks_one h₄)
  simpa [input,output,cfg,I,M,Nat.add_assoc] using hh

end SharpSparseBases.Algorithm.Binary.RowCoverSite

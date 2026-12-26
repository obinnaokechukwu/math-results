module
public import SharpSparseBases.AlgorithmMachineMarkedRowRead
public import SharpSparseBases.AlgorithmMachinePenaltyFlagSource
import Mathlib.Tactic

/-! Actual penalty from original y-major cell-mark table: use the
verified physical row index x*N+y to read both literal C-bit mark
vectors from the same retained table, then physically evaluate rank
comparison and vector overlap. No overlap mask or flag supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CellMarkPenalty
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | read (b:MarkedRowRead.Bank) | digitD | markD | i | j
deriving DecidableEq,Repr,Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | read (d:Bool) (p:MarkedRowRead.Phase) | test (p:PenaltyFlag.Phase) | done deriving DecidableEq,Repr,Fintype,Inhabited
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def digitBank:MarkedRowRead.Bank:=.address .digit
def markBank:MarkedRowRead.Bank:=.dense .out
def readSlot (d:Bool) (b:MarkedRowRead.Bank):Bank:=
  if d then if b=digitBank then .digitD else if b=markBank then .markD else .read b else .read b
def readInv:Bank→MarkedRowRead.Bank
  | .read b=>b | .digitD=>digitBank | .markD=>markBank | _=>.row
theorem readInv_slot (d:Bool):Function.LeftInverse readInv (readSlot d):=by
  intro b
  cases d
  · rfl
  · by_cases h:b=digitBank
    · subst b;rfl
    · by_cases h':b=markBank
      · subst b;rfl
      · simp [readSlot,h,h',readInv]
def readLayout (d:Bool):Layout MarkedRowRead.Alphabet Alphabet:=
  ⟨⟨readSlot d,(readInv_slot d).injective⟩,fun _=>Equiv.refl Bool⟩
def testSlot:PenaltyFlag.Bank→Bank
  | .i=>.i | .j=>.j | .a=>.read markBank | .d=>.markD
def testLayout:Layout PenaltyFlag.Alphabet Alphabet:=
  ⟨⟨testSlot,by intro u v h;cases u <;> cases v <;> simp_all [testSlot]⟩,fun _=>Equiv.refl Bool⟩
def nextRead (d:Bool):Phase:=if d then .test .i else .read true (.copy .take)
def machine:Phase→Stmt
  | .read d p=>relocate (readLayout d) (.read d) (fun _=>nextRead d) (MarkedRowRead.machine p)
  | .test p=>relocate testLayout Phase.test (fun _=>.done) (PenaltyFlag.machine p)
  | .done=>.halt
def owners (s:MarkedRowRead.Bank→List Bool) (d md i j:List Bool):Bank→List Bool
  | .read b=>s b | .digitD=>d | .markD=>md | .i=>i | .j=>j
def cfg (p:Option Phase) (r:Register) (s:MarkedRowRead.Bank→List Bool) (d md i j:List Bool):Cfg:=⟨p,r,owners s d md i j⟩
def input (x N a d C i j:ℕ) (data:List Bool):Cfg:=
  cfg (some (.read false (.copy .take))) none (MarkedRowRead.input x N a C data).stk
    (List.replicate d false) [] (List.replicate i false) (List.replicate j false)
def output (x N a d C:ℕ) (data:List Bool) (flag:Bool):Cfg:=
  cfg none (some flag) (MarkedRowRead.output x N a C data []).stk (List.replicate d false) [] [] []
theorem calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | read d p=>rw [machine,relocate_calls];exact MarkedRowRead.stack_calls p
  | test p=>rw [machine,relocate_calls];exact (PenaltyFlag.stack_calls p).trans (by decide)
  | done=>simp [machine,stackCalls]
theorem read_first (x N a d C i j:ℕ) (pre row tail:List Bool) (hp:pre.length=(x*N+a)*C) (hr:row.length=C):
    let data:=pre++row++tail
    Ticks (TM2.step machine) (MarkedRowRead.price x N a C) (input x N a d C i j data)
      (cfg (some (.read true (.copy .take))) none (MarkedRowRead.output x N a C data row).stk
        (List.replicate d false) [] (List.replicate i false) (List.replicate j false)) :=by
  intro data
  have h:=MarkedRowRead.encoded x N a C pre row tail hp hr
  have hre:Related (readLayout false) (.read false) (fun _=>nextRead false)
      (MarkedRowRead.input x N a C data) (input x N a d C i j data):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change ((input x N a d C i j data).stk (readSlot false k)).map id=_
    have e:readSlot false k=.read k:=rfl
    rw [e];simp [input,cfg,owners]
  obtain ⟨s,hs,hp',hf⟩:=halt_to_next (readLayout false) (.read false) (fun _=>nextRead false)
    MarkedRowRead.machine machine (fun _=>rfl) h hre
  have he:s=owners (MarkedRowRead.output x N a C data row).stk (List.replicate d false) [] (List.replicate i false) (List.replicate j false):=by
    funext k
    cases k with
    | read b=>
      have h:=congrFun hp' b
      have e:readSlot false b=.read b:=rfl
      change (s (readSlot false b)).map id=_ at h
      rw [e] at h
      simpa [owners,data,MarkedRowRead.output] using h
    | digitD | markD | i | j=>apply hf;intro b;change _≠readSlot false b;rw [show readSlot false b=.read b from rfl];intro h;cases h
  rw [he] at hs
  exact hs

theorem read_second (x N a d C i j:ℕ) (pre row tail first:List Bool)
    (hp:pre.length=(x*N+d)*C) (hr:row.length=C):
    let data:=pre++row++tail
    Ticks (TM2.step machine) (MarkedRowRead.price x N d C)
      (cfg (some (.read true (.copy .take))) none (MarkedRowRead.output x N a C data first).stk
        (List.replicate d false) [] (List.replicate i false) (List.replicate j false))
      (cfg (some (.test .i)) none (MarkedRowRead.output x N a C data first).stk
        (List.replicate d false) row (List.replicate i false) (List.replicate j false)) :=by
  intro data
  have h:=MarkedRowRead.encoded x N d C pre row tail hp hr
  have hre:Related (readLayout true) (.read true) (fun _=>nextRead true)
      (MarkedRowRead.input x N d C data)
      (cfg (some (.read true (.copy .take))) none (MarkedRowRead.output x N a C data first).stk
        (List.replicate d false) [] (List.replicate i false) (List.replicate j false)):=by
    refine ⟨rfl,rfl,?_⟩;funext q
    change ((owners (MarkedRowRead.output x N a C data first).stk (List.replicate d false) [] (List.replicate i false) (List.replicate j false) (readSlot true q)).map id)=_
    rw [List.map_id]
    cases q with
    | address b=>cases b <;> rfl
    | dense b=>cases b with | horner k=>cases k <;> rfl | _=>rfl
    | _=>rfl
  obtain ⟨s,hs,hp',hf⟩:=halt_to_next (readLayout true) (.read true) (fun _=>nextRead true)
    MarkedRowRead.machine machine (fun _=>rfl) h hre
  have he:s=owners (MarkedRowRead.output x N a C data first).stk (List.replicate d false) row (List.replicate i false) (List.replicate j false):=by
    funext k
    have hget (b:MarkedRowRead.Bank):s (readSlot true b)=(MarkedRowRead.output x N d C data row).stk b:=by
      have h:=congrFun hp' b;change (s (readSlot true b)).map id=_ at h;simpa [data,MarkedRowRead.output] using h
    cases k with
    | digitD=>exact hget digitBank
    | markD=>exact hget markBank
    | i | j=>apply hf;intro b;change _≠readSlot true b;change _ ≠ (if b=digitBank then Bank.digitD else if b=markBank then .markD else .read b); split <;> (try split) <;> simp
    | read b=>
      by_cases h:b=digitBank
      · subst b;apply hf;intro q;change _≠readSlot true q;by_cases h:q=digitBank <;> by_cases h':q=markBank <;> simp_all [readSlot,digitBank,markBank,Ne.symm]
      · by_cases h':b=markBank
        · subst b;apply hf;intro q;change _≠readSlot true q;by_cases h:q=digitBank <;> by_cases h':q=markBank <;> simp_all [readSlot,digitBank,markBank,Ne.symm]
        · have e:readSlot true b=.read b:=by simp [readSlot,h,h']
          have hg:=hget b
          rw [e] at hg
          rw [hg]
          cases b with
          | address q=>cases q <;> first | rfl | exact False.elim (h rfl)
          | dense q=>cases q with
            | horner k=>cases k <;> rfl
            | out=>exact False.elim (h' rfl)
            | _=>rfl
          | _=>rfl
  rw [he] at hs
  exact hs
end SharpSparseBases.Algorithm.Binary.CellMarkPenalty

namespace SharpSparseBases.Algorithm.Binary.CellMarkPenalty
open Turing StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
theorem test_run (x N a d C i j:ℕ) (data marksA marksD:List Bool)
    (hA:marksA.length=C) (hD:marksD.length=C):
    ∃ n ≤ i+j+2*C+6,Ticks (TM2.step machine) n
      (cfg (some (.test .i)) none (MarkedRowRead.output x N a C data marksA).stk
        (List.replicate d false) marksD (List.replicate i false) (List.replicate j false))
      (output x N a d C data (decide (i<j)&&PenaltyFlag.overlap marksA marksD)) :=by
  obtain ⟨n,hn,h⟩:=PenaltyFlag.encoded i j marksA marksD (hA.trans hD.symm)
  let f:=decide (i<j)&&PenaltyFlag.overlap marksA marksD
  have hre:Related testLayout Phase.test (fun _=>.done) (PenaltyFlag.input i j marksA marksD)
      (cfg (some (.test .i)) none (MarkedRowRead.output x N a C data marksA).stk
        (List.replicate d false) marksD (List.replicate i false) (List.replicate j false)):=by
    refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,testLayout,testSlot,cfg,owners,PenaltyFlag.input,PenaltyFlag.cfg,PenaltyFlag.owners,markBank,MarkedRowRead.output,MarkedRowRead.owners,DenseRowRead.owners]
  obtain ⟨s,hs,hp,hf⟩:=halt_to_next testLayout Phase.test (fun _=>.done)
    PenaltyFlag.machine machine (fun _=>rfl) h hre
  have he:s=(output x N a d C data f).stk:=by
    funext k
    have hget (b:PenaltyFlag.Bank):s (testSlot b)=[]:=by
      have h:=congrFun hp b;change (s (testSlot b)).map id=PenaltyFlag.owners [] [] [] [] b at h
      cases b <;> simpa [PenaltyFlag.owners] using h
    cases k with
    | i=>exact hget .i
    | j=>exact hget .j
    | markD=>exact hget .d
    | digitD=>exact hf _ (by intro b;cases b <;> decide)
    | read b=>
      by_cases hb:b=markBank
      · subst b;exact hget .a
      · rw [hf _ (by intro q;cases q <;> simp_all [testLayout,testSlot])]
        cases b with
        | address q=>cases q <;> rfl
        | dense q=>cases q with
          | horner k=>cases k <;> rfl
          | out=>exact False.elim (hb rfl)
          | _=>rfl
        | _=>rfl
  rw [he] at hs
  have hhalt:TM2.step machine ⟨some .done,some f,(output x N a d C data f).stk⟩=some (output x N a d C data f):=rfl
  refine ⟨n+1,?_,ticks_join hs (ticks_one hhalt)⟩
  omega

def tableRows {R N C:ℕ} (marks:Fin R→Fin N→Finset (Fin C)):Fin (R*N)→Finset (Fin C):=
  fun z=>let p:=(finProdFinEquiv:Fin R×Fin N≃Fin (R*N)).symm z;marks p.1 p.2
def table {R N C:ℕ} (marks:Fin R→Fin N→Finset (Fin C)):List Bool:=DenseRowRead.dense (tableRows marks)
theorem table_split {R N C:ℕ} (marks:Fin R→Fin N→Finset (Fin C)) (x:Fin R) (y:Fin N):
    ∃ pre tail,pre.length=(x.val*N+y.val)*C ∧ table marks=pre++Bitmap.mask (marks x y)++tail :=by
  let z:Fin (R*N):=(finProdFinEquiv:Fin R×Fin N≃Fin (R*N)) (x,y)
  obtain ⟨pre,tail,hp,h⟩:=DenseRowRead.dense_split (tableRows marks) z
  have he:z.val=x.val*N+y.val:=by simp [z,Nat.mul_comm,Nat.add_comm]
  have hr:tableRows marks z=marks x y:=by simp [tableRows,z]
  rw [hr] at h
  exact ⟨pre,tail,by simpa [he] using hp,h⟩
theorem encoded_source {R N C:ℕ} (marks:Fin R→Fin N→Finset (Fin C)) (x:Fin R) (a d:Fin N) (i j:ℕ):
    ∃ n≤MarkedRowRead.price x.val N a.val C+MarkedRowRead.price x.val N d.val C+i+j+2*C+6,
      Ticks (TM2.step machine) n (input x.val N a.val d.val C i j (table marks))
        (output x.val N a.val d.val C (table marks) (decide (i<j ∧ ¬Disjoint (marks x a) (marks x d)))) :=by
  obtain ⟨pa,ta,hpa,ha⟩:=table_split marks x a
  obtain ⟨pd,td,hpd,hd⟩:=table_split marks x d
  have hA:=read_first x.val N a.val d.val C i j pa (Bitmap.mask (marks x a)) ta hpa (Bitmap.mask_length _)
  rw [←ha] at hA
  have hD:=read_second x.val N a.val d.val C i j pd (Bitmap.mask (marks x d)) td (Bitmap.mask (marks x a)) hpd (Bitmap.mask_length _)
  rw [←hd] at hD
  obtain ⟨n,hn,h⟩:=test_run x.val N a.val d.val C i j (table marks) (Bitmap.mask (marks x a)) (Bitmap.mask (marks x d)) (Bitmap.mask_length _) (Bitmap.mask_length _)
  have he:(decide (i<j)&&PenaltyFlag.overlap (Bitmap.mask (marks x a)) (Bitmap.mask (marks x d)))=
      decide (i<j ∧ ¬Disjoint (marks x a) (marks x d)):=by
    rw [PenaltyFlag.mask_overlap]
    by_cases h:i<j <;> by_cases h':Disjoint (marks x a) (marks x d) <;> simp [h,h']
  rw [he] at h
  exact ⟨MarkedRowRead.price x.val N a.val C+MarkedRowRead.price x.val N d.val C+n,by omega,ticks_join (ticks_join hA hD) h⟩
end SharpSparseBases.Algorithm.Binary.CellMarkPenalty

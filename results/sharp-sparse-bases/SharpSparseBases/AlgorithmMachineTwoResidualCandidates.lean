module
public import SharpSparseBases.AlgorithmMachineTwoDirectAllQueueSource
public import SharpSparseBases.AlgorithmMachineTwoResidualPrepareTape

/-! Actual original dense residual compression feeds all three direct
trial families through the SAME five physical M/I/dimension owners.
The non-data candidate setup is a retained separate frame; no compact
rank table, residual dense words or trial list is supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoResidualCandidates
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoSampleRowSource
set_option synthInstance.maxSize 100000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 0
set_option maxHeartbeats 5000000
abbrev A:=TwoResidualPrepare.Bank
abbrev B:=TwoDirectAllQueue.Bank
abbrev Bank:=A⊕B
local instance aEq:DecidableEq A:=inferInstance
local instance bEq:DecidableEq B:=TwoDirectAllQueue.bankEq
local instance bankEq:DecidableEq Bank:=inferInstance
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | residual (p:TwoResidualPrepare.Phase) | candidates (p:TwoDirectAllQueue.Phase) | done
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def lib (j:TwoFrameLibrary.Base):B:=.inl (.inl (.inl (TwoDirectSampleFixed.lib j)))
def route (j:B):Option A:=
  if j=lib (.dense true) then some .resultM
  else if j=lib (.dense false) then some .resultI
  else if j=lib .zeroN then some .dim
  else if j=lib .zeroR then some (.matrix TwoResidualMatrix.widthOwner)
  else if j=lib .zeroC then some .size
  else none
theorem route_cases {j:B} {k:A} (h:route j=some k):
    (j=lib (.dense true) ∧ k=.resultM) ∨ (j=lib (.dense false) ∧ k=.resultI) ∨
    (j=lib .zeroN ∧ k=.dim) ∨ (j=lib .zeroR ∧ k=.matrix TwoResidualMatrix.widthOwner) ∨
    (j=lib .zeroC ∧ k=.size):=by
  unfold route at h
  split at h
  · rename_i e;exact Or.inl ⟨e,(Option.some.inj h).symm⟩
  · split at h
    · rename_i e;exact Or.inr (Or.inl ⟨e,(Option.some.inj h).symm⟩)
    · split at h
      · rename_i e;exact Or.inr (Or.inr (Or.inl ⟨e,(Option.some.inj h).symm⟩))
      · split at h
        · rename_i e;exact Or.inr (Or.inr (Or.inr (Or.inl ⟨e,(Option.some.inj h).symm⟩)))
        · split at h
          · rename_i e;exact Or.inr (Or.inr (Or.inr (Or.inr ⟨e,(Option.some.inj h).symm⟩)))
          · cases h
theorem route_inj {i j:B} {k:A} (hi:route i=some k) (hj:route j=some k):i=j:=by
  rcases route_cases hi with ⟨rfl,ha⟩|⟨rfl,ha⟩|⟨rfl,ha⟩|⟨rfl,ha⟩|⟨rfl,ha⟩ <;>
    rcases route_cases hj with ⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩|⟨rfl,hb⟩
  all_goals first | rfl | (have e:=ha.symm.trans hb;cases e)
def residualLayout:Layout TwoResidualPrepare.Alphabet Alphabet:=
  ⟨⟨Sum.inl,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def candidateSlot (j:B):Bank:=match route j with | none=>.inr j | some k=>.inl k
def candidateLayout:Layout TwoDirectAllQueue.Alphabet Alphabet:=
  ⟨⟨candidateSlot,by
    intro i j h
    cases hi:route i <;> cases hj:route j <;> simp [candidateSlot,hi,hj] at h
    · exact h
    · subst_vars;exact route_inj hi hj⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine:Phase→Stmt
  | .residual p=>relocate residualLayout Phase.residual (fun _=>.candidates (.candidates (.sample (.sample (.copy .take))))) (TwoResidualPrepare.machine p)
  | .candidates p=>relocate candidateLayout Phase.candidates (fun _=>.done) (TwoDirectAllQueue.machine p)
  | .done=>.halt
def owners (a:A→List Bool) (b:B→List Bool):Bank→List Bool
  | .inl j=>a j
  | .inr j=>if (route j).isSome then [] else b j
def cfg (q:Option Phase) (a:A→List Bool) (b:B→List Bool):Cfg:=⟨q,none,owners a b⟩
theorem calls (p:Phase):stackCalls (machine p)≤5:=by
  cases p with
  | residual p=>rw [machine,relocate_calls];exact TwoResidualPrepare.stack_calls p
  | candidates p=>rw [machine,relocate_calls];exact TwoDirectAllQueue.calls p
  | _=>decide
variable {N r:ℕ}
def original (T:TwoTable N r N):List Bool:=DenseRowRead.markedDense (available T) (marks T)
def compactM (T:TwoTable N r N) (S:Finset (Fin r)):List Bool:=DenseRowRead.markedDense (available (relabelTwo T S)) (marks (relabelTwo T S))
def compactI (T:TwoTable N r N) (S:Finset (Fin r)):List Bool:=DenseRowRead.dense (available (relabelTwo T S))
def residualOutput (T:TwoTable N r N) (S:Finset (Fin r)):A→List Bool:=
  (TwoResidualPrepare.output N S.card (original T) (Bitmap.mask S) (compactM T S) (compactI T S)).stk
def before (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):B→List Bool:=
  (TwoDirectAllQueue.input (relabelTwo T S) x w).stk
def after (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):B→List Bool:=
  (TwoDirectAllQueue.output (relabelTwo T S) x w).stk
def outputResidual (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):A→List Bool:=
  fun j=>if j=.resultM then after T S x w (lib (.dense true)) else
    if j=.resultI then after T S x w (lib (.dense false)) else
    if j=.dim then after T S x w (lib .zeroN) else
    if j=.matrix TwoResidualMatrix.widthOwner then after T S x w (lib .zeroR) else
    if j=.size then after T S x w (lib .zeroC) else residualOutput T S j
def input (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):Cfg:=
  cfg (some (.residual (.copy .rows .take))) (TwoResidualPrepare.input N (original T) (Bitmap.mask S)).stk (before T S x w)
def middle (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):Cfg:=
  cfg (some (.candidates (.candidates (.sample (.sample (.copy .take)))))) (residualOutput T S) (before T S x w)
def output (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):Cfg:=
  cfg none (outputResidual T S x w) (after T S x w)
theorem before_projection (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):
    project candidateLayout (middle T S x w).stk=before T S x w:=by
  funext j
  change (owners (residualOutput T S) (before T S x w) (candidateSlot j)).map id=_
  rw [List.map_id]
  cases h:route j with
  | none=>simp [candidateSlot,h,owners]
  | some k=>
    rcases route_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals rfl
theorem after_projection (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):
    project candidateLayout (output T S x w).stk=after T S x w:=by
  funext j
  change (owners (outputResidual T S x w) (after T S x w) (candidateSlot j)).map id=_
  rw [List.map_id]
  cases h:route j with
  | none=>simp [candidateSlot,h,owners]
  | some k=>
    rcases route_cases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals rfl
theorem residual_stage (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w:ℕ):
    ∃ n≤TwoResidualPrepare.price N r,Ticks (TM2.step machine) n (input T S x w) (middle T S x w):=by
  obtain ⟨n,hn,h⟩:=TwoResidualPrepare.encoded_source T S
  have hr:Related residualLayout Phase.residual (fun _=>.candidates (.candidates (.sample (.sample (.copy .take)))))
      (TwoResidualPrepare.input N (original T) (Bitmap.mask S)) (input T S x w):=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((TwoResidualPrepare.input N (original T) (Bitmap.mask S)).stk j).map id=_
    rw [List.map_id]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next residualLayout Phase.residual (fun _=>.candidates (.candidates (.sample (.sample (.copy .take)))))
    TwoResidualPrepare.machine machine (fun _=>rfl) h hr
  have e:u=(middle T S x w).stk:=by
    funext j;cases j with
    | inl j=>have h:=congrFun hp j
             change (u (.inl j)).map id=(middle T S x w).stk (.inl j) at h
             simpa using h
    | inr j=>exact hf _ (by intro k e;cases e)
  subst u;exact ⟨n,hn,hu⟩
theorem candidates_stage (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N) (w n:ℕ)
    (h:Ticks (TM2.step TwoDirectAllQueue.machine) n (TwoDirectAllQueue.input (relabelTwo T S) x w)
      (TwoDirectAllQueue.output (relabelTwo T S) x w)):
    Ticks (TM2.step machine) (n+1) (middle T S x w) (output T S x w):=by
  have hr:Related candidateLayout Phase.candidates (fun _=>.done)
      (TwoDirectAllQueue.input (relabelTwo T S) x w) (middle T S x w):=
    ⟨rfl,rfl,before_projection T S x w⟩
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next candidateLayout Phase.candidates (fun _=>.done)
    TwoDirectAllQueue.machine machine (fun _=>rfl) h hr
  have e:u=(output T S x w).stk:=by
    funext j
    by_cases hj:∃ k,j=candidateSlot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun (after_projection T S x w) k
      change (u (candidateSlot k)).map id= _ at h1
      change ((output T S x w).stk (candidateSlot k)).map id= _ at h2
      simp only [List.map_id] at h1 h2
      exact h1.trans h2.symm
    · rw [hf j (fun k e=>hj ⟨k,e⟩)]
      cases j with
      | inl j=>
        have h1:j≠.resultM:=fun e=>hj ⟨lib (.dense true),by rw [e];rfl⟩
        have h2:j≠.resultI:=fun e=>hj ⟨lib (.dense false),by rw [e];rfl⟩
        have h3:j≠.dim:=fun e=>hj ⟨lib .zeroN,by rw [e];rfl⟩
        have h4:j≠.matrix TwoResidualMatrix.widthOwner:=fun e=>hj ⟨lib .zeroR,by rw [e];rfl⟩
        have h5:j≠.size:=fun e=>hj ⟨lib .zeroC,by rw [e];rfl⟩
        simp [output,middle,cfg,owners,outputResidual,h1,h2,h3,h4,h5]
      | inr j=>
        cases h:route j with
        | none=>exact (hj ⟨j,by simp [candidateSlot,h]⟩).elim
        | some k=>simp [output,middle,cfg,owners,h]
  subst u;exact ticks_join hu (ticks_one rfl)
theorem actual (X P J w:ℕ) (T:TwoTable N r N) (S:Finset (Fin r)) (x:Fin N)
    (hw:AxisCompactWidth.pivotWidth 0 J P≤w) (hwpos:0<w) (hP:P<2^w)
    (hNX:N≤X) (hrX:r≤X) (hNP:N≤P) (hrP:r≤P) (hN:0<N) (hS:S.Nonempty):
    ∃ n≤TwoResidualPrepare.price N r+TwoDirectAllQueue.price X P w (relabelTwo T S) x+1,
      Ticks (TM2.step machine) n (input T S x w) (output T S x w):=by
  obtain ⟨n,hn,h1⟩:=residual_stage T S x w
  have hs:S.card≤r:=by simpa using Finset.card_le_univ S
  obtain ⟨m,hm,h⟩:=TwoDirectAllQueue.actual X J P w (relabelTwo T S) x hw hwpos hP hNX (hs.trans hrX) hNP (hs.trans hrP) hN (Finset.card_pos.mpr hS)
  exact ⟨n+(m+1),by omega,ticks_join h1 (candidates_stage T S x w m h)⟩
end SharpSparseBases.Algorithm.Binary.TwoResidualCandidates

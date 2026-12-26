module
public import SharpSparseBases.AlgorithmMachineRawRationalInput
public import SharpSparseBases.AlgorithmMachineRawRationalCosts
public import SharpSparseBases.AlgorithmMachineTrialEvaluate
import Mathlib.Tactic

/-! Raw arbitrary-rational source preparation: sparse branch bypasses
all dense work; small branch computes actual cleared per-label costs
from the literal raw numerator/denominator header. The physical original
and retained incidence and initial static owners are exposed separately. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawRationalReady
open SharpSparseBases.Algorithm AxisClearedWeights
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
variable {d:ℕ}
abbrev h (d:ℕ):=d+2
inductive Bank (d:ℕ) | raw (k:RawRationalInput.Bank (h d)) | cost (k:RawRationalCosts.Bank (h d))
deriving DecidableEq,Repr,Fintype
inductive Phase (d:ℕ) | raw (q:RawRationalInput.Phase (h d)) | cost (q:RawRationalCosts.Phase (h d)) | done
deriving DecidableEq,Repr
instance (d:ℕ):Inhabited (Phase d):=⟨.done⟩
abbrev Alphabet (d:ℕ) (_:Bank d):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (d:ℕ):=TM2.Cfg (Alphabet d) (Phase d) Register
abbrev Stmt (d:ℕ):=TM2.Stmt (Alphabet d) (Phase d) Register
def numKey (i:Fin (h d)):Fin (3*(h d)+2):=⟨h d+2+i.val,by unfold h at *;omega⟩
def denKey (i:Fin (h d)):Fin (3*(h d)+2):=⟨2*(h d)+2+i.val,by unfold h at *;omega⟩
def rawHeader (i:Fin (3*(h d)+2)):Bank d:=.raw (.guard (.header (.field i)))
def costSlot:RawRationalCosts.Bank (h d)→Bank d
  | .axis i=>.raw (RawRationalInput.maskSlot (.axis i))
  | .num i=>rawHeader (numKey i)
  | .den i=>rawHeader (denKey i)
  | .seedWord=>rawHeader (RawGuard.nKey (3*(h d)))
  | k=>.cost k
def costBack:Bank d→RawRationalCosts.Bank (h d)
  | .raw (.expand (.unary j))=>if hj:0<j.val then .axis ⟨j.val-1,by omega⟩ else .seedWord
  | .raw (.guard (.header (.field j)))=>
    if hj:h d+2≤j.val ∧ j.val<2*(h d)+2 then .num ⟨j.val-(h d+2),by omega⟩
    else if hk:2*(h d)+2≤j.val then .den ⟨j.val-(2*(h d)+2),by omega⟩ else .seedWord
  | .cost k=>k | _=>.seedWord
theorem cost_inverse:Function.LeftInverse (costBack (d:=d)) costSlot:=by
  intro k;cases k with
  | axis i=>simp [costSlot,costBack,RawRationalInput.maskSlot,RawRationalInput.axisIndex]
  | num i=>
    have H:h d+2≤(numKey i).val ∧ (numKey i).val<2*(h d)+2:=by dsimp [numKey];omega
    simp only [costSlot,rawHeader,costBack,dite_eq_left H];congr 1;apply Fin.ext;dsimp [numKey];omega
  | den i=>
    have H:¬(h d+2≤(denKey i).val ∧ (denKey i).val<2*(h d)+2):=by dsimp [denKey];omega
    have H':2*(h d)+2≤(denKey i).val:=by dsimp [denKey];omega
    simp only [costSlot,rawHeader,costBack,dite_eq_right H,dite_eq_left H'];congr 1;apply Fin.ext;dsimp [denKey];omega
  | seedWord=>rfl
  | _=>rfl
def rawLayout (d:ℕ):Layout (RawRationalInput.Alphabet (h d)) (Alphabet d):=
  ⟨⟨Bank.raw,fun _ _ e=>Bank.raw.inj e⟩,fun _=>Equiv.refl Bool⟩
def costLayout (d:ℕ):Layout (RawRationalCosts.Alphabet (h d)) (Alphabet d):=
  ⟨⟨costSlot,cost_inverse.injective⟩,fun _=>Equiv.refl Bool⟩
def nextPhase (d:ℕ) (r:Register):Phase d:=
  if r.getD false then .done else .cost (.seed (.field (.read true)))
def machine :Phase d→Stmt d
  | .raw q=>relocate (rawLayout d) Phase.raw (nextPhase d) (RawRationalInput.machine q)
  | .cost q=>relocate (costLayout d) Phase.cost (fun _=>.done) (RawRationalCosts.machine q)
  | .done=>.halt
def headerFields (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction):
    Fin (3*(h d)+2)→List Bool:=fun j=>
  if j.val=0 then bits w N else if j.val=1 then bits w m
  else if hj:j.val<h d+2 then bits w (sizes ⟨j.val-2,by unfold h at *;omega⟩)
  else if hk:j.val<2*(h d)+2 then bits w (fr ⟨j.val-(h d+2),by omega⟩).numerator.toNat
  else bits w (fr ⟨j.val-(2*(h d)+2),by omega⟩).denominator
theorem header_N (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction):
    headerFields w N m sizes fr (RawGuard.nKey (3*(h d)))=bits w N:=rfl
theorem header_m (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction):
    headerFields w N m sizes fr (RawGuard.mKey (3*(h d)))=bits w m:=rfl
theorem header_sizes (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction) (i:Fin (h d+1)):
    headerFields w N m sizes fr (RawRationalInput.fieldKey i)=bits w (RawRationalInput.expandSizes m sizes i):=by
  refine Fin.cases rfl (fun j=>?_) i
  have h0:(RawRationalInput.fieldKey j.succ).val≠0:=by dsimp [RawRationalInput.fieldKey];omega
  have h1:(RawRationalInput.fieldKey j.succ).val≠1:=by dsimp [RawRationalInput.fieldKey];omega
  have h2:(RawRationalInput.fieldKey j.succ).val<h d+2:=by dsimp [RawRationalInput.fieldKey];omega
  simp only [headerFields,ite_eq_right h0,ite_eq_right h1,dite_eq_left h2,RawRationalInput.expandSizes,Fin.cases_succ]
  apply congrArg (fun i=>bits w (sizes i));apply Fin.ext;dsimp [RawRationalInput.fieldKey];omega
theorem header_num (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction) (i:Fin (h d)):
    headerFields w N m sizes fr (numKey i)=bits w (fr i).numerator.toNat:=by
  have h0:(numKey i).val≠0:=by dsimp [numKey];omega
  have h1:(numKey i).val≠1:=by dsimp [numKey];omega
  have h2:¬(numKey i).val<h d+2:=by dsimp [numKey];omega
  have h3:(numKey i).val<2*(h d)+2:=by dsimp [numKey];omega
  simp only [headerFields,ite_eq_right h0,ite_eq_right h1,dite_eq_right h2,dite_eq_left h3];apply congrArg (fun i=>bits w (fr i).numerator.toNat);apply Fin.ext;dsimp [numKey];omega
theorem header_den (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction) (i:Fin (h d)):
    headerFields w N m sizes fr (denKey i)=bits w (fr i).denominator:=by
  have h0:(denKey i).val≠0:=by dsimp [denKey];omega
  have h1:(denKey i).val≠1:=by dsimp [denKey];omega
  have h2:¬(denKey i).val<h d+2:=by dsimp [denKey];omega
  have h3:¬(denKey i).val<2*(h d)+2:=by dsimp [denKey];omega
  simp only [headerFields,ite_eq_right h0,ite_eq_right h1,dite_eq_right h2,dite_eq_right h3];apply congrArg (fun i=>bits w (fr i).denominator);apply Fin.ext;dsimp [denKey];omega
def input (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction) (rs:List SparseExpand.Request):Cfg d:=
  ⟨some (.raw (.guard (.header (RawHeader.phaseAt (3*(h d)+2) 0)))),none,fun
    | .raw k=>(RawRationalInput.input (headerFields w N m sizes fr) rs).stk k
    | _=>[]⟩

def originalKey (d:ℕ):Bank d:=.raw (RawRationalInput.incidenceSlot (.expand .output))
def retainedKey (d:ℕ):Bank d:=.raw (RawRationalInput.incidenceSlot (.thin .output))
def trialSlot (retained:Bool):TrialEvaluate.Field→Bank d
  | .incidence=>if retained then retainedKey d else originalKey d
  | .weights=>.cost .weights | .D=>.cost .D
  | .residual=>.raw (RawRationalInput.maskSlot .residual)
  | .zeroNum=>.cost .zeroNum | .zeroCount=>.cost .zeroCount

def costsPrice (w:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction):ℕ:=
  (2*w+5)+(2*w+3)+((d+2)*(2*w+4)+(RawRationalCosts.dsWire fr w).length+4)+
      (3*(RawRationalCosts.dsWire fr w).length+4+(d+2)*(20*w^2+21*w+9)+w+4)+
      ((d+2)*AxisClearLoop.axisPrice (d+2) w (RawRationalCosts.dsWire fr w).length+1)+
      (2*w+3)+(3*w+4)+((List.ofFn sizes).sum*(6*w+11)+3*(d+2)+1)+1
theorem encoded_small (w N m:ℕ) (hw:0<w) (hn:N<2^w) (hm:0<m) (hmb:m<2^w) (hpow:m^(2*(h d))<2^w)
    (sizes:Fin (h d)→ℕ) (hsize:∀i,sizes i≤N) (hmN:m≤N) (hsmall:N≤m^(2*(h d)))
    (fr:Fin (h d)→Fraction) (hnonneg:∀i,0≤(fr i).numerator)
    (hnum:∀i,(fr i).numerator.toNat<2^w) (hden:∀i,(fr i).denominator<2^w)
    (hC:∀i,cleared fr i<2^w) (hD:common fr<2^w)
    (rs:List SparseExpand.Request) (hr:∀ a∈SparseExpand.decodeRequests rs,∀ b∈a,b.length=h d):
    ∃ n≤RawRationalInput.smallClock w m sizes (headerFields w N m sizes fr) rs+costsPrice w sizes fr+1,
    ∃ z,Ticks (TM2.step machine) n (input w N m sizes fr rs) ⟨none,none,z⟩ ∧
      z (originalKey d)=Recount.recountWire (SparseExpand.decodeRequests rs) ∧
      z (retainedKey d)=ThinScan.outputWire (SparseExpand.decodeRequests rs) ∧
      (∀ k,z (.raw (RawRationalInput.maskSlot k))=(InitialMasks.output sizes m).stk k) ∧
      (∀ k,z (costSlot k)=(RawRationalCosts.output sizes fr w N).stk k):=by
  obtain ⟨n,hn',s,hr1,sN,sOrig,sRet,sMask,sExtra⟩:=RawRationalInput.encoded_small w N m hw hn hm hmb hpow
    sizes hsize hmN hsmall (headerFields w N m sizes fr) (header_N w N m sizes fr) (header_m w N m sizes fr)
    (header_sizes w N m sizes fr) rs hr
  obtain ⟨u,hu,hP,hF⟩:=halt_to_next (rawLayout d) Phase.raw (nextPhase d)
    RawRationalInput.machine machine (fun _=>rfl) hr1 (b:=input w N m sizes fr rs)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have eq (k:RawRationalInput.Bank (h d)):u (.raw k)=s k:=by
    have e:=congrFun hP k;change List.map id _=_ at e;rw [List.map_id] at e;exact e
  have hcost:∀ k,u (costSlot k)=(RawRationalCosts.input sizes fr w N).stk k:=by
    intro k
    cases k with
    | axis i=>exact (eq _).trans (sMask (.axis i))
    | seedWord=>exact (eq _).trans sN
    | num i=>exact (eq _).trans ((sExtra (numKey i) (by dsimp [numKey];omega)).trans (header_num w N m sizes fr i))
    | den i=>exact (eq _).trans ((sExtra (denKey i) (by dsimp [denKey];omega)).trans (header_den w N m sizes fr i))
    | _=>exact hF _ (by intro j e;cases e)
  obtain ⟨t,ht,hr2⟩:=RawRationalCosts.encoded sizes fr w N hw hnonneg hnum hden hC hD
  obtain ⟨z,hz,zP,zF⟩:=halt_to_next (costLayout d) Phase.cost (fun _=>.done) RawRationalCosts.machine machine
    (fun _=>rfl) hr2 (b:=⟨some (.cost (.seed (.field (.read true)))),none,u⟩)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];exact hcost k)
  have eq2 (k:RawRationalCosts.Bank (h d)):z (costSlot k)=(RawRationalCosts.output sizes fr w N).stk k:=by
    have e:=congrFun zP k;change List.map id _=_ at e;rw [List.map_id] at e;exact e
  have hstop:Ticks (TM2.step machine) 1 (⟨some .done,none,z⟩:Cfg d) ⟨none,none,z⟩:=ticks_one rfl
  refine ⟨n+t+1,by unfold costsPrice;omega,z,ticks_join (ticks_join hu hz) hstop,?_,?_,?_,eq2⟩
  · exact (zF _ (by intro j e;cases j <;> cases e)).trans ((eq _).trans sOrig)
  · exact (zF _ (by intro j e;cases j <;> cases e)).trans ((eq _).trans sRet)
  · intro k
    cases k with
    | axis i=>exact eq2 (.axis i)
    | targets=>
      exact (zF _ (by intro j e;cases j with
        | axis i=>exact (RawRationalInput.axis_target_ne i (ExpandFields.Bank.unary.inj (RawRationalInput.Bank.expand.inj (Bank.raw.inj e))).symm).elim
        | _=>cases e)).trans ((eq _).trans (sMask .targets))
    | saved | mask | residual | radix _ | spare=>
      exact (zF _ (by intro j e;cases j <;> cases e)).trans ((eq _).trans (sMask _))

theorem encoded_large (w N m:ℕ) (hw:0<w) (hn:N<2^w) (hm:0<m) (hmb:m<2^w) (hpow:m^(2*(h d))<2^w)
    (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction) (rs:List SparseExpand.Request) (hlarge:m^(2*(h d))<N):
    ∃ n≤RawHeader.costFrom (headerFields w N m sizes fr) 0+1+(2*w+5)+1+SparseFallback.clock w (h d) rs+3,
      ∃ z,Ticks (TM2.step machine) n (input w N m sizes fr rs) ⟨none,some true,z⟩ ∧
      z (.raw (.guard (RawGuard.guardSlot (.reps .output))))=(SparseRepresentatives.output rs).stk .output ∧
      (∀ k,z (.cost k)=[]):=by
  obtain ⟨n,hn',s,hr1,sOut,_⟩:=RawRationalInput.encoded_large w N m hw hn hm hmb hpow
    (headerFields w N m sizes fr) (header_N w N m sizes fr) (header_m w N m sizes fr) rs hlarge
  obtain ⟨u,hu,hP,hF⟩:=halt_to_next (rawLayout d) Phase.raw (nextPhase d)
    RawRationalInput.machine machine (fun _=>rfl) hr1 (b:=input w N m sizes fr rs)
    (by refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl)
  have hstop:Ticks (TM2.step machine) 1 (⟨some .done,some true,u⟩:Cfg d) ⟨none,some true,u⟩:=ticks_one rfl
  refine ⟨n+1,by omega,u,ticks_join hu hstop,?_,?_⟩
  · have e:=congrFun hP (.guard (RawGuard.guardSlot (.reps .output)));change List.map id _=_ at e;rw [List.map_id] at e;exact e.trans sOut
  · intro k;exact hF _ (by intro j e;cases e)
end SharpSparseBases.Algorithm.Binary.RawRationalReady

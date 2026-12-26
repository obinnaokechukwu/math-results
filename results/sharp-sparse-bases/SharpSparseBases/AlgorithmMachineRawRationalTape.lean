module
public import SharpSparseBases.AlgorithmMachineRawRationalReady
public import SharpSparseBases.AlgorithmMachineRawSmallPrep
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
namespace RawRationalFiniteInstances
noncomputable section
deriving instance Fintype for MultiplierProduct.Phase
deriving instance Fintype for PreparedMultiplier.Phase
deriving instance Fintype for SelectedMultiplier.Phase
deriving instance Fintype for AxisDenomWire.Phase
deriving instance Fintype for AxisDenomProduct.Phase
deriving instance Fintype for AxisSelectedWeight.Phase
deriving instance Fintype for AxisClearLoop.Phase
deriving instance Fintype for RawRationalCosts.Phase
deriving instance Fintype for RawRationalReady.Phase
end
end RawRationalFiniteInstances
namespace RawRationalCosts
open CountedStackCompiler StackLinker
theorem stack_calls {h:ℕ} (p:Phase h):stackCalls (machine p)≤4:=by
  cases p with
  | seed q=>
    rw [machine,relocate_calls]
    cases q with
    | field q=>rw [RawSeedWords.machine,relocate_calls];exact InitialMaskField.stack_calls false q
    | _=>decide
  | seedCopy q | dCopy q | zeroCopy q=>rw [machine,relocate_calls];exact (CopyWord.stack_calls q).trans (by decide)
  | wire q=>rw [machine,relocate_calls];exact AxisDenomWire.stack_calls q
  | product q=>rw [machine,relocate_calls];exact (AxisDenomProduct.stack_calls q).trans (by decide)
  | clear q=>rw [machine,relocate_calls];exact (AxisClearLoop.stack_calls q).trans (by decide)
  | costs q=>rw [machine,relocate_calls];exact (AxisClearedCostWire.stack_calls q).trans (by decide)
  | done=>simp [machine,stackCalls]
end RawRationalCosts
namespace RawRationalReady
open SharpSparseBases.Algorithm AxisClearedWeights
open Turing StackLinker Turing.TM2to1 CountedStackCompiler
open CountedTapeShuttle (TapeCfg)
open ConditionalTM2 (Ticks ticks_join ticks_one)
variable {d:ℕ}
theorem stack_calls (p:Phase d):stackCalls (machine p)≤2*(h d)+4:=by
  cases p with
  | raw q=>rw [machine,relocate_calls];exact RawRationalInput.stack_calls q
  | cost q=>rw [machine,relocate_calls];exact (RawRationalCosts.stack_calls q).trans (by omega)
  | done=>simp [machine,stackCalls]
private theorem stmt_support (q:Stmt d):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support (d:ℕ):∃ S,TM1.Supports (tr (@machine d)) S:=by
  have H:TM2.Supports (@machine d) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ H⟩
def size (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction) (rs:List SparseExpand.Request):ℕ:=
  RawGuard.size (headerFields w N m sizes fr) rs
theorem input_bound (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction) (rs:List SparseExpand.Request):
    Bounded (input w N m sizes fr rs).stk (size w N m sizes fr rs):=by
  intro k;cases k with
  | raw k=>
    cases k with
    | guard k=>exact RawGuard.input_bound (headerFields w N m sizes fr) rs k
    | _=>simp [input,RawRationalInput.input,size]
  | cost k=>simp [input,size]
theorem bitField_length (xs:List Bool):(CoeffLoad.bitField xs).length=2*xs.length+1:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [CoeffLoad.bitField,ih];omega
theorem dsWire_length (fr:Fin (h d)→Fraction) (w:ℕ):
    (RawRationalCosts.dsWire fr w).length=(h d)*(2*w+2)+1:=by
  have H (xs:List ℕ):(xs.flatMap (fun y=>true::CoeffLoad.bitField (bits w y).reverse)).length=xs.length*(2*w+2):=by
    induction xs with
    | nil=>simp
    | cons x xs ih=>simp [List.flatMap_cons,bitField_length,bits_length,ih,Nat.add_mul];omega
  unfold RawRationalCosts.dsWire MultiplierProduct.wire
  rw [List.length_append,H]
  simp [AxisSelectedWeight.ds,h]
def rawPrice (d S w m:ℕ):ℕ:=
  RawGuard.price S w (h d)+1+((h d+1)*GuardedExpand.guardedPrice w (h d) m+1)+
    RawIncidencePrep.polynomial S (h d*m^(2*(h d)))+(2*(h d*m^(2*(h d)))+3*(h d)+(2*m+3)+1)+1
def costBound (d w m:ℕ):ℕ:=
  let l:=(h d)*(2*w+2)+1
  (2*w+5)+(2*w+3)+((d+2)*(2*w+4)+l+4)+
    (3*l+4+(d+2)*(20*w^2+21*w+9)+w+4)+
    ((d+2)*AxisClearLoop.axisPrice (d+2) w l+1)+
    (2*w+3)+(3*w+4)+(h d*m^(2*(h d))*(6*w+11)+3*(d+2)+1)+1
theorem cost_bound (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction)
    (hsize:∀i,sizes i≤N) (hsmall:N≤m^(2*(h d))):
    costsPrice w sizes fr≤costBound d w m:=by
  have H:=RawSmallPrep.size_sum_bound sizes (m^(2*(h d))) (fun i=>(hsize i).trans hsmall)
  unfold costsPrice costBound
  rw [dsWire_length]
  dsimp only
  have Hm:=Nat.mul_le_mul_right (6*w+11) H
  omega
theorem raw_bound (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction) (hsize:∀i,sizes i≤N)
    (hsmall:N≤m^(2*(h d))) (rs:List SparseExpand.Request)
    (hrank:∀ r∈rs,∀ c∈r,∀ b∈c,value b≤h d*N):
    RawRationalInput.smallClock w m sizes (headerFields w N m sizes fr) rs≤rawPrice d (size w N m sizes fr rs) w m:=by
  have hHeader:=RawHeader.header_cost (headerFields w N m sizes fr)
  have hsum:=RawSmallPrep.size_sum_bound sizes (m^(2*(h d))) (fun i=>(hsize i).trans hsmall)
  have hInc:=RawIncidencePrep.clock_bound rs (h d*m^(2*(h d))) (fun r hr c hc b hb=>(hrank r hr c hc b hb).trans (Nat.mul_le_mul_left (h d) hsmall))
  have hWire:(SparseRepresentatives.inputWire rs).length≤size w N m sizes fr rs:=by unfold size RawGuard.size;omega
  have hInc2:=RawSmallPrep.rawIncidence_poly_mono (K:=h d*m^(2*(h d))) hWire
  unfold size RawGuard.size at hInc2
  unfold RawRationalInput.smallClock rawPrice RawGuard.price size RawGuard.size SparseFallback.clock
  rw [InitialMasks.cost_eq]
  omega
def polyPrice (d S:ℕ):ℕ:=rawPrice d S S S+costBound d S S+1
def bitClock (d S:ℕ):ℕ:=
  let n:=polyPrice d S
  n*(1+(2*(h d)+4)*(2*(S+(2*(h d)+4)*n)+3))
theorem width_le_size (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction) (rs:List SparseExpand.Request):
    w≤size w N m sizes fr rs:=by
  have hp:=RawHeader.pending_step (headerFields w N m sizes fr) 0 (by unfold h;omega)
  have he:RawHeader.wireFrom (headerFields w N m sizes fr) 0=
    FieldParse.wire (bits w N)++RawHeader.wireFrom (headerFields w N m sizes fr) 1:=by
    rw [RawHeader.wireFrom,hp];rfl
  unfold size RawGuard.size
  rw [he]
  simp [FieldParse.wire,bits_length]
  omega
theorem polyPrice_le (d S w m:ℕ) (hw:w≤S) (hm:m≤S):
    rawPrice d S w m+costBound d w m+1≤polyPrice d S:=by
  unfold polyPrice rawPrice costBound RawGuard.price FixedPower.clock FixedPower.roundClock GuardedExpand.guardedPrice GuardedExpand.price
    RawIncidencePrep.polynomial SparseExpand.polynomial ThinScan.polynomial ThinScan.candidateLimit AxisClearLoop.axisPrice
  dsimp only
  gcongr

theorem static_views (w N m:ℕ) (sizes:Fin (h d)→ℕ) (fr:Fin (h d)→Fraction) (rs:List SparseExpand.Request)
    (z:Bank d→List Bool)
    (hO:z (originalKey d)=Recount.recountWire (SparseExpand.decodeRequests rs))
    (hR:z (retainedKey d)=ThinScan.outputWire (SparseExpand.decodeRequests rs))
    (hM:∀ k,z (.raw (RawRationalInput.maskSlot k))=(InitialMasks.output sizes m).stk k)
    (hC:∀ k,z (costSlot k)=(RawRationalCosts.output sizes fr w N).stk k):
    (∀ f,z (trialSlot false f)=TrialEvaluate.staticWords w (common fr) (RawRationalCosts.values sizes fr)
      (SparseExpand.decodeRequests rs) (List.replicate m true) f) ∧
    (∀ f,z (trialSlot true f)=(match f with
      | .incidence=>ThinScan.outputWire (SparseExpand.decodeRequests rs)
      | _=>TrialEvaluate.staticWords w (common fr) (RawRationalCosts.values sizes fr) (SparseExpand.decodeRequests rs) (List.replicate m true) f)):=by
  constructor <;> intro f <;> cases f
  all_goals first | exact hO | exact hR | exact hM .residual | exact hC .weights | exact hC .D | exact hC .zeroNum | exact hC .zeroCount

theorem encoded_small_bit_time (w N:ℕ) (hw:0<w) (hn:N<2^w)
    (sizes:Fin (h d)→ℕ) (hsize:∀i,sizes i≤N) (fr:Fin (h d)→Fraction)
    (hnonneg:∀i,0≤(fr i).numerator) (hnum:∀i,(fr i).numerator.toNat<2^w)
    (hden:∀i,(fr i).denominator<2^w) (hC:∀i,cleared fr i<2^w) (hD:common fr<2^w)
    (rs:List SparseExpand.Request) (hm:0<rs.length) (hmb:rs.length<2^w)
    (hpow:rs.length^(2*(h d))<2^w) (hmN:rs.length≤N) (hsmall:N≤rs.length^(2*(h d)))
    (hr:∀a∈SparseExpand.decodeRequests rs,∀ b∈a,b.length=h d)
    (hrank:∀r∈rs,∀c∈r,∀b∈c,value b≤h d*N):
    let S:=size w N rs.length sizes fr rs
    ∃ z:TapeCfg (Alphabet d) (Phase d) Register,∃ t≤bitClock d S,∃ s,
      TrCfg (⟨none,none,s⟩:Cfg d) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape S (input w N rs.length sizes fr rs)) z ∧
      s (originalKey d)=Recount.recountWire (SparseExpand.decodeRequests rs) ∧
      s (retainedKey d)=ThinScan.outputWire (SparseExpand.decodeRequests rs) ∧
      (∀k,s (.raw (RawRationalInput.maskSlot k))=(InitialMasks.output sizes rs.length).stk k) ∧
      (∀k,s (costSlot k)=(RawRationalCosts.output sizes fr w N).stk k):=by
  intro S
  obtain ⟨n,hn',s,hT,hO,hR,hM,hCosts⟩:=encoded_small w N rs.length hw hn hm hmb hpow sizes hsize hmN hsmall fr hnonneg hnum hden hC hD rs hr
  have hB:=input_bound w N rs.length sizes fr rs
  have hRaw:=raw_bound w N rs.length sizes fr hsize hsmall rs hrank
  have hCost:=cost_bound w N rs.length sizes fr hsize hsmall
  have hwS:=width_le_size w N rs.length sizes fr rs
  have hmS:rs.length≤S:=by unfold S size RawGuard.size;have H:=RawSmallPrep.request_count_le rs;omega
  have hN':n≤polyPrice d S:=(by
    have H:=polyPrice_le d S w rs.length hwS hmS
    change n≤polyPrice d S
    change _≤rawPrice d S w rs.length at hRaw
    omega)
  obtain ⟨z,t,ht,hrel,hRun⟩:=translate_run machine hT (packedTape_related _ _ hB) _ (2*(h d)+4) hB stack_calls
  refine ⟨z,t,ht.trans ?_,s,hrel,hRun,hO,hR,hM,hCosts⟩
  dsimp [bitClock]
  rw [Nat.mul_comm n (2*(h d)+4)]
  gcongr
end RawRationalReady
end SharpSparseBases.Algorithm.Binary

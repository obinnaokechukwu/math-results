module
public import SharpSparseBases.AlgorithmMachineAdaptiveRationalEntry
public import SharpSparseBases.AlgorithmMachineAdaptiveCompactClock
import Mathlib.Tactic
/-! Ordinary finite compiler and original compact input polynomial, with
the actual source generator's bit-time/finite-control contract explicit.
All other stages have the actual checked transition proofs. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
namespace AdaptiveRationalFiniteInstances
noncomputable section
deriving instance Fintype for AdaptiveScheduler.Phase
deriving instance Fintype for AdaptiveRationalHost.Phase
end
end AdaptiveRationalFiniteInstances
namespace AdaptiveRationalHost
open SharpSparseBases.Algorithm RawSmallSource RawAuxiliarySource AxisClearedWeights
open Turing Turing.TM2to1 StackLinker CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
variable {d:ℕ} {X G:Type} [DecidableEq X]
def callBound (d calls:ℕ):ℕ:=2*(d+2)+4+calls
omit [DecidableEq X] in
theorem stack_calls (save:X) (gen:Bool→G→TM2.Stmt (Alphabet d X) G Register) (start:Bool→G)
    (calls:ℕ) (hg:∀side q,stackCalls (gen side q)≤calls) (p:Phase d G):
    stackCalls (machine save gen start p)≤callBound d calls:=by
  cases p with
  | raw q=>rw [machine,relocate_calls];exact (RawRationalGlobal.stack_calls q).trans (by unfold callBound;omega)
  | loop q=>
    rw [machine,relocate_calls]
    change stackCalls (AdaptiveScheduler.machine _ _ gen start q)≤_
    cases q with
    | check side q=>rw [AdaptiveScheduler.machine,relocate_calls];exact (ResidualCheck.stack_calls q).trans (by unfold callBound;omega)
    | reset side=>simp [AdaptiveScheduler.machine,stackCalls,callBound]
    | generate side q=>rw [AdaptiveScheduler.machine,relocate_calls];exact (hg side q).trans (by unfold callBound;omega)
    | feedback side q=>rw [AdaptiveScheduler.machine,relocate_calls];exact (RoundFeedbackKernel.stack_calls q).trans (by unfold callBound;omega)
    | done side=>simp [AdaptiveScheduler.machine,stackCalls,callBound]
  | done | large=>simp [machine,stackCalls,callBound]
omit [DecidableEq X] in
private theorem stmt_support [Fintype G] (q:Stmt d X G):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support [Fintype X] [Fintype G] (save:X) (gen:Bool→G→TM2.Stmt (Alphabet d X) G Register) (start:Bool→G):
    ∃ S,TM1.Supports (tr (machine save gen start)) S:=by
  have H:TM2.Supports (machine save gen start) Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports _ H⟩
def totalBound (d S Gtime:ℕ):ℕ:=RawRationalGlobal.polyPrice d (paddedBound d S)+
  AdaptiveScheduler.loopClock (ambientBound d S) (ambientBound d S) Gtime (roundBound d S)+1
def ordinaryClock (d S Gtime calls:ℕ):ℕ:=
  let n:=totalBound d S Gtime
  let c:=callBound d calls
  n*(1+c*(2*(paddedBound d S+c*n)+3))
theorem ambient_source (N C:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction)
    (hLen:qs.length=C) (hsmall:N≤C^(2*(d+2))) (hsize:∀i,sizes i≤N) (hCN:C≤N):
    C≤ambientBound d (AxisCompactWidth.augmentedSize N C sizes qs fr):=by
  have H:=AxisCompactWidth.small_guard_bound N sizes qs fr (by simpa [hLen] using hsmall) hsize (by simpa [hLen] using hCN)
  rw [hLen] at H
  exact H.2.1.trans (Nat.pow_le_pow_left (by omega) _)
theorem padded_source (N C:ℕ) (sizes:Fin (d+2)→ℕ) (qs:List Recount.Request) (fr:Fin (d+2)→Fraction) (hLen:qs.length=C):
    let S:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let w:=2*u+1
    RawRationalReady.size w N C sizes fr (SparseExpand.encodeBinary w qs)≤paddedBound d S:=by
  intro S u w
  rw [RawRationalReady.size_eq]
  have h1:=RawPadding.padded_size_bound w N C sizes qs
  have h2:=AxisCompactWidth.padded_cost_bound fr w
  have hsum:=Nat.add_le_add h1 h2
  rw [←Nat.mul_add] at hsum
  have hwEq:u=RawPadding.chooseWidth (fun _=>RawArithmeticBudget.P_common (d+2) S) N C sizes qs:=by simp [u,RawArithmeticBudget.weightedWidth,S,hLen]
  have hU:=RawPadding.chooseWidth_bound (fun _=>RawArithmeticBudget.P_common (d+2) S) N C sizes qs
  rw [←hwEq] at hU
  have hS:RawPadding.compactSize N C sizes qs≤S:=by unfold S AxisCompactWidth.augmentedSize;omega
  have hu:u≤upperWidth d S:=by
    unfold upperWidth
    exact hU.trans (by have H:=Nat.mul_le_mul_left (2*(d+2)+4) hS;omega)
  have hF:RawPadding.factor w≤4*upperWidth d S+5:=by unfold RawPadding.factor w;omega
  unfold paddedBound
  exact hsum.trans (Nat.mul_le_mul_right S hF)
variable {R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
theorem encoded_original_source_one_tape (save:X) (gen:Bool→G→TM2.Stmt (Alphabet d X) G Register) (start:Bool→G)
    (calls:ℕ) (hCalls:∀side q,stackCalls (gen side q)≤calls)
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i) (hnd:∀i,(order i).Nodup)
    (seed:∀i,Z i) (hR:R≤N) (hZ:∀i,Fintype.card (Z i)≤N) (hC:0<C) (hCN:C≤N) (hsmall:N≤C^(2*(d+2))) (hN:0<N)
    (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hndInc:∀c,(inc c).Nodup) (hE:∀c,inc c≠[])
    (fr:Fin (d+2)→Fraction) (costMid:Fin d→ℚ) (costLast:ℚ)
    (hn:∀i,0≤(fr i).numerator) (hrow:(fr 0).value=1) (hmid:∀i,(fr i.castSucc.succ).value=costMid i)
    (hlast:(fr (Fin.last (d+1))).value=costLast)
    (I:(Bank d X→List Bool)→Prop) (Gtime:ℕ)
    (hI:∀s z,I s→(∀j,(∀k,j≠roundSlot k)→z j=s j)→I z)
    (generate:Finset (Fin C)→List (Trial (Fin C) (Box (R:=R) (N:=N) (Z:=Z))))
    (hGenerate:generate=sourceGenerator order ho seed inc N hN costMid costLast):
    let sizes:=axisSizes R N order
    let qs:=reqs order inc
    let S0:=AxisCompactWidth.augmentedSize N C sizes qs fr
    let u:=RawArithmeticBudget.weightedWidth N sizes qs fr
    let w:=2*u+1
    let raw:=SparseExpand.encodeBinary w qs
    let O:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
    let req:=reqs order (ThinScan.sourceRetained inc)
    let weights:=RawRationalCosts.values sizes fr
    let Ready:=ready save I O u (common fr) weights req
    let Generated:=generated save I O u (common fr) weights req generate
    (∀s,rawSnapshot order inc fr w s→I (rawOwners s)) →
    (∀side current r s,r.Nonempty→Ready side current r s→
      ∃ n≤Gtime,∃ z,Ticks (TM2.step (gen side)) n ⟨some (start side),none,s⟩ ⟨none,none,z⟩ ∧ Generated side current r z) →
    ∃ out,sourceProgram order ho seed inc N hN costMid costLast=some out ∧
      ∃ t≤ordinaryClock d S0 Gtime calls,∃ side z,∃ tape:TapeCfg (Alphabet d X) (Phase d G) Register,
        TrCfg (cfg none none z) tape ∧
        Ticks (TM1.step (tr (machine save gen start))) t
          (packedTape (paddedBound d S0)
          (cfg (some (.raw (.ready (.raw (.guard (.header (RawHeader.phaseAt (3*(d+2)+2) 0))))))) none
            (rawOwners (RawRationalGlobal.input w N C sizes fr raw).stk))) tape ∧
        Ready side out ∅ z ∧
        z (roundSlot (.inner (DynamicLoop.swap side .current)))=Recount.sourceRow O out ∧
        z (roundSlot (.inner (DynamicLoop.swap side DynamicRound.residualBank)))=Bitmap.mask (∅:Finset (Fin C)) :=by
  intro sizes qs S0 u w raw O req weights Ready Generated hInit hGen
  obtain ⟨out,hout,n,hn',side,z,hRun,hReady,hMask,hResidual⟩:=
    encoded_original_source save gen start order ho hnd seed hR hZ hC hCN hsmall hN inc hndInc hE fr costMid costLast
      hn hrow hmid hlast I Gtime hI generate hGenerate hInit hGen
  have hLen:qs.length=C:=by simp [qs,reqs,Recount.sourceRequests]
  have hPad:=padded_source N C sizes qs fr hLen
  have hZ':∀i,(order i).length≤N:=fun i=>(order_length_card order ho hnd i).trans_le (hZ i)
  have hC':C≤ambientBound d S0:=ambient_source N C sizes qs fr hLen hsmall (axisSizes_le order hR hZ') hCN
  have hF:=compact_source_round_bound order ho hnd hR hZ hCN hsmall inc fr
  have htime:n≤totalBound d S0 Gtime:=by
    have H:AdaptiveScheduler.loopClock C C Gtime (RoundFeedbackKernel.sourceRoundBound (C:=C) (R:=R) (N:=N) u order weights req O.length)
      ≤AdaptiveScheduler.loopClock (ambientBound d S0) (ambientBound d S0) Gtime (roundBound d S0):=by
      unfold AdaptiveScheduler.loopClock
      gcongr
    change n≤RawRationalGlobal.polyPrice d (paddedBound d S0)+AdaptiveScheduler.loopClock C C Gtime
      (RoundFeedbackKernel.sourceRoundBound (C:=C) (R:=R) (N:=N) u order weights req O.length)+1 at hn'
    unfold totalBound
    omega
  let a:Cfg d X G:=cfg (some (.raw (.ready (.raw (.guard (.header (RawHeader.phaseAt (3*(d+2)+2) 0))))))) none
    (rawOwners (RawRationalGlobal.input w N C sizes fr raw).stk)
  have hb:Bounded a.stk (paddedBound d S0):=by
    intro k
    cases k with
    | inl k=>exact (RawRationalGlobal.input_bound w N C sizes fr raw k).trans hPad
    | inr k=>simp [a,cfg,rawOwners]
  obtain ⟨tape,t,ht,hrel,hExec⟩:=translate_run (machine save gen start) hRun (packedTape_related _ _ hb) _
    (callBound d calls) hb (stack_calls save gen start calls hCalls)
  refine ⟨out,hout,t,ht.trans ?_,side,z,tape,hrel,hExec,hReady,hMask,hResidual⟩
  dsimp [ordinaryClock]
  rw [Nat.mul_comm n (callBound d calls)]
  gcongr

end AdaptiveRationalHost
end SharpSparseBases.Algorithm.Binary

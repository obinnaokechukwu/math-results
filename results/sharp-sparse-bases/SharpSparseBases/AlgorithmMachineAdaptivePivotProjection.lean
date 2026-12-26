module
public import SharpSparseBases.AlgorithmMachineAdaptivePivotPark
public import SharpSparseBases.AlgorithmMachineRawRationalWeightSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm PivotRawAttemptRoute PivotRawAttemptMachine AxisClearedWeights RawSmallSource RawAuxiliarySource
variable {d:ℕ} {X:Type} [DecidableEq X] {R N C:ℕ} {Z:Fin d→Type}
variable [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem pivot_axis_sizes (order:∀i,List (Z i)):
    axisSizes R N order=forwardRad R N (fun i=>(order i).length):=by
  rw [←PivotRawPrepared.rad_eq]
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · refine Fin.lastCases ?_ (fun j=>?_) j
    · simp only [axisSizes,Fin.cases_succ,Fin.lastCases_last,PivotRawParams.forwardRad,Fin.cons_succ,Fin.snoc_last]
    · simp [axisSizes,PivotRawParams.forwardRad]
omit [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)] in
theorem pivot_cleared_weights (order:∀i,List (Z i)) (fr:Fin (d+2)→Fraction)
    (hn:∀i,0≤(fr i).numerator) (hrow:(fr 0).value=1):
    RawRationalCosts.values (axisSizes R N order) fr=
      (GreedyBox.canonicalOrder (R:=R) (N:=N) order).map
        (PivotBaseDot.axisWeight (common fr) (fun i=>cleared fr i.castSucc.succ) (cleared fr (lastAxis d))):=by
  have hD:0<common fr:=common_pos fr
  have h0:cleared fr 0=common fr:=by
    have h:=cleared_exact fr 0 (hn 0)
    rw [hrow] at h
    have hd:(common fr:ℚ)≠0:=by positivity
    have H: (cleared fr 0:ℚ)=(common fr:ℚ):=(div_eq_iff hd).mp h |>.trans (one_mul _)
    exact_mod_cast H
  rw [RawRationalGlobal.values_source]
  apply List.map_congr_left
  intro k _
  cases k with | inl k=>exact h0 | inr k=>cases k <;> rfl
omit [DecidableEq X] in
theorem pivot_input_blank (_side:Bool) (rad:Fin (d+2)→ℕ) (C w W:ℕ) (weights inc res:List Bool):
    ∀k,pivotKeep (d:=d) k=false→(PivotRawPrepared.input
      (PivotRawStatic.inputWords rad C w W weights inc res)).stk k=[]:=by
  intro k hk
  cases k with
  | raw k=>cases k <;> simp_all [PivotRawPrepared.input,PivotRawPrepared.owners,PivotRawStatic.inputWords,pivotKeep]
  | _=>rfl
omit [DecidableEq X] in
theorem pivot_input_bound (rad:Fin (d+2)→ℕ) (C w W:ℕ) (weights inc res:List Bool) (L:ℕ)
    (hRad:∀i,rad i≤L) (hC:C≤L) (hw:w≤L) (hWeights:weights.length≤L) (hInc:inc.length≤L) (hRes:res.length≤L):
    Bounded (PivotRawPrepared.input (PivotRawStatic.inputWords rad C w W weights inc res)).stk L:=by
  intro k
  cases k with
  | raw k=>cases k <;> simp [PivotRawPrepared.input,PivotRawPrepared.owners,PivotRawStatic.inputWords,rawWords,
      bits_length] <;> first | assumption | exact hRad _ | apply (hRad _).trans (Nat.le_succ _)
  | _=>exact Nat.zero_le _
omit [DecidableEq X] in
theorem pivot_projection_ready (j:PivotRawPrepared.Bank d↪X) (side:Bool)
    (order:∀i,List (Z i)) (inc:Fin C→List (GridCell (Fin R) (Fin N) Z)) (fr:Fin (d+2)→Fraction)
    (u:ℕ) (current:GridBox R N Z) (r:Finset (Fin C)) (s:Bank d X→List Bool)
    (hI:literalInvariant order inc fr (2*u+1) s)
    (hRound:project (roundLayout d X) s=DynamicLoop.owners side
      (DynamicRound.base (Recount.sourceRow (GreedyBox.canonicalOrder order) current) [] []
        (TrialEvaluate.staticWords (2*u+1) (common fr) (RawRationalCosts.values (axisSizes R N order) fr)
          (reqs order (ThinScan.sourceRetained inc)) (Bitmap.mask r))) [])
    (hScratch:∀k,s (.inr (.inr (j k)))=[]):
    let rad:=axisSizes R N order
    let w:=2*u+1
    let W:=cleared fr (lastAxis d)
    let weights:=WeightScan.rawWeights w (RawRationalCosts.values rad fr)
    let incidence:=Recount.recountWire (reqs order (ThinScan.sourceRetained inc))
    project (pivotLayout j side) s=(PivotRawPrepared.input
      (PivotRawStatic.inputWords rad C w W weights incidence (Bitmap.mask r))).stk:=by
  intro rad w W weights incidence
  rcases hI with ⟨hA,hMin,hOrig,hAxis,hCap,hUnit,hMasks,hCosts⟩
  have hStat (f:TrialEvaluate.Field):
      s (roundSlot (.inner (DynamicLoop.swap side (.list (.child (.static f))))))=
        TrialEvaluate.staticWords w (common fr) (RawRationalCosts.values rad fr)
          (reqs order (ThinScan.sourceRetained inc)) (Bitmap.mask r) f:=by
    have H:=congrFun hRound (.inner (DynamicLoop.swap side (.list (.child (.static f)))))
    change List.map id _=_ at H
    rw [List.map_id] at H
    cases side <;> cases f <;> exact H
  have hCount:s (.inl (.ready (.raw (RawRationalInput.maskSlot .targets))))=List.replicate C true:=by
    apply hMasks .targets
    intro k e
    cases k with
    | inner k=>cases k with
      | list k=>cases k with
        | child k=>cases k with | static f=>cases f <;> cases e | _=>cases e
        | _=>cases e
      | _=>cases e
    | _=>cases e
  have hW:s (.inl (.ready (RawRationalReady.costSlot (.cleared (lastAxis d)))))=bits w W:=by
    apply hCosts (.cleared (lastAxis d))
    intro k e
    cases k with
    | inner k=>cases k with
      | list k=>cases k with
        | child k=>cases k with | static f=>cases f <;> cases e | _=>cases e
        | _=>cases e
      | _=>cases e
    | _=>cases e
  funext k
  change List.map id _=_
  rw [List.map_id]
  cases k with
  | raw k=>
    cases k with
    | axis i=>exact hAxis i
    | cap i=>exact hCap i
    | count=>exact hCount
    | unit=>exact hUnit
    | weight=>exact hW
    | zero=>cases side <;> exact hStat .zeroCount
    | weights=>cases side <;> exact hStat .weights
    | incidence=>cases side <;> exact hStat .incidence
    | residual=>exact hStat .residual
    | _=>exact hScratch _
  | _=>exact hScratch _
end SharpSparseBases.Algorithm.Binary.AdaptiveRationalHost

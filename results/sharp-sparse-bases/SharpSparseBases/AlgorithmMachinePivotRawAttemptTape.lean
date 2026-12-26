module
public import SharpSparseBases.AlgorithmMachinePivotAttemptUniform
public import SharpSparseBases.AlgorithmMachinePivotDensePreparedTape
public import SharpSparseBases.AlgorithmMachineClassRawTape
public import SharpSparseBases.AlgorithmMachineGridClassProvisionClock
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
open Turing Turing.TM2to1 CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace PivotRawDictionary
deriving instance Fintype for PivotQuotaWords.Phase
deriving instance Fintype for PivotRawClass.Phase
deriving instance Fintype for PivotAtomicCore.Phase
deriving instance Fintype for PivotRawAttemptMachine.Phase
deriving instance Fintype for PivotAttemptCycle.Phase
end PivotRawDictionary
namespace PivotAtomicCore
instance {d:ℕ}:Inhabited (Phase d):=⟨.done⟩
theorem finite_support (d:ℕ):∃ S,TM1.Supports (tr (@machine d)) S:=SingletonTape.finite_support _
end PivotAtomicCore
namespace PivotRawAttemptMachine
instance {d A S:ℕ}:Inhabited (Phase d A S):=⟨.done⟩
theorem finite_support (d:ℕ):∃ S,TM1.Supports (tr (@machine d)) S:=SingletonTape.finite_support _
theorem ordinary_run {d:ℕ} (a b:Cfg d) (L t T:ℕ)
    (hL:Bounded a.stk L) (ht:t≤T) (h:Ticks (TM2.step machine) t a b):
    ∃ z:TapeCfg (@Alphabet d) (Control d) Register,∃ n≤SingletonTape.ordinaryClock L T 4,
      TrCfg b z ∧ Ticks (TM1.step (tr machine)) n (packedTape L a) z:=
  SingletonTape.translated _ _ _ _ _ _ _ hL ht stack_calls h
theorem start_bound {d:ℕ} (raw:RawBank d→List Bool) (L:ℕ) (hL:∀j,(raw j).length≤L):
    Bounded (start raw).stk L:=by
  intro j;cases j with
  | raw j=>exact hL j
  | _=>exact Nat.zero_le _
open SharpSparseBases.Algorithm WeightedGreedy PivotRawAttemptRoute
open LocalOdometer (initialState capacity)
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
set_option linter.unusedVariables false in
theorem encoded_source_one_tape (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
 (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
 (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc:∀c x,x∈incidence c↔x∈E c)
 (remaining:Finset (Fin C)) (v:ℕ) (z:GridTuple Z) (p:Fin R)
 (S P s D W w L:ℕ) (midWeights:Fin d→ℕ) (tail:List Bool)
 (hw:AxisCompactWidth.pivotWidth d S P≤w) (hwpos:0<w) (hsw:s<2^w) (hc:C<2^w)
 (hs:0<s) (hquota:s≤R-1) (hD:0<D) (hR:R≤P) (hC:C≤P) (hN:N≤P) (hNpos:0<N)
 (hb:∀j,b j≤P) (hDsize:D≤2^AxisSelectedWeight.sourceWidth d S)
 (hW:W≤2^AxisSelectedWeight.sourceWidth d S) (hmids:∀i,midWeights i≤2^AxisSelectedWeight.sourceWidth d S):
 let order:=canonical b rz
 let labelOrder:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
 let req:=Recount.sourceRequests labelOrder incidence
 let res:=Bitmap.mask remaining
 let rad:=forwardRad R N b
 let digits:=attemptDigits b rz z p
 let weights:=labelOrder.map (PivotBaseDot.axisWeight D midWeights W)
 let raw:=rawWords rad digits v s C w W (WeightScan.rawWeights w weights) (Recount.recountWire req) res tail
 let F:=dyadicClass (restrictRemaining E remaining) v
 let mid:=GreedyBox.middleMask order (fun i=>{z i})
 let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F) (LocalGridMembership.dims d R N b)
 let restricted:=PivotRestrictRequests.restrictIncidence incidence remaining
 let cs:=Recount.sourceRequests labelOrder restricted
 let src:=PivotDenseFrame.sourceWords rad (PivotIntersectionScan.baseDigits b rz z) p.val R N C w s W
   (List.ofFn fun x:Fin R=>decide (x≠p)) mid data (Recount.recountWire cs) (WeightScan.rawWeights w weights) tail
 let r:=fun i=>rad i.rev
 let lo:=fun i=>digits (middleAxis i)
 let hi:=fun i=>rad (middleAxis i)-digits (middleAxis i)-1
 let bound:ℕ:=Fintype.card (AtomBank d)*(2*L+4)+2+
   (PivotTokenFields.cost (tokenSrc raw) 0+1+(2*(R-1)+5)+(PivotRankMaskLoop.cost lo hi d+1)+
    (3*s+10+2*s*(2*w+3))+
    (ClassRawStatic.price r w+ClassRawQuery.copyPrice r 0+1+
     ClassDense.clock (d+2) P (List.ofFn r).sum (capacity (initialState r)) w v req res+1+
     2*(Recount.recountWire req).length+req.length+5)+1)+
   (Fintype.card (SrcBank d)*(2*L+4)+2)+PivotDensePrepared.densePriceP (d+2) R N C P w L+1
 let expected:=match pivotCandidate (restrictRemaining E remaining) F z p s (fun i=>(midWeights i:ℚ)/D) ((W:ℚ)/D) with
   | none=>tail
   | some t=>true::FieldParse.wire (Recount.sourceRow labelOrder t.box)++tail
 (∀j,(raw j).length≤L)→(∀j,(src j).length≤L)→
 (Recount.recountWire cs).length≤L→mid.length≤L→data.length≤L→(WeightScan.rawWeights w weights).length≤L→

 ∃out:Cfg d,∃z:TapeCfg (@Alphabet d) (Control d) Register,∃n≤SingletonTape.ordinaryClock L bound 4,
   TrCfg out z ∧ Ticks (TM1.step (tr machine)) n (packedTape L (start raw)) z ∧ out.l=none ∧ out.var=none ∧
   out.stk (outKey d)=expected ∧ (∀j,out.stk (.raw j)=raw j):=by
 intro order labelOrder req res rad digits weights raw F mid data restricted cs src r lo hi bound expected hLraw hLsrc hWire hMidLength hDataLength hWeights
 obtain ⟨n,hn,out,ht,hl,hv,hout,hraw⟩:=encoded_source b rz E incidence hinc remaining v z p S P s D W w L midWeights tail hw hwpos hsw hc hs hquota hD hR hC hN hNpos hb hDsize hW hmids hLraw hLsrc hWire hMidLength hDataLength hWeights
 obtain ⟨tape,t,hclock,htr,hstep⟩:=ordinary_run (start raw) out L n bound (start_bound raw L hLraw) hn ht
 exact ⟨out,tape,t,hclock,htr,hstep,hl,hv,hout,hraw⟩
end PivotRawAttemptMachine
namespace PivotAttemptCycle
instance {d A Q:ℕ}:Inhabited (Phase d A Q):=⟨.done⟩
theorem finite_support (d:ℕ):∃ S,TM1.Supports (tr (@machine d)) S:=SingletonTape.finite_support _
theorem ordinary_run {d:ℕ} (a b:Cfg d) (L t T:ℕ)
    (hL:Bounded a.stk L) (ht:t≤T) (h:Ticks (TM2.step machine) t a b):
    ∃ z:TapeCfg (@Alphabet d) (Control d) Register,∃ n≤SingletonTape.ordinaryClock L T 4,
      TrCfg b z ∧ Ticks (TM1.step (tr machine)) n (packedTape L a) z:=
  SingletonTape.translated _ _ _ _ _ _ _ hL ht stack_calls h

open LocalOdometer
open scoped BigOperators
def staticP (K P w:ℕ):ℕ:=2*w+3+K*(P*(6*w+11)+3)+1+1
theorem static_price_bound {K:ℕ} (r:Fin K→ℕ) (P w:ℕ) (hr:∀i,r i≤P):
    ClassRawStatic.price r w≤staticP K P w:=by
  have hb:∑ i:Fin K,RepeatWeightField.price (r i) (AuxiliaryCostWire.wordAt i (bits w 0) (bits w 0)).length≤K*(P*(6*w+11)+3):=by
    calc
      _ ≤ ∑ _i:Fin K,(P*(6*w+11)+3):=Finset.sum_le_sum (fun i _=>by
        unfold AuxiliaryCostWire.wordAt RepeatWeightField.price
        split <;> rw [bits_length] <;> gcongr <;> exact hr i)
      _ = _:=by simp
  unfold staticP ClassRawStatic.price AuxiliaryCostWire.price AuxiliaryCostWire.prices
  rw [List.sum_ofFn]
  omega
theorem copy_price_bound {K:ℕ} (r:Fin K→ℕ) (P:ℕ) (hr:∀i,r i≤P):
    ClassRawQuery.copyPrice r 0≤K*(3*P+4):=by
  unfold ClassRawQuery.copyPrice
  simp only [List.drop_zero,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  calc
    _≤∑ _i:Fin K,(3*P+4):=Finset.sum_le_sum (fun i _=>by have h:=hr i;omega)
    _=_:=by simp
def classScalar (P w Q S:ℕ):ℕ:=P+w+Q+S+1
theorem dense_class_bound {K:ℕ} (r:Fin K→ℕ) (P w Q S:ℕ) (req:List Recount.Request) (res:List Bool)
    (hR:∀i,r i≤P) (hp:∀i,0<r i) (hq:req.length≤P) (hQ:(Recount.recountWire req).length≤Q) (hS:res.length≤S):
    ClassDense.clock K P (List.ofFn r).sum (capacity (initialState r)) w P req res≤
      GridClassProvisionLink.classP K (classScalar P w Q S):=by
  let W:=classScalar P w Q S
  have hPW:P≤W:=by unfold W classScalar;omega
  have hw:w≤W:=by unfold W classScalar;omega
  have hs:(List.ofFn r).sum≤K*W:=by
    rw [List.sum_ofFn]
    calc
      _≤∑ _i:Fin K,W:=Finset.sum_le_sum (fun i _=>(hR i).trans hPW)
      _=_:=by simp
  have hc:capacity (initialState r)≤W^K:=by
    rw [initial_capacity _ hp,List.prod_ofFn]
    calc
      _≤∏ _i:Fin K,W:=Finset.prod_le_prod (fun i _=>(hR i).trans hPW)
      _=_:=by simp
  have h:=GridClassProvisionLink.class_clock_bound K W w (List.ofFn r).sum P (capacity (initialState r)) req res hw hs hPW hc (hq.trans hPW) (hQ.trans (by unfold W classScalar;omega)) (hS.trans (by unfold W classScalar;omega))
  apply LE.le.trans _ h
  unfold ClassDense.clock SingleMaskEnum.oneClock
  gcongr
def rawBudgetAux (d R N C P w L Q S:ℕ):ℕ:=
 Fintype.card (PivotRawAttemptMachine.AtomBank d)*(2*L+4)+2+
   ((d+4)*(2*P+3)+1+(2*(R-1)+5)+(d*(2*P+5)+1)+
    (3*P+10+2*P*(2*w+3))+
    (staticP (d+2) P w+(d+2)*(3*P+4)+1+
     GridClassProvisionLink.classP (d+2) (classScalar P w Q S)+1+2*Q+P+5)+1)+
   (Fintype.card (PivotRawAttemptMachine.SrcBank d)*(2*L+4)+2)+PivotDensePrepared.densePriceP (d+2) R N C P w L+1
theorem raw_budget_bound {d:ℕ} (r:Fin (d+2)→ℕ) (R N C P w L Q S:ℕ) (req:List Recount.Request) (res:List Bool)
    (hR:∀i,r i≤P) (hp:∀i,0<r i) (hq:req.length≤P) (hQ:(Recount.recountWire req).length≤Q) (hS:res.length≤S):
    rawBudget r R N C P w L req res≤rawBudgetAux d R N C P w L Q S:=by
  have hStatic:=static_price_bound r P w hR
  have hCopy:=copy_price_bound r P hR
  have hClass:=dense_class_bound r P w Q S req res hR hp hq hQ hS
  unfold rawBudget rawBudgetAux
  omega

theorem dense_price_mono (K R N C P w L:ℕ) (hR:R≤P) (hN:N≤P) (hC:C≤P):
    PivotDensePrepared.densePriceP K R N C P w L≤PivotDensePrepared.densePriceP K P P P P w L:=by
  unfold PivotDensePrepared.densePriceP PivotDensePrepared.passP PivotDensePrepared.markP PivotRowLoop.rowClock BucketScan.stageClock LevelMatch.clock
    WeightScan.clock PivotRoundLoop.roundBound PivotRoundLoop.preBound PivotRoundLoop.countBound PivotRoundLoop.covBound PivotCoverageLoop.stagePrice
  dsimp only
  gcongr
def rawBudgetP (d P w L Q:ℕ):ℕ:=rawBudgetAux d P P P P w L Q P
theorem raw_budget_uniform {d:ℕ} (r:Fin (d+2)→ℕ) (R N C P w L Q:ℕ) (req:List Recount.Request) (res:List Bool)
    (hR:∀i,r i≤P) (hp:∀i,0<r i) (hR':R≤P) (hN:N≤P) (hC:C≤P)
    (hq:req.length≤P) (hQ:(Recount.recountWire req).length≤Q) (hS:res.length≤P):
    rawBudget r R N C P w L req res≤rawBudgetP d P w L Q:=by
  apply (raw_budget_bound r R N C P w L Q P req res hR hp hq hQ hS).trans
  have h:=dense_price_mono (d+2) R N C P w L hR' hN hC
  unfold rawBudgetP rawBudgetAux
  exact Nat.add_le_add_right (Nat.add_le_add (by gcongr) h) _
open SharpSparseBases.Algorithm WeightedGreedy PivotRawAttemptRoute PivotRawAttemptMachine
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
set_option linter.unusedVariables false in
theorem encoded_uniform_one_tape (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
 (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
 (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc:∀c x,x∈incidence c↔x∈E c)
 (remaining:Finset (Fin C)) (v:ℕ) (z:GridTuple Z) (p:Fin R)
 (S P s D W w tailLimit paramLimit:ℕ) (midWeights:Fin d→ℕ) (tail suffix:List Bool)
 (hw:AxisCompactWidth.pivotWidth d S P≤w) (hwpos:0<w) (hsw:s<2^w) (hc:C<2^w)
 (hs:0<s) (hquota:s≤R-1) (hD:0<D) (hR:R≤P) (hC:C≤P) (hN:N≤P) (hNpos:0<N)
 (hb:∀j,b j≤P) (hDsize:D≤2^AxisSelectedWeight.sourceWidth d S)
 (hW:W≤2^AxisSelectedWeight.sourceWidth d S) (hmids:∀i,midWeights i≤2^AxisSelectedWeight.sourceWidth d S) (hv:v≤P):
 let order:=canonical b rz
 let labels:=GreedyBox.canonicalOrder (R:=R) (N:=N) order
 let req:=Recount.sourceRequests labels incidence
 let res:=Bitmap.mask remaining
 let rad:=forwardRad R N b
 let weights:=WeightScan.rawWeights w (labels.map (PivotBaseDot.axisWeight D midWeights W))
 let static:=staticWords rad C w W weights (Recount.recountWire req) res tail
 let expected:=attemptNext order E remaining v z p s (fun i=>(midWeights i:ℚ)/D) ((W:ℚ)/D) tail
 let params:=PivotParameterOrder.keyRecord (PivotParameterOrder.attemptKey rz (v,z,p,s))++suffix
 let L:=wordLimit P w (LocalGridMembership.dims d R N b).prod labels.length (Recount.recountWire req).length weights.length tailLimit
 let U:=L+paramLimit
 let M:=rawBudgetP d P w L (Recount.recountWire req).length
 tail.length+stepSize labels.length≤tailLimit→params.length≤paramLimit→

 ∃tape:TapeCfg (@Alphabet d) (Control d) Register,∃n≤SingletonTape.ordinaryClock U (cycleBudget d P L U tailLimit M) 4,
 TrCfg (input (staticWords rad C w W weights (Recount.recountWire req) res expected) suffix) tape ∧
 Ticks (TM1.step (tr machine)) n (packedTape U (input static params)) tape:=by
 intro order labels req res rad weights static expected params L U M hTail hParams
 obtain ⟨n,hn,hrun⟩:=encoded_uniform b rz E incidence hinc remaining v z p S P s D W w tailLimit paramLimit midWeights tail suffix hw hwpos hsw hc hs hquota hD hR hC hN hNpos hb hDsize hW hmids hv hTail hParams
 have hsP:s≤P:=by omega
 have ht:tail.length≤tailLimit:=by omega
 obtain ⟨hRaw,hSrc,hWire,hMid,hData,hWeights⟩:=raw_source_widths b rz E incidence remaining v z p P s D W w tailLimit midWeights tail hv hsP hR hN hC hNpos hb ht
 let raw:=PivotRawAttemptRoute.rawWords rad (attemptDigits b rz z p) v s C w W weights (Recount.recountWire req) res tail
 have hU:Bounded (input static params).stk U:=by
   intro j;cases j with
   | static j=>
     have H:(static j).length≤L:=by
       have he:static=protectedWords raw:=(protected_exact rad (attemptDigits b rz z p) v s C w W weights (Recount.recountWire req) res tail).symm
       rw [he];cases j <;> simp only [protectedWords] <;> first | exact Nat.zero_le _ | exact hRaw _
     change (static j).length≤U;unfold U;omega
   | decode j=>cases j with
     | header j=>cases j with
       | stream=>change params.length≤U;unfold U;omega
       | _=>exact Nat.zero_le _
     | _=>exact Nat.zero_le _
   | _=>exact Nat.zero_le _
 have hRr:∀i:Fin (d+2),rad i.rev≤P:=fun i=>rad_upper b P hR hN hb i.rev
 have hPr:∀i:Fin (d+2),0<rad i.rev:=fun i=>Nat.zero_lt_of_lt (digit_fit b rz z p hNpos i.rev)
 have hq:req.length≤P:=by simpa [req,Recount.sourceRequests] using hC
 have hRes:res.length≤P:=by simpa [res,Bitmap.mask] using hC
 have hraw:=raw_budget_uniform (fun i=>rad i.rev) R N C P w L (Recount.recountWire req).length req res hRr hPr hR hN hC hq le_rfl hRes
 have hclock:cycleBudget d P L U tailLimit (rawBudget (fun i=>rad i.rev) R N C P w L req res)≤cycleBudget d P L U tailLimit M:=by
   dsimp only [cycleBudget,M];gcongr
 exact ordinary_run _ _ U n _ hU (hn.trans hclock) hrun
end PivotAttemptCycle
end
end SharpSparseBases.Algorithm.Binary

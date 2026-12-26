module
public import SharpSparseBases.AlgorithmMachinePivotDensePrepared
public import SharpSparseBases.AlgorithmMachinePivotRoundTape
public import SharpSparseBases.AlgorithmMachineSingletonTape

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary
noncomputable section
namespace PivotDenseDictionary
deriving instance Fintype for PivotCellPair.Phase
deriving instance Fintype for PivotIntersectionScan.Phase
deriving instance Fintype for PivotOccupancyScan.Phase
deriving instance Fintype for PivotRowLoop.Phase
deriving instance Fintype for BucketScan.Phase
deriving instance Fintype for BucketLoop.Phase
deriving instance Fintype for PivotTopRowsPipeline.Phase
deriving instance Fintype for PivotMarkRead.Phase
deriving instance Fintype for PivotColumnMarkStep.Phase
deriving instance Fintype for PivotColumnMarkLoop.Phase
deriving instance Fintype for PivotRowMarks.Phase
deriving instance Fintype for WeightScan.Phase
deriving instance Fintype for PivotBaseDot.Phase
deriving instance Fintype for PivotFilterMarks.Phase
deriving instance Fintype for PivotCandidateEmit.Phase
deriving instance Fintype for PivotFilteredCandidate.Phase
deriving instance Fintype for PivotDenseCandidate.Phase
deriving instance Fintype for PivotDensePrepared.Phase
end PivotDenseDictionary
namespace PivotDenseCandidate
instance {K:ℕ}:Inhabited (Phase K):=⟨.done⟩
open Turing Turing.TM2to1 CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
theorem finite_support {K:ℕ} (axis last i:Fin K):∃ S,TM1.Supports (tr (machine axis last i)) S:=
  SingletonTape.finite_support _
theorem ordinary_run {K:ℕ} (axis last i:Fin K) (a b:Cfg K) (L t T:ℕ)
    (hL:Bounded a.stk L) (ht:t≤T) (h:Ticks (TM2.step (machine axis last i)) t a b):
    ∃ z:TapeCfg (@Alphabet K) (Phase K) Register,∃ n≤SingletonTape.ordinaryClock L T 4,
      TrCfg b z ∧ Ticks (TM1.step (tr (machine axis last i))) n (packedTape L a) z:=
  SingletonTape.translated _ _ _ _ _ _ _ hL ht (stack_calls axis last i) h
end PivotDenseCandidate
namespace PivotDensePrepared
instance {K D:ℕ}:Inhabited (Phase K D):=⟨.done⟩
open Turing Turing.TM2to1 CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm
open CountedTapeShuttle (TapeCfg)
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
theorem finite_support {K:ℕ} (axis last:Fin K):∃ S,TM1.Supports (tr (machine axis last)) S:=
  SingletonTape.finite_support _
theorem ordinary_run {K:ℕ} (axis last:Fin K) (a b:Cfg K) (L t T:ℕ)
    (hL:Bounded a.stk L) (ht:t≤T) (h:Ticks (TM2.step (machine axis last)) t a b):
    ∃ z:TapeCfg (@Alphabet K) (Phase K (PivotDenseFrame.destCount K)) Register,∃ n≤SingletonTape.ordinaryClock L T 4,
      TrCfg b z ∧ Ticks (TM1.step (tr (machine axis last))) n (packedTape L a) z:=
  SingletonTape.translated _ _ _ _ _ _ _ hL ht (stack_calls axis last) h

def inputLength {K:ℕ} (src:PivotDenseFrame.Source K→List Bool):ℕ:=(∑i,(src i).length)+1
theorem inputLength_ge {K:ℕ} (src:PivotDenseFrame.Source K→List Bool) (i:PivotDenseFrame.Source K):
    (src i).length≤ inputLength src:=by
  unfold inputLength
  exact (Finset.single_le_sum (f:=fun j=>(src j).length) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_succ _)
theorem input_bound {K:ℕ} (src:PivotDenseFrame.Source K→List Bool):Bounded (input src).stk (inputLength src):=by
  intro k
  cases k with
  | source i=>exact inputLength_ge src ((PivotDenseFrame.sourceIndex K).symm i)
  | _=>exact Nat.zero_le _
theorem frame_price_bound {K:ℕ} (axis last:Fin K) (src:PivotDenseFrame.Source K→List Bool) (L:ℕ)
    (hL:∀i,(src i).length≤L):
    PivotDenseFrame.price axis last src≤PivotDenseFrame.destCount K*(2*L+4)+2:=by
  unfold PivotDenseFrame.price
  have h:=PivotRoundLoop.route_price_bound (PivotDenseFrame.routeIndex axis last) (PivotDenseFrame.wordsIndex src) L (by intro i;exact hL _) ⟨0,PivotDenseFrame.dest_pos K⟩
  simp only [Nat.sub_zero] at h
  omega
theorem score_wire_bound (scores:List ℕ) (N:ℕ) (h:∀s∈scores,s≤N):
    (BucketLoop.scoreWire scores).length≤scores.length*(2*N+2)+1:=by
  induction scores with
  | nil=>simp [BucketLoop.scoreWire,TrialList.queueWire]
  | cons s ss ih=>
    have h1:=h s (by simp)
    have h2:=ih (fun n hn=>h n (by simp [hn]))
    change (true::FieldParse.wire (BucketScan.tok s)++BucketLoop.scoreWire ss).length≤(ss.length+1)*(2*N+2)+1
    simp [FieldParse.wire,BucketScan.tok,Nat.add_mul]
    omega
def passP (R N:ℕ):ℕ:=3*(R*(2*N+2)+1)+4+3*R+4+R*BucketScan.stageClock N N+2+3*R+3+1
theorem pass_bound (scores:List ℕ) (N:ℕ) (h:∀s∈scores,s≤N):
    BucketLoop.passClock scores N N≤passP scores.length N:=by
  have hh:=score_wire_bound scores N h
  unfold BucketLoop.passClock passP
  omega
def markP (N R M L C:ℕ):ℕ:=2*N+6+3*R+4+3*M+4+(2*(R+M+N)+13+2*L+3+(7*L+3)+1)+3*C+5+1+(R+M+N)+2+1
theorem mark_bound (N R M L C:ℕ) (cs:List Recount.Request) (hWire:(Recount.recountWire cs).length≤L) (hC:cs.length≤C):
    PivotColumnMarkLoop.price N R M cs≤markP N R M L C:=by
  have hh:=Recount.clock_le cs
  unfold PivotColumnMarkLoop.price markP
  omega
def densePriceP (K R N C P w L:ℕ):ℕ:=
  let WC:=PivotIntersectionScan.pairClockBound K P L
  PivotDenseFrame.destCount K*(2*L+4)+2+
    (R*PivotRowLoop.rowClock N WC+2+R*(7*N+11)+2+1+(N+1)*passP R N+1+1+(R+3)+
      (N*markP N R L L C+N*(7*C+11)+3)+1)+
    (N*(WC+3)+1+N+2)+
    (4*(2*(R+N+L)+4)+2+2*(R+L+N)+13+WeightScan.clock w L+1)+1+
    (2*N+3+(N*(14*C+23)+5)+(P*PivotRoundLoop.roundBound C P w P+2+4*N+6+(2*N+3)+2*(R+L+N)+13+
       (3*(R+L+N)+5)+2)+2)+1+1
theorem dense_price_bound {K:ℕ} (axis last:Fin K) (src:PivotDenseFrame.Source K→List Bool)
    (R N C P w L:ℕ) (scores:List ℕ) (cs:List Recount.Request) (row mid data emptyLast:List Bool) (weights:List ℕ)
    (hL:∀i,(src i).length≤L) (hslen:scores.length=R) (hscore:∀s∈scores,s≤N) (hC:cs.length=C)
    (hrow:row.length=R) (hmid:mid.length≤L) (hdata:data.length≤L) (hlast:emptyLast.length=N)
    (hweights:(WeightScan.rawWeights w weights).length≤L) (hWire:(Recount.recountWire cs).length≤L):
    let WC:=PivotIntersectionScan.pairClockBound K P data.length
    PivotDenseFrame.price axis last src+(R*PivotRowLoop.rowClock N WC+2+R*(7*N+11)+2+1+(N+1)*BucketLoop.passClock scores N N+1+1+(R+3)+
      (N*PivotColumnMarkLoop.price N R mid.length cs+N*(7*cs.length+11)+3)+1)+
      (N*(WC+3)+1+N+2)+
      (PivotBaseDot.setupPrice (PivotBaseDot.source row mid emptyLast (WeightScan.rawWeights w weights))+
       2*(R+mid.length+N)+13+WeightScan.clock w weights.length+1)+1+
      (2*N+3+(N*(14*C+23)+5)+(P*PivotRoundLoop.roundBound C P w P+2+4*N+6+(2*N+3)+2*(R+mid.length+N)+13+
        (3*(R+mid.length+N)+5)+2)+2)+1+1≤densePriceP K R N C P w L:=by
  intro WC
  have hF:=frame_price_bound axis last src L hL
  have hpass:=pass_bound scores N hscore
  rw [hslen] at hpass
  have hmark:=mark_bound N R mid.length L C cs hWire hC.le
  have hmark':markP N R mid.length L C≤markP N R L L C:=by unfold markP;omega
  have hsetup:PivotBaseDot.setupPrice (PivotBaseDot.source row mid emptyLast (WeightScan.rawWeights w weights))≤4*(2*(R+N+L)+4)+2:=by
    unfold PivotBaseDot.setupPrice
    have hh:=PivotRoundLoop.route_price_bound id (PivotBaseDot.source row mid emptyLast (WeightScan.rawWeights w weights)) (R+N+L)
      (by intro i;fin_cases i <;> simp [PivotBaseDot.source,hrow,hlast] <;> omega) 0
    simp only [Fin.val_zero,Nat.sub_zero] at hh
    omega
  have hweight:weights.length≤L:=by
    rw [WeightScan.rawWeights_length] at hweights
    exact (Nat.le_mul_of_pos_right _ (by omega :0<2*w+1)).trans hweights
  have hWC:WC≤PivotIntersectionScan.pairClockBound K P L:=by unfold WC PivotIntersectionScan.pairClockBound;omega
  have hrowC:PivotRowLoop.rowClock N WC≤PivotRowLoop.rowClock N (PivotIntersectionScan.pairClockBound K P L):=by
    unfold PivotRowLoop.rowClock;gcongr
  have hm:=hmark.trans hmark'
  rw [hC]
  dsimp only [densePriceP]
  gcongr
  unfold WeightScan.clock;gcongr
open WeightedGreedy
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
theorem encoded_source_one_tape (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i)
    (hlabels:∀q:Recount.Label R N Z,q∈GreedyBox.canonicalOrder order)
    (hnd:(GreedyBox.canonicalOrder (R:=R) (N:=N) order).Nodup)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z) (p:Fin R)
    (S P s D W w:ℕ) (midWeights:Fin d→ℕ) (tail:List Bool)
    (hw:AxisCompactWidth.pivotWidth d S P≤w)
    (hs:0<s) (hquota:s≤R-1) (hD:0<D) (hR:R≤P) (hC:C≤P) (hN:N≤P) (hNpos:0<N)
    (hb:∀j,b j≤P) (hDsize:D≤2^AxisSelectedWeight.sourceWidth d S)
    (hW:W≤2^AxisSelectedWeight.sourceWidth d S) (hmids:∀i,midWeights i≤2^AxisSelectedWeight.sourceWidth d S):
    let rad:=LocalGridLookup.rad d R N b
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F)
      (LocalGridMembership.dims d R N b)
    let base:=PivotIntersectionScan.baseDigits b rz z
    let axis:Fin (d+2):=0
    let last:=Fin.last (d+1)
    let WC:=PivotIntersectionScan.pairClockBound (d+2) P data.length
    let scores:=List.ofFn (pivotIntersection F z p)
    let eligible:=List.ofFn fun x:Fin R=>decide (x≠p)
    let initialBucket:=BucketLoop.owners [false] eligible [] [] [] s N false (List.replicate R false)
    let rows:=topRows (pivotIntersection F z p) p s
    let mid:=GreedyBox.middleMask order (fun i=>{z i})
    let cs:=Recount.sourceRequests (GreedyBox.canonicalOrder order) incidence
    let startTop:=PivotTopRowsPipeline.owners (PivotRowLoop.owners axis last rad base p.val 0 0 data R N 0 0 [false]) initialBucket
    let startMark:=PivotColumnMarkLoop.owners 0 (N-1) [] mid (Recount.recountWire cs) [false] [false]
    let startRows:=PivotRowMarks.owners startTop startMark
    let obase:=PivotOccupancyScan.sourceBase b rz z p
    let startOcc:=PivotOccupancyScan.owners rad (PivotOccupancyScan.digitAt last obase 0) data N [] [] []
    let weights:=(GreedyBox.canonicalOrder (R:=R) (N:=N) order).map (PivotBaseDot.axisWeight D midWeights W)
    let emptyLast:=Bitmap.mask (∅:Finset (Fin N))
    let startBase:=PivotBaseDot.ready w [] mid emptyLast (WeightScan.rawWeights w weights)
    let startFilter:=PivotFilteredCandidate.owners (PivotFilterMarks.owners [] [] [] [false] [false])
      (PivotCandidateEmit.owners (PivotRoundLoop.ready (C:=C) [] ∅ w s 0 W []) [] [] mid tail)
    let costMid:Fin d→ℚ:=fun i=>(midWeights i:ℚ)/D
    let costLast:ℚ:=(W:ℚ)/D
    let expected:=match pivotCandidate E F z p s costMid costLast with
      | none=>tail
      | some t=>true::FieldParse.wire (Recount.sourceRow (GreedyBox.canonicalOrder order) t.box)++tail
    let src:=PivotDenseFrame.sourceWords rad base p.val R N C w s W eligible mid data (Recount.recountWire cs) (WeightScan.rawWeights w weights) tail

    let L:=inputLength src
    let T:=densePriceP (d+2) R N C P w L
    ∃out:Cfg (d+2),∃ tape:TapeCfg (@Alphabet (d+2)) (Phase (d+2) (PivotDenseFrame.destCount (d+2))) Register,
      ∃ t≤SingletonTape.ordinaryClock L T 4,
      TrCfg out tape ∧ Ticks (TM1.step (tr (machine axis last))) t (packedTape L (input src)) tape ∧
      out.l=none ∧ out.var=none ∧ out.stk (queueKey (d+2))=expected ∧
      (∀i,out.stk (.source i)=PivotDenseFrame.wordsIndex src i) ∧ out.stk .work=[]:=by
  intro rad data base axis last WC scores eligible initialBucket rows mid cs startTop startMark startRows obase startOcc weights emptyLast startBase startFilter costMid costLast expected src L T
  obtain ⟨n,hn,out,ht,hl,hv,hout,hsrc,hwk⟩:=encoded_source b rz order ho hlabels hnd E incidence hinc F z p S P s D W w midWeights tail hw hs hquota hD hR hC hN hNpos hb hDsize hW hmids
  have hscore:∀s∈scores,s≤N:=by
    intro x hx
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hx
    unfold pivotIntersection
    simpa using Finset.card_le_univ (s:=rawPivotColumns F p z∩rawPivotColumns F j z)
  have hL:∀i,(src i).length≤L:=inputLength_ge src
  have hmid:mid.length≤L:=hL .mid
  have hdata:data.length≤L:=hL .data
  have hweights:(WeightScan.rawWeights w weights).length≤L:=hL .weights
  have hwire:(Recount.recountWire cs).length≤L:=hL .inc
  have hbound:=dense_price_bound axis last src R N C P w L scores cs (Bitmap.mask rows) mid data emptyLast weights hL
    (by simp [scores]) hscore (by simp [cs,Recount.sourceRequests])
    (by simp [Bitmap.mask]) hmid hdata (by simp [emptyLast,Bitmap.mask]) hweights hwire
  have hn':n≤T:=hn.trans hbound
  obtain ⟨tape,t,htn,htr,hTM⟩:=ordinary_run axis last (input src) out L n T (input_bound src) hn' ht
  exact ⟨out,tape,t,htn,htr,hTM,hl,hv,hout,hsrc,hwk⟩
end PivotDensePrepared
namespace PivotDenseFrame
open Turing Turing.TM2to1 CountedStackCompiler ConditionalTM2
open CountedTapeShuttle (TapeCfg)
theorem finite_support {K:ℕ} (axis last:Fin K):∃ S,TM1.Supports (tr (copyMachine axis last)) S:=
  SingletonTape.finite_support _
theorem encoded_frame_one_tape {K:ℕ} (axis last:Fin K) (src:Source K→List Bool):
    let L:=PivotDensePrepared.inputLength src
    let T:=destCount K*(2*L+4)+2
    let a:=FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase (destCount K)))) none (fun _=>[]) (wordsIndex src)
    let b:=FiniteFanout.cfg none none (fun j=>src (route axis last j)) (wordsIndex src)
    ∃ z:TapeCfg (@FiniteFanout.Alphabet (PivotDenseCandidate.Bank K) (sourceCount K)) (FiniteFanout.Phase (destCount K)) (Option Bool),
      ∃ n≤SingletonTape.ordinaryClock L T 3,TrCfg b z ∧ Ticks (TM1.step (tr (copyMachine axis last))) n (packedTape L a) z:=by
  intro L T a b
  have h:=encoded_frame axis last src
  have hL:Bounded a.stk L:=by
    intro j
    cases j with
    | source i=>exact PivotDensePrepared.inputLength_ge src _
    | _=>exact Nat.zero_le _
  have ht:=PivotDensePrepared.frame_price_bound axis last src L (PivotDensePrepared.inputLength_ge src)
  exact SingletonTape.translated _ _ _ _ _ _ _ hL ht (FiniteFanout.calls _ _ _) h
end PivotDenseFrame
end
end SharpSparseBases.Algorithm.Binary

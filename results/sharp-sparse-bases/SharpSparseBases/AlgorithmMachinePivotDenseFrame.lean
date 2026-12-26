module
public import SharpSparseBases.AlgorithmMachinePivotDenseCandidate
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotDenseFrame
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm
inductive Source (K:ℕ) | empty | radix (i:Fin K) | digit (i:Fin K) | pivot | rowsTrue | rowsFalse |
 lastTrue | lastFalse | lastTail | countTrue | countFalse | eligible | mid | data | inc | sentinel |
 zero | one | quota | quotaWord | quotaMinus | weight | weights | tail
deriving DecidableEq,Repr,Fintype
def sourceWords {K:ℕ} (rad base:Fin K→ℕ) (p R N C w s W:ℕ)
 (eligible mid data incidence weights tail:List Bool):Source K→List Bool
 | .empty=>[]
 | .radix i=>LocalAddressChain.tokens (rad i)
 | .digit i=>LocalAddressChain.tokens (base i)
 | .pivot=>LocalAddressChain.tokens p
 | .rowsTrue=>List.replicate R true
 | .rowsFalse=>List.replicate R false
 | .lastTrue=>List.replicate N true
 | .lastFalse=>List.replicate N false
 | .lastTail=>List.replicate (N-1) false
 | .countTrue=>List.replicate C true
 | .countFalse=>List.replicate C false
 | .eligible=>eligible
 | .mid=>mid
 | .data=>data
 | .inc=>incidence
 | .sentinel=>[false]
 | .zero=>bits w 0
 | .one=>(bits w 1).reverse
 | .quota=>List.replicate s true
 | .quotaWord=>bits w s
 | .quotaMinus=>bits w (s-1)
 | .weight=>bits w W
 | .weights=>weights
 | .tail=>tail
def addrRoute {K:ℕ} (occ:Bool) (axis last:Fin K):LocalAddressLookup.Bank K→Source K
 | .addr (.radix i)=>.radix i
 | .addr (.digit i)=>if i=axis then (if occ then .pivot else .empty) else if i=last then (if occ then .digit i else .empty) else .digit i
 | .data=>.data
 | _=>.empty
def topRoute {K:ℕ} (axis last:Fin K):PivotTopRowsPipeline.Bank K→Source K
 | .row (.scan (.child (.child b)))=>addrRoute false axis last b
 | .row (.scan (.child (.row false)))=>.pivot
 | .row .rows=>.rowsTrue
 | .row .N=>.lastTrue
 | .row .tail=>.sentinel
 | .bucket .scores=>.sentinel
 | .bucket .eligible=>.eligible
 | .bucket (.scan .quota)=>.quota
 | .bucket (.scan .threshold)=>.lastTrue
 | .bucket (.mask false)=>.rowsFalse
 | _=>.empty
def markRoute:PivotColumnMarkLoop.Bank→Source 0
 | .step (.hot .hi)=>.lastTail
 | .step .mid=>.mid
 | .step (.mark .original)=>.inc
 | .step .out=>.sentinel
 | .queue .out=>.sentinel
 | _=>.empty
-- The same parameter-independent routing at arbitrary arity.
def markRouteK {K:ℕ}:PivotColumnMarkLoop.Bank→Source K
 | .step (.hot .hi)=>.lastTail
 | .step .mid=>.mid
 | .step (.mark .original)=>.inc
 | .step .out=>.sentinel
 | .queue .out=>.sentinel
 | _=>.empty
def baseRoute {K:ℕ}:PivotBaseDot.Bank→Source K
 | .source i=>if i=2 then .lastFalse else if i=3 then .weights else if i=1 then .mid else .empty
 | .child (.scan .running)=>.zero
 | _=>.empty
def emitRoute {K:ℕ}:PivotCandidateEmit.Bank→Source K
 | .loop (.core .queue)=>.sentinel
 | .loop (.core .quota)=>.quotaWord
 | .loop (.core .minus)=>.quotaMinus
 | .loop (.core .oldU)=>.countFalse
 | .loop (.core (.cost (.inl .base)))=>.zero
 | .loop (.core (.cost (.inl .weight)))=>.weight
 | .loop (.seed i)=>if i=0 then .zero else if i=1 then .one else .countTrue
 | .box (.part i)=>if i=1 then .mid else .empty
 | .queue=>.tail
 | _=>.empty
def filterRoute {K:ℕ}:PivotFilteredCandidate.Bank→Source K
 | .filter .rev=>.sentinel
 | .emit b=>emitRoute b
 | _=>.empty
def route {K:ℕ} (axis last:Fin K):PivotDenseCandidate.Bank K→Source K
 | .rows (.top b)=>topRoute axis last b
 | .rows (.mark b)=>markRouteK b
 | .occ b=>if PivotDenseCandidate.occSlot b=.occ b then
   (match b with | .lookup b=>addrRoute true axis last b | .remaining=>.lastTrue | _=>.empty) else .empty
 | .base b=>if @PivotDenseCandidate.baseSlot K b=.base b then baseRoute b else .empty
 | .filter b=>if @PivotDenseCandidate.filterSlot K b=.filter b then filterRoute b else .empty
def planned {K:ℕ} (axis last:Fin K) (rad base:Fin K→ℕ) (p R N C w s W:ℕ)
 (eligible mid data incidence weights tail:List Bool):PivotDenseCandidate.Store K:=
 let startTop:=PivotTopRowsPipeline.owners (PivotRowLoop.owners axis last rad base p 0 0 data R N 0 0 [false])
     (BucketLoop.owners [false] eligible [] [] [] s N false (List.replicate R false))
 let startMark:=PivotColumnMarkLoop.owners 0 (N-1) [] mid incidence [false] [false]
 let startRows:=PivotRowMarks.owners startTop startMark
 let startOcc:=PivotOccupancyScan.owners rad (PivotOccupancyScan.digitAt last (Function.update base axis p) 0) data N [] [] []
 let startBase:=PivotBaseDot.ready w [] mid (List.replicate N false) weights
 let startFilter:=PivotFilteredCandidate.owners (PivotFilterMarks.owners [] [] [] [false] [false])
   (PivotCandidateEmit.owners (PivotRoundLoop.ready (C:=C) [] ∅ w s 0 W []) [] [] mid tail)
 PivotDenseCandidate.owners startRows startOcc startBase startFilter
set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
set_option linter.unnecessarySeqFocus false in
set_option linter.unusedTactic false in
theorem route_exact {K:ℕ} (axis last:Fin K) (hne:axis≠last) (rad base:Fin K→ℕ) (p R N C w s W:ℕ)
 (eligible mid data incidence weights tail:List Bool):
 ∀j,sourceWords rad base p R N C w s W eligible mid data incidence weights tail (route axis last j)=
     planned axis last rad base p R N C w s W eligible mid data incidence weights tail j:=by
 intro j
 cases j with
 | rows j=>cases j with
   | top j=>cases j with
     | row j=>cases j with
       | scan j=>cases j with
         | child j=>cases j with
           | child j=>cases j with
             | addr j=>cases j with
               | digit i=>by_cases ha:i=axis <;> by_cases hl:i=last <;> simp [route,topRoute,addrRoute,planned,sourceWords,PivotDenseCandidate.owners,PivotRowMarks.owners,PivotTopRowsPipeline.owners,PivotRowLoop.owners,PivotIntersectionScan.owners,PivotCellPair.owners,LocalAddressLookup.owners,LocalAddressChain.owners,PivotRowLoop.digitAt,ha,hl,Function.update,LocalAddressChain.tokens,LocalUnaryAddress.tokens]
               | acc b=>cases b <;> rfl
               | _=>rfl
             | _=>rfl
           | row b=>cases b <;> rfl
           | bit b=>rfl
           | count=>rfl
         | remaining=>rfl
       | _=>rfl
     | queue j=>cases j <;> rfl
     | bucket j=>cases j with
       | scan j=>cases j <;> rfl
       | mask b=>cases b <;> rfl
       | _=>rfl
   | mark j=>cases j with
     | step j=>cases j with
       | hot j=>cases j <;> rfl
       | mark j=>cases j with
         | box j=>cases j with
           | part i=>fin_cases i <;> rfl
           | _=>rfl
         | read j=>cases j with | read b=>cases b <;> rfl | _=>rfl
         | _=>rfl
       | _=>rfl
     | queue j=>cases j <;> rfl
 | occ j=>cases j with
   | lookup j=>cases j with
     | addr j=>cases j with
       | digit i=>by_cases ha:i=axis <;> by_cases hl:i=last <;> simp [route,addrRoute,planned,sourceWords,PivotDenseCandidate.owners,PivotDenseCandidate.occSlot,PivotOccupancyScan.owners,LocalAddressLookup.owners,LocalAddressChain.owners,PivotOccupancyScan.digitAt,ha,hl,Function.update,LocalAddressChain.tokens,LocalUnaryAddress.tokens,hne,Ne.symm hne]
       | acc b=>cases b <;> rfl
       | radix i=>simp [route,addrRoute,planned,sourceWords,PivotDenseCandidate.owners,PivotDenseCandidate.occSlot,PivotOccupancyScan.owners,LocalAddressLookup.owners,LocalAddressChain.owners]
       | _=>rfl
     | _=>rfl
   | _=>rfl
 | base j=>cases j with
   | source i=>fin_cases i <;> rfl
   | child j=>cases j with
     | scan j=>cases j <;> rfl
     | box j=>cases j with | part i=>fin_cases i <;> rfl | _=>rfl
   | _=>rfl
 | filter j=>cases j with
   | filter j=>cases j with | queue b=>cases b <;> rfl | _=>rfl
   | emit j=>cases j with
     | loop j=>cases j with
       | core j=>cases j with
         | cost j=>cases j with | inl j=>cases j <;> rfl | inr j=>cases j with | inl b=>cases b <;> rfl | inr b=>cases b with | inl z=>simp [route,filterRoute,emitRoute,planned,sourceWords,PivotDenseCandidate.owners,PivotDenseCandidate.filterSlot,PivotFilteredCandidate.owners,PivotCandidateEmit.owners,PivotRoundLoop.ready,PivotRoundLoop.rawCore] | inr z=>cases z <;> rfl
         | oldU=>simp [route,filterRoute,emitRoute,sourceWords,planned,PivotDenseCandidate.owners,PivotDenseCandidate.filterSlot,PivotFilteredCandidate.owners,PivotCandidateEmit.owners,PivotRoundLoop.ready,PivotRoundLoop.rawCore,Bitmap.mask]
         | _=>first | rfl | simp [route,filterRoute,emitRoute,planned,sourceWords,PivotDenseCandidate.owners,PivotDenseCandidate.filterSlot,PivotFilteredCandidate.owners,PivotCandidateEmit.owners,PivotRoundLoop.ready,PivotRoundLoop.rawCore]
       | seed i=>fin_cases i <;> rfl
       | _=>first | rfl | simp [route,filterRoute,emitRoute,planned,sourceWords,PivotDenseCandidate.owners,PivotDenseCandidate.filterSlot,PivotFilteredCandidate.owners,PivotCandidateEmit.owners,PivotRoundLoop.ready,PivotRoundLoop.rawCore]
     | selected j=>cases j <;> rfl
     | box j=>cases j with | part i=>fin_cases i <;> rfl | _=>rfl
     | emit j=>cases j <;> rfl
     | _=>rfl
   | _=>rfl


abbrev sourceCount (K:ℕ):ℕ:=Fintype.card (Source K)
abbrev destCount (K:ℕ):ℕ:=Fintype.card (PivotDenseCandidate.Bank K)
noncomputable def sourceIndex (K:ℕ):Source K≃Fin (sourceCount K):=Fintype.equivFin _
noncomputable def destIndex (K:ℕ):Fin (destCount K)≃PivotDenseCandidate.Bank K:=(Fintype.equivFin _).symm
noncomputable def routeIndex {K:ℕ} (axis last:Fin K):Fin (destCount K)→Fin (sourceCount K):=
 fun j=>sourceIndex K (route axis last (destIndex K j))
noncomputable def wordsIndex {K:ℕ} (src:Source K→List Bool):Fin (sourceCount K)→List Bool:=
 fun i=>src ((sourceIndex K).symm i)
theorem dest_pos (K:ℕ):0<destCount K:=Fintype.card_pos_iff.mpr ⟨.base .work⟩
noncomputable def copyMachine {K:ℕ} (axis last:Fin K):FiniteFanout.Phase (destCount K)→FiniteFanout.Stmt (PivotDenseCandidate.Bank K) (sourceCount K) (destCount K):=
 FiniteFanout.machine (destIndex K) (destIndex K).injective (routeIndex axis last)
noncomputable def price {K:ℕ} (axis last:Fin K) (src:Source K→List Bool):ℕ:=
 LocalRouteCopy.priceFrom (routeIndex axis last) ⟨0,dest_pos K⟩ (wordsIndex src)+1
theorem encoded_frame {K:ℕ} (axis last:Fin K) (src:Source K→List Bool):
 Ticks (TM2.step (copyMachine axis last)) (price axis last src)
 (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase (destCount K)))) none (fun _=>[]) (wordsIndex src))
 (FiniteFanout.cfg none none (fun j=>src (route axis last j)) (wordsIndex src)):=by
 obtain ⟨z,hz,hl,hv,hDest,_,hSrc,hWork⟩:=FiniteFanout.encoded_active (destIndex K) (destIndex K).injective
   (routeIndex axis last) (fun _=>[]) (wordsIndex src) (dest_pos K) (fun _=>rfl)
 have he:z=FiniteFanout.cfg (some .done) none (fun j=>src (route axis last j)) (wordsIndex src):=by
   rcases z with ⟨q,v,s⟩
   change q=some .done at hl;change v=none at hv;subst q;subst v
   congr 1;funext j
   cases j with
   | child j=>obtain ⟨i,rfl⟩:=(destIndex K).surjective j
              simpa [FiniteFanout.cfg,FiniteFanout.owners,wordsIndex,routeIndex] using hDest i
   | source i=>exact hSrc i
   | work=>exact hWork
 rw [he] at hz
 exact ticks_join hz (ticks_one (show TM2.step (copyMachine axis last) (FiniteFanout.cfg (some .done) none (fun j=>src (route axis last j)) (wordsIndex src))=
   some (FiniteFanout.cfg none none (fun j=>src (route axis last j)) (wordsIndex src)) from rfl))
theorem encoded_planned {K:ℕ} (axis last:Fin K) (hne:axis≠last) (rad base:Fin K→ℕ) (p R N C w s W:ℕ)
 (eligible mid data incidence weights tail:List Bool):
 let src:=sourceWords rad base p R N C w s W eligible mid data incidence weights tail
 Ticks (TM2.step (copyMachine axis last)) (price axis last src)
 (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase (destCount K)))) none (fun _=>[]) (wordsIndex src))
 (FiniteFanout.cfg none none (planned axis last rad base p R N C w s W eligible mid data incidence weights tail) (wordsIndex src)):=by
 intro src
 have h:=encoded_frame axis last src
 have he:(fun j=>src (route axis last j))=planned axis last rad base p R N C w s W eligible mid data incidence weights tail:=funext (route_exact axis last hne rad base p R N C w s W eligible mid data incidence weights tail)
 rw [he] at h;exact h
end SharpSparseBases.Algorithm.Binary.PivotDenseFrame

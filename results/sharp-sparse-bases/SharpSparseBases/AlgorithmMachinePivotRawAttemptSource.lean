module
public import SharpSparseBases.AlgorithmMachinePivotRawAttemptMachine
public import SharpSparseBases.AlgorithmMachinePivotDensePreparedTape
public import SharpSparseBases.AlgorithmMachineRoundActualSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRawAttemptMachine
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm WeightedGreedy
open PivotRawAttemptRoute
open LocalOdometer (initialState capacity)
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
def canonical (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)):∀i,List (Z i):=fun i=>List.ofFn fun j=>(rz i).symm j
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem canonical_complete (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)):
 ∀i z,z∈canonical b rz i:=fun i z=>List.mem_ofFn.mpr ⟨rz i z,(rz i).symm_apply_apply z⟩
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem canonical_nd (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)):
 ∀i,(canonical b rz i).Nodup:=by
 intro i;exact List.nodup_ofFn.mpr (rz i).symm.injective
theorem rad_rev (R N:ℕ) (b:Fin d→ℕ): (fun i=>(LocalGridLookup.rad d R N b) i.rev)=ClassGridDenseAxes.rad R N b:=by
 have h:List.ofFn (fun i=>(LocalGridLookup.rad d R N b) i.rev)=List.ofFn (ClassGridDenseAxes.rad R N b):=by
   rw [ClassGridDenseAxes.ofFn_rev,LocalGridLookup.rad_list,←ClassGridDenseAxes.rad_list R N b,List.reverse_reverse]
 funext i
 have hi:=congrArg (fun l:List ℕ=>l[i.val]?) h
 simpa only [List.getElem?_ofFn,i.isLt,dite_eq_left,Option.some.injEq] using hi
def forwardRad (R N:ℕ) (b:Fin d→ℕ):Fin (d+2)→ℕ:=LocalGridLookup.rad d R N b
theorem rad_row (R N:ℕ) (b:Fin d→ℕ):forwardRad R N b 0=R:=rfl
theorem rad_last (R N:ℕ) (b:Fin d→ℕ):forwardRad R N b (lastAxis d)=N:=by
 have h:=congrFun (rad_rev R N b) 0
 simp [forwardRad,lastAxis,ClassGridDenseAxes.rad,ClassGridDenseAxes.axisSize] at h ⊢
 exact h
theorem rad_middle (R N:ℕ) (b:Fin d→ℕ) (i:Fin d):forwardRad R N b (middleAxis i)=b i:=by
 have h:=congrFun (rad_rev R N b) (middleAxis i).rev
 simpa [forwardRad,middleAxis,ClassGridDenseAxes.rad,ClassGridDenseAxes.axisSize] using h
def attemptDigits (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z) (p:Fin R):Fin (d+2)→ℕ:=
 Function.update (PivotIntersectionScan.baseDigits b rz z) 0 p.val
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem digit_row (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z) (p:Fin R):
 attemptDigits b rz z p 0=p.val:=Function.update_self _ _ _
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem digit_last (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z) (p:Fin R):
 attemptDigits b rz z p (lastAxis d)=0:=by
 have he:lastAxis d=(Fin.last d).succ:=rfl
 rw [he];simp only [attemptDigits,Function.update,Fin.succ_ne_zero,dite_false,PivotIntersectionScan.baseDigits,Fin.cases_succ,Fin.snoc_last]
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem digit_middle (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z) (p:Fin R) (i:Fin d):
 attemptDigits b rz z p (middleAxis i)=(rz i (z i)).val:=by simp [attemptDigits,PivotIntersectionScan.baseDigits,middleAxis,Function.update,Fin.ext_iff]
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem digit_base (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z) (p:Fin R):
 (fun i=>if i=0 then 0 else attemptDigits b rz z p i)=PivotIntersectionScan.baseDigits b rz z:=by
 funext i;by_cases h:i=0 <;> simp [h,attemptDigits,Function.update,PivotIntersectionScan.baseDigits]
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem digit_fit (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z) (p:Fin R) (hN:0<N):
 ∀i,attemptDigits b rz z p i<forwardRad R N b i:=by
 intro i
 refine Fin.cases ?_ (fun j=>?_) i
 · rw [digit_row,rad_row];exact p.isLt
 · refine Fin.lastCases ?_ (fun j=>?_) j
   · change attemptDigits b rz z p (lastAxis d)<forwardRad R N b (lastAxis d)
     rw [digit_last,rad_last];exact hN
   · change attemptDigits b rz z p (middleAxis j)<forwardRad R N b (middleAxis j)
     rw [digit_middle,rad_middle];exact (rz j (z j)).isLt
theorem rad_upper (b:Fin d→ℕ) (P:ℕ) (hR:R≤P) (hN:N≤P) (hb:∀i,b i≤P):
 ∀i,forwardRad R N b i≤P:=by
 intro i
 refine Fin.cases ?_ (fun j=>?_) i
 · rw [rad_row];exact hR
 · refine Fin.lastCases ?_ (fun j=>?_) j
   · change forwardRad R N b (lastAxis d)≤P;rw [rad_last];exact hN
   · change forwardRad R N b (middleAxis j)≤P;rw [rad_middle];exact hb j

theorem route_priceFrom_bound {B A:Type} [Fintype B] [DecidableEq B] [Fintype A]
 (route:B→A) (src:A→List Bool) (L:ℕ) (hL:∀j,(src (route j)).length≤L) (i:Fin (Fintype.card B)):
   LocalRouteCopy.priceFrom (PivotAllFanout.routeIndex route) i (PivotAllFanout.wordsIndex src)≤
      (Fintype.card B-i.val)*(2*L+4)+1:=by
   rw [LocalRouteCopy.priceFrom]
   have hi:(PivotAllFanout.wordsIndex src (PivotAllFanout.routeIndex route i)).length≤L:=by simpa [PivotAllFanout.wordsIndex,PivotAllFanout.routeIndex] using hL (PivotAllFanout.destIndex B i)
   split
   · rename_i h
     have H:=route_priceFrom_bound route src L hL ⟨i.val+1,h⟩
     have he:Fintype.card B-i.val=Fintype.card B-(i.val+1)+1:=by have :=i.isLt;omega
     change LocalRouteCopy.priceFrom (PivotAllFanout.routeIndex route) ⟨i.val+1,h⟩ (PivotAllFanout.wordsIndex src)≤(Fintype.card B-(i.val+1))*(2*L+4)+1 at H
     rw [he,Nat.add_mul];omega
   · have he:Fintype.card B-i.val=1:=by have :=i.isLt;omega
     rw [he];simp;omega
termination_by Fintype.card B-i.val
decreasing_by omega
theorem route_price_bound {B A:Type} [Fintype B] [DecidableEq B] [Fintype A] [Nonempty B]
 (route:B→A) (src:A→List Bool) (L:ℕ) (hL:∀j,(src (route j)).length≤L):
 PivotAllFanout.price route src≤Fintype.card B*(2*L+4)+2:=by
 unfold PivotAllFanout.price
 have h:=route_priceFrom_bound route src L hL ⟨0,Fintype.card_pos⟩
 simp only [Nat.sub_zero] at h
 omega


set_option maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem encoded_source (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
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
 ∃t≤bound,∃out:Cfg d,Ticks (TM2.step machine) t (start raw) out ∧ out.l=none ∧ out.var=none ∧
 out.stk (outKey d)=expected ∧ (∀j,out.stk (.raw j)=raw j):=by
 intro order labelOrder req res rad digits weights raw F mid data restricted cs src r lo hi bound expected hLraw hLsrc hWire hMidLength hDataLength hWeights
 have ho:=canonical_complete b rz
 have hn:=canonical_nd b rz
 have hlabels:∀q,q∈labelOrder:=PivotColumnMarkLoop.canonicalOrder_complete order ho
 have hnd:labelOrder.Nodup:=RoundFeedbackKernel.canonical_nodup order ho hn
 have hf:=digit_fit b rz z p hNpos
 have hrad:∀i,0<r i:=fun i=>by change 0<rad i.rev;have H:=hf i.rev;exact Nat.zero_lt_of_lt H
 have hu:∀i,r i≤P:=fun i=>rad_upper b P hR hN hb i.rev
 have hlen:(List.ofFn r).sum=labelOrder.length:=by
   have he:=PivotRawClass.block_exact (R:=R) (N:=N) rz
   change (List.ofFn (fun i=>LocalGridLookup.rad d R N b i.rev)).sum=(GreedyBox.canonicalOrder (R:=R) (N:=N) (canonical b rz)).length
   rw [rad_rev,show canonical b rz=(fun i=>List.ofFn fun j=>(rz i).symm j) from rfl,←he]
   unfold ClassDense.blockOrder
   simp only [List.length_flatten,List.map_reverse,List.sum_reverse,List.map_ofFn,Function.comp_def,List.length_ofFn]
 have ha:∀q∈req,∀c∈q,∀i∈c,i<(List.ofFn r).sum:=by
   intro q hq c hcc i hi'
   obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hq
   obtain ⟨x,_,rfl⟩:=List.mem_map.mp hcc
   obtain ⟨a,_,rfl⟩:=List.mem_map.mp hi'
   rw [hlen];exact List.idxOf_lt_length_iff.mpr (hlabels a)
 have hlv:(tokenSrc raw (PivotAtomicCore.levelIndex d)).length=v:=by simp [tokenSrc,level_token,raw,rawWords]
 obtain ⟨n,hnn,a,haRun,hla,hva,hTok,hMask,hTail,hElig,hMid,hQuota,hMinus,hData,hInc⟩:=
   PivotAtomicCore.encoded (tokenSrc raw) (digits 0) (rad 0) s w v P lo hi r req res hlv (hf 0) hs hsw hrad hu hwpos
      (by simpa [res,Bitmap.mask] using hc) ha (by simp [req,res,Recount.sourceRequests,Bitmap.mask])
 have hInit:∀j,raw (initRoute j)=PivotAtomicCore.init (tokenSrc raw) (digits 0) (rad 0) s w v lo hi r req res j:=
   init_exact rad digits v s C w W (WeightScan.rawWeights w weights) tail req res hf
 have hclass:ClassDense.denseTable r res req v=data:=by
   change ClassDense.denseTable (fun i=>LocalGridLookup.rad d R N b i.rev) res req v=data
   rw [rad_rev]
   change ClassDense.denseTable (ClassGridDenseAxes.rad R N b) (Bitmap.mask remaining) (Recount.sourceRequests (GreedyBox.canonicalOrder (fun i=>List.ofFn fun j=>(rz i).symm j)) incidence) v=data
   simpa only [r,rad,forwardRad,rad_rev,req,res,labelOrder,order,canonical,PivotRawClass.block_exact,data,F] using
     ClassGridDenseAxes.dense_table_exact rz (by simpa [r,rad,forwardRad,rad_rev] using hrad) E incidence hinc remaining v
 have hmid: (List.ofFn fun i=>PivotRankMask.word false (digits (middleAxis i)) (rad (middleAxis i)-digits (middleAxis i)-1)).flatten=mid:=by
   change _=GreedyBox.middleMask (fun i=>List.ofFn fun j=>(rz i).symm j) (fun i=>{z i})
   simpa [digits,rad,digit_middle,rad_middle,mid,order,canonical,PivotRankMaskLoop.ranks,PivotRankMaskLoop.highs] using PivotRankMaskLoop.middle_mask_exact b rz z
 have hrestrict:PivotRestrictRequests.restrict req res=cs:=PivotRestrictRequests.restrict_source labelOrder incidence remaining
 have hFinal0:=final_exact rad digits v s C w W (WeightScan.rawWeights w weights) tail req res a.stk hMask hTail hElig hMid hQuota hMinus hData hInc
 have hFinal:∀j,Sum.elim raw a.stk (finalRoute j)=src j:=by
   intro j
   have H:=hFinal0 j
   change Sum.elim raw a.stk (finalRoute j)=PivotDenseFrame.sourceWords rad (fun i=>if i=0 then 0 else digits i) (digits 0) (rad 0) (rad (lastAxis d)) C w s W
     (PivotRankMask.word true (digits 0) (rad 0-digits 0-1)) (List.ofFn fun i=>PivotRankMask.word false (digits (middleAxis i)) (rad (middleAxis i)-digits (middleAxis i)-1)).flatten
     (ClassDense.denseTable r res req v) (Recount.recountWire (PivotRestrictRequests.restrict req res)) (WeightScan.rawWeights w weights) tail j at H
   rw [hmid,hclass,hrestrict,show (fun i=>if i=0 then 0 else digits i)=PivotIntersectionScan.baseDigits b rz z from digit_base b rz z p,
     show digits 0=p.val from digit_row b rz z p,show rad 0=R from rad_row R N b,show rad (lastAxis d)=N from rad_last R N b] at H
   rw [PivotRankMask.eligible p] at H
   exact H
 have hincR:=PivotRestrictRequests.restrict_incidence_correct E incidence remaining hinc
 obtain ⟨m,hm,out,hout,hlo,hvo,he,hsrc,hwork⟩:=PivotDensePrepared.encoded_source b rz order ho hlabels hnd
   (restrictRemaining E remaining) restricted hincR F z p S P s D W w midWeights tail hw hs hquota hD hR hC hN hNpos hb hDsize hW hmids
 have hscores:∀a∈List.ofFn (pivotIntersection F z p),a≤N:=by
   intro a ha;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
   unfold pivotIntersection
   simpa using Finset.card_le_univ (rawPivotColumns F p z∩rawPivotColumns F i z)
 have hmBound:=PivotDensePrepared.dense_price_bound (0:Fin (d+2)) (lastAxis d) src R N C P w L (List.ofFn (pivotIntersection F z p)) cs
   (Bitmap.mask (topRows (pivotIntersection F z p) p s)) mid data (Bitmap.mask (∅:Finset (Fin N))) weights
   hLsrc (by simp) hscores (by simp [cs,Recount.sourceRequests]) (by simp [Bitmap.mask_length]) hMidLength hDataLength (by simp [Bitmap.mask_length]) hWeights hWire
 have hm':m≤PivotDensePrepared.densePriceP (d+2) R N C P w L:=hm.trans hmBound
 rcases a with ⟨q,u,a⟩;change q=none at hla;change u=none at hva;subst q;subst u
 have hInitFun:(fun j=>raw (initRoute j))=PivotAtomicCore.init (tokenSrc raw) (digits 0) (rad 0) s w v lo hi r req res:=funext hInit
 have hA:Ticks (TM2.step (@PivotAtomicCore.machine d)) n (PivotAtomicCore.cfg (some (.tokens (PivotTokenFields.phaseAt (d+4) 0))) none (fun j=>raw (initRoute j))) (PivotAtomicCore.cfg none none a):=by rw [hInitFun];exact haRun
 obtain ⟨out',hrun,hl',hv',hout',hraw'⟩:=execute raw a n hA src hFinal m out hout hlo hvo
 have h1:=route_price_bound (@initRoute d) raw L (fun j=>hLraw _)
 have h2:=route_price_bound (@finalRoute d) (Sum.elim raw a) L (fun j=>by rw [hFinal];exact hLsrc _)
 refine ⟨_,?_,out',hrun,hl',hv',hout'.trans he,hraw'⟩
 change n≤PivotTokenFields.cost (tokenSrc raw) 0+1+(2*(R-1)+5)+(PivotRankMaskLoop.cost lo hi d+1)+(3*s+10+2*s*(2*w+3))+
    (ClassRawStatic.price r w+ClassRawQuery.copyPrice r 0+1+ClassDense.clock (d+2) P (List.ofFn r).sum (capacity (initialState r)) w v req res+1+
        2*(Recount.recountWire req).length+req.length+5)+1 at hnn
 unfold bound
 exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h1 hnn) h2) hm') (le_refl 1)
end SharpSparseBases.Algorithm.Binary.PivotRawAttemptMachine

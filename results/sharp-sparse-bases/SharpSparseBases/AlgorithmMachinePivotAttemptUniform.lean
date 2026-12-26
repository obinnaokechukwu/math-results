module
public import SharpSparseBases.AlgorithmMachinePivotAttemptBudget
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
open SharpSparseBases.Algorithm WeightedGreedy
open PivotRawAttemptRoute PivotRawAttemptMachine LocalOdometer
open Turing ConditionalTM2
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
def stepSize (labels:ℕ):ℕ:=2*labels+2
def attemptNext (order:∀i,List (Z i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
 (v:ℕ) (z:GridTuple Z) (p:Fin R) (s:ℕ) (costMid:Fin d→ℚ) (costLast:ℚ) (tail:List Bool):List Bool:=
 match pivotCandidate (restrictRemaining E remaining) (dyadicClass (restrictRemaining E remaining) v) z p s costMid costLast with
 | none=>tail
 | some t=>true::FieldParse.wire (Recount.sourceRow (GreedyBox.canonicalOrder order) t.box)++tail
omit [∀i,Fintype (Z i)] in
theorem next_length (order:∀i,List (Z i)) (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (remaining:Finset (Fin C))
 (v:ℕ) (z:GridTuple Z) (p:Fin R) (s:ℕ) (costMid:Fin d→ℚ) (costLast:ℚ) (tail:List Bool):
 (attemptNext order E remaining v z p s costMid costLast tail).length≤tail.length+stepSize (GreedyBox.canonicalOrder (R:=R) (N:=N) order).length:=by
 unfold attemptNext
 split
 · omega
 · simp [FieldParse.wire,Recount.sourceRow,stepSize];omega
omit [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] in
theorem fields_bound (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (v:ℕ) (z:GridTuple Z) (p:Fin R) (s P:ℕ)
 (hv:v≤P) (hs:s≤P) (hR:R≤P) (hb:∀i,b i≤P):∀i,fields rz v z p s i≤P:=by
 intro i
 refine Fin.cases ?_ (fun i=>?_) i
 · exact hv
 · refine Fin.lastCases ?_ (fun i=>?_) i
   · change fields rz v z p s (Fin.last (d+2))≤P
     rw [field_quota];omega
   · refine Fin.lastCases ?_ (fun j=>?_) i
     · change fields rz v z p s (lastAxis d).castSucc≤P
       rw [field_pivot];exact p.isLt.le.trans hR
     · change fields rz v z p s (middleAxis j).castSucc≤P
       rw [field_middle];exact (rz j (z j)).isLt.le.trans (hb j)
set_option maxHeartbeats 4000000 in
theorem encoded_uniform (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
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
 let M:=rawBudget (fun i=>rad i.rev) R N C P w L req res
 tail.length+stepSize labels.length≤tailLimit→params.length≤paramLimit→
 ∃n≤cycleBudget d P L U tailLimit M,
 Ticks (TM2.step machine) n (input static params)
   (input (staticWords rad C w W weights (Recount.recountWire req) res expected) suffix):=by
 intro order labels req res rad weights static expected params L U M hTail hParams
 have hsP:s≤P:=by omega
 have ht:tail.length≤tailLimit:=by omega
 obtain ⟨hRaw,hSrc,hWire,hMid,hData,hWeights⟩:=raw_source_widths b rz E incidence remaining v z p P s D W w tailLimit midWeights tail hv hsP hR hN hC hNpos hb ht
 let raw:=rawWords rad (attemptDigits b rz z p) v s C w W weights (Recount.recountWire req) res tail
 let x:=fields rz v z p s
 have hU:∀j,(state static (PivotParameterOrder.keyRecord (List.ofFn x)++suffix) j).length≤U:=by
   intro j;cases j with
   | static j=>
     have H:(static j).length≤L:=by
       have he:static=protectedWords raw:=(protected_exact rad (attemptDigits b rz z p) v s C w W weights (Recount.recountWire req) res tail).symm
       rw [he];cases j <;> simp only [protectedWords] <;> first | exact Nat.zero_le _ | exact hRaw _
     change (static j).length≤U;unfold U;omega
   | decode j=>cases j with
     | header j=>cases j with
       | stream=>change (PivotParameterOrder.keyRecord (List.ofFn x)++suffix).length≤U
                 rw [field_record]
                 change params.length≤L+paramLimit;omega
       | _=>exact Nat.zero_le _
     | _=>exact Nat.zero_le _
   | _=>exact Nat.zero_le _
 obtain ⟨t,ht,n,hn,hRun⟩:=encoded_source b rz E incidence hinc remaining v z p
   S P s D W w L midWeights tail suffix U hw hwpos hsw hc hs hquota hD hR hC hN hNpos hb hDsize hW hmids hRaw hSrc hWire hMid hData hWeights hU
 have hTok:∀i,(tokenSrc raw i).length≤P:=by
   intro i
   unfold tokenSrc tokenRoute
   split
   · rename_i hi;simpa [raw,rawWords] using rad_upper b P hR hN hb ⟨i.val,hi⟩
   · split <;> simp [raw,rawWords,hv,hC]
 have hLo:∀i,attemptDigits b rz z p (middleAxis i)+(rad (middleAxis i)-attemptDigits b rz z p (middleAxis i)-1)≤P:=by
   intro i;have h1:=digit_fit b rz z p hNpos (middleAxis i)
   have h2:=rad_upper b P hR hN hb (middleAxis i)
   change _<rad (middleAxis i) at h1;change rad (middleAxis i)≤P at h2;omega
 have hBudget:=raw_clock_le (fun i=>rad i.rev) R N C P w L s v req res (tokenSrc raw)
   (fun i=>attemptDigits b rz z p (middleAxis i)) (fun i=>rad (middleAxis i)-attemptDigits b rz z p (middleAxis i)-1) hTok hLo hsP hv
 have htM:t≤M:=ht.trans hBudget
 have hx:=fields_bound b rz v z p s P hv hsP hR hb
 have hRoute:=route_exact (N:=N) rz v z p s C w W hs weights (Recount.recountWire req) res tail suffix
 have he:expected.length≤tailLimit:=by have h:=next_length order E remaining v z p s (fun i=>(midWeights i:ℚ)/D) ((W:ℚ)/D) tail;change expected.length≤tail.length+stepSize labels.length at h;omega
 have hBudget2:=cycle_budget_le static raw x suffix P L U tailLimit t M expected.length hx hRoute hRaw htM he
 exact ⟨n,hn.trans hBudget2,hRun⟩
end SharpSparseBases.Algorithm.Binary.PivotAttemptCycle

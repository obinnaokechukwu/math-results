module
public import SharpSparseBases.AlgorithmMachinePivotAttemptCycle
public import SharpSparseBases.AlgorithmMachinePivotAttemptSource
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotAttemptCycle
open SharpSparseBases.Algorithm WeightedGreedy
open Turing ConditionalTM2
open PivotRawAttemptRoute PivotRawAttemptMachine
open LocalOdometer (initialState capacity)
variable {d R N C:ℕ} {Z:Fin d→Type} {b:Fin d→ℕ}
def staticWords (rad:Fin (d+2)→ℕ) (C w W:ℕ) (weights incidence res tail:List Bool):RawBank d→List Bool:=
 protectedWords (rawWords rad (fun _=>0) 0 0 C w W weights incidence res tail)
theorem protected_exact (rad digits:Fin (d+2)→ℕ) (v s C w W:ℕ) (weights incidence res tail:List Bool):
 protectedWords (rawWords rad digits v s C w W weights incidence res tail)=staticWords rad C w W weights incidence res tail:=by
 funext j;cases j <;> rfl
theorem static_update (rad:Fin (d+2)→ℕ) (C w W:ℕ) (weights incidence res old next:List Bool):
 Function.update (staticWords rad C w W weights incidence res old) Raw.tail next=staticWords rad C w W weights incidence res next:=by
 funext j;cases j <;> rfl
def fields (rz:∀i,Z i≃Fin (b i)) (v:ℕ) (z:GridTuple Z) (p:Fin R) (s:ℕ):Fin (d+3)→ℕ:=
 Fin.cons v (Fin.snoc (Fin.snoc (fun i=>(rz i (z i)).val) p.val) (s-1))
theorem field_record (rz:∀i,Z i≃Fin (b i)) (v:ℕ) (z:GridTuple Z) (p:Fin R) (s:ℕ):
 List.ofFn (fields rz v z p s)=PivotParameterOrder.attemptKey rz (v,z,p,s):=by
 unfold fields PivotParameterOrder.attemptKey
 rw [List.ofFn_cons,GridChosenSource.ofFn_snoc,GridChosenSource.ofFn_snoc]
 simp [List.append_assoc]
theorem field_level (rz:∀i,Z i≃Fin (b i)) (v:ℕ) (z:GridTuple Z) (p:Fin R) (s:ℕ):
 fields rz v z p s 0=v:=rfl
theorem field_quota (rz:∀i,Z i≃Fin (b i)) (v:ℕ) (z:GridTuple Z) (p:Fin R) (s:ℕ):
 fields rz v z p s (Fin.last (d+2))=s-1:=by
 change fields rz v z p s (Fin.last (d+1)).succ=s-1
 simp only [fields,Fin.cons_succ,Fin.snoc_last]
theorem field_pivot (rz:∀i,Z i≃Fin (b i)) (v:ℕ) (z:GridTuple Z) (p:Fin R) (s:ℕ):
 fields rz v z p s (lastAxis d).castSucc=p.val:=by
 have h:(lastAxis d).castSucc=(Fin.last d).castSucc.succ:=rfl
 rw [h];simp only [fields,Fin.cons_succ,Fin.snoc_castSucc,Fin.snoc_last]
theorem field_middle (rz:∀i,Z i≃Fin (b i)) (v:ℕ) (z:GridTuple Z) (p:Fin R) (s:ℕ) (i:Fin d):
 fields rz v z p s (middleAxis i).castSucc=(rz i (z i)).val:=by
 have h:(middleAxis i).castSucc=i.castSucc.castSucc.succ:=rfl
 rw [h];simp only [fields,Fin.cons_succ,Fin.snoc_castSucc]
theorem decoded_field {d:ℕ} (x:Fin (d+3)→ℕ) (i:Fin (d+2)) (suffix:List Bool):
 decoded x suffix (.header (.field i.castSucc))=List.replicate (x i.castSucc) false:=by
 have hn:i.val≠d+2:=Nat.ne_of_lt i.isLt
 simp [decoded,PivotAttemptDecode.owners,RawHeader.owners,PivotAttemptDecode.finalFields,Fin.ext_iff,hn]
theorem decoded_level {d:ℕ} (x:Fin (d+3)→ℕ) (suffix:List Bool):
 decoded x suffix (.header (.field 0))=List.replicate (x 0) false:=by
 exact decoded_field x 0 suffix
theorem decoded_quota {d:ℕ} (x:Fin (d+3)→ℕ) (suffix:List Bool):
 decoded x suffix .quota=List.replicate (x (Fin.last (d+2))+1) true:=rfl
theorem route_exact (rz:∀i,Z i≃Fin (b i)) (v:ℕ) (z:GridTuple Z) (p:Fin R) (s C w W:ℕ) (hs:0<s)
 (weights incidence res tail suffix:List Bool):
 let rad:=forwardRad R N b
 let raw:=rawWords rad (attemptDigits b rz z p) v s C w W weights incidence res tail
 let static:=staticWords rad C w W weights incidence res tail
 ∀j,Sum.elim static (decoded (fields rz v z p s) suffix) (route j)=raw j:=by
 intro rad raw static j
 cases j with
 | level=>change decoded (fields rz v z p s) suffix (.header (.field 0))=List.replicate v false
          rw [decoded_level,field_level]
 | quota=>change decoded (fields rz v z p s) suffix .quota=List.replicate s true
          rw [decoded_quota,field_quota];congr 1;omega
 | rank i=>
   refine Fin.cases ?_ (fun j=>?_) i
   · change decoded (fields rz v z p s) suffix (.header (.field (lastAxis d).castSucc))=List.replicate (attemptDigits b rz z p 0) false
     rw [decoded_field,field_pivot,digit_row]
   · refine Fin.lastCases ?_ (fun j=>?_) j
     · have he:((Fin.last d).succ:Fin (d+2))=lastAxis d:=rfl
       rw [he];simp [route,static,staticWords,protectedWords,raw,rawWords,digit_last]
     · change Sum.elim static (decoded (fields rz v z p s) suffix) (route (.rank (middleAxis j)))=List.replicate (attemptDigits b rz z p (middleAxis j)) false
       have h0:middleAxis j≠0:=by simp [middleAxis,Fin.ext_iff]
       have hl:middleAxis j≠lastAxis d:=by intro h;have H:=congrArg Fin.val h;change j.val+1=d+1 at H;have :=j.isLt;omega
       simp only [route,hl,h0,ite_false,Sum.elim_inr]
       rw [decoded_field,field_middle,digit_middle]
 | _=>rfl


variable [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)]
set_option maxHeartbeats 4000000 in
set_option linter.unusedVariables false in
theorem encoded_source (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
 (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
 (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc:∀c x,x∈incidence c↔x∈E c)
 (remaining:Finset (Fin C)) (v:ℕ) (z:GridTuple Z) (p:Fin R)
 (S P s D W w L:ℕ) (midWeights:Fin d→ℕ) (tail suffix:List Bool) (U:ℕ)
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
 let bound:ℕ:=Fintype.card (PivotRawAttemptMachine.AtomBank d)*(2*L+4)+2+
   (PivotTokenFields.cost (tokenSrc raw) 0+1+(2*(R-1)+5)+(PivotRankMaskLoop.cost lo hi d+1)+
    (3*s+10+2*s*(2*w+3))+
    (ClassRawStatic.price r w+ClassRawQuery.copyPrice r 0+1+
     ClassDense.clock (d+2) P (List.ofFn r).sum (capacity (initialState r)) w v req res+1+
     2*(Recount.recountWire req).length+req.length+5)+1)+
   (Fintype.card (PivotRawAttemptMachine.SrcBank d)*(2*L+4)+2)+PivotDensePrepared.densePriceP (d+2) R N C P w L+1
 let expected:=match pivotCandidate (restrictRemaining E remaining) F z p s (fun i=>(midWeights i:ℚ)/D) ((W:ℚ)/D) with
   | none=>tail
   | some t=>true::FieldParse.wire (Recount.sourceRow labelOrder t.box)++tail
 (∀j,(raw j).length≤L)→(∀j,(src j).length≤L)→
 (Recount.recountWire cs).length≤L→mid.length≤L→data.length≤L→(WeightScan.rawWeights w weights).length≤L→

 let static:=staticWords rad C w W (WeightScan.rawWeights w weights) (Recount.recountWire req) res tail
 let x:=fields rz v z p s
 (∀j,(state static (PivotParameterOrder.keyRecord (List.ofFn x)++suffix) j).length≤U)→
 ∃t≤bound,∃n≤cyclePrice static x suffix t U expected.length,
 Ticks (TM2.step machine) n
  (input static (PivotParameterOrder.keyRecord (PivotParameterOrder.attemptKey rz (v,z,p,s))++suffix))
  (input (staticWords rad C w W (WeightScan.rawWeights w weights) (Recount.recountWire req) res expected) suffix):=by
 intro order labelOrder req res rad digits weights raw F mid data restricted cs src r lo hi bound expected hLraw hLsrc hWire hMidLength hDataLength hWeights static x hU
 obtain ⟨t,ht,out,hout,hl,hv,hresult,hraw⟩:=PivotRawAttemptMachine.encoded_source b rz E incidence hinc remaining v z p
   S P s D W w L midWeights tail hw hwpos hsw hc hs hquota hD hR hC hN hNpos hb hDsize hW hmids
   hLraw hLsrc hWire hMidLength hDataLength hWeights
 have hRoute:∀j,Sum.elim static (decoded x suffix) (route j)=raw j:=
   route_exact rz v z p s C w W hs (WeightScan.rawWeights w weights) (Recount.recountWire req) res tail suffix
 obtain ⟨n,hn,hRun⟩:=encoded_step static raw x suffix hRoute t U hU out hout hl hv
 change out.stk (PivotRawAttemptMachine.outKey d)=expected at hresult
 rw [hresult] at hn hRun
 have he:Function.update static Raw.tail expected=staticWords rad C w W (WeightScan.rawWeights w weights) (Recount.recountWire req) res expected:=static_update rad C w W (WeightScan.rawWeights w weights) (Recount.recountWire req) res tail expected
 rw [he] at hRun
 have hk:List.ofFn x=PivotParameterOrder.attemptKey rz (v,z,p,s):=field_record rz v z p s
 rw [hk] at hRun
 exact ⟨t,ht,n,hn,hRun⟩
end SharpSparseBases.Algorithm.Binary.PivotAttemptCycle

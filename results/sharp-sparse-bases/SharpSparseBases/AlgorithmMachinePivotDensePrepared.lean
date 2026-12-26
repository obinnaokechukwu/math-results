module
public import SharpSparseBases.AlgorithmMachinePivotDenseFrame
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotDensePrepared
open Turing StackLinker CountedStackCompiler ConditionalTM2
open SharpSparseBases.Algorithm
abbrev Bank (K:ℕ):=FiniteFanout.Bank (PivotDenseCandidate.Bank K) (PivotDenseFrame.sourceCount K)
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
inductive Phase (K D:ℕ) | copy (p:FiniteFanout.Phase D) | candidate (p:PivotDenseCandidate.Phase K) | done
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K (PivotDenseFrame.destCount K)) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K (PivotDenseFrame.destCount K)) Register
def copyLayout (K:ℕ):Layout (@Alphabet K) (@Alphabet K):=⟨(Equiv.refl _).toEmbedding,fun _=>Equiv.refl Bool⟩
def denseLayout (K:ℕ):Layout (@PivotDenseCandidate.Alphabet K) (@Alphabet K):=
 ⟨⟨FiniteFanout.Bank.child,fun _ _ h=>FiniteFanout.Bank.child.inj h⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine {K:ℕ} (axis last:Fin K):Phase K (PivotDenseFrame.destCount K)→Stmt K
 | .copy p=>relocate (copyLayout K) Phase.copy (fun _=>.candidate (.rows (.top (.row .next)))) (PivotDenseFrame.copyMachine axis last p)
 | .candidate p=>relocate (denseLayout K) Phase.candidate (fun _=>.done) (PivotDenseCandidate.machine axis last axis p)
 | .done=>.load (fun _=>none) .halt
noncomputable def input {K:ℕ} (src:PivotDenseFrame.Source K→List Bool):Cfg K:=
 ⟨some (.copy (.run (LocalRouteCopy.firstPhase (PivotDenseFrame.destCount K)))),none,FiniteFanout.owners (fun _=>[]) (PivotDenseFrame.wordsIndex src)⟩
def queueKey (K:ℕ):Bank K:=.child (.filter (.emit .queue))
theorem stack_calls {K:ℕ} (axis last:Fin K) (p:Phase K (PivotDenseFrame.destCount K)):stackCalls (machine axis last p)≤4:=by
 cases p with
 | copy p=>rw [machine,relocate_calls];exact (FiniteFanout.calls _ _ _ p).trans (by decide)
 | candidate p=>rw [machine,relocate_calls];exact PivotDenseCandidate.stack_calls axis last axis p
 | done=>simp [machine,stackCalls]
theorem encoded_from_frame {K:ℕ} (axis last:Fin K) (src:PivotDenseFrame.Source K→List Bool)
 (child:PivotDenseCandidate.Store K) (hframe:∀j,src (PivotDenseFrame.route axis last j)=child j)
 (t:ℕ) (z:PivotDenseCandidate.Cfg K)
 (h:Ticks (TM2.step (PivotDenseCandidate.machine axis last axis)) t
   (PivotDenseCandidate.cfg (some (.rows (.top (.row .next)))) none child) z)
 (hl:z.l=none):
 ∃out:Cfg K,Ticks (TM2.step (machine axis last)) (PivotDenseFrame.price axis last src+t+1) (input src) out ∧
  out.l=none ∧ out.var=none ∧ (∀j,out.stk (.child j)=z.stk j) ∧
  (∀i,out.stk (.source i)=PivotDenseFrame.wordsIndex src i) ∧ out.stk .work=[]:=by
 have hcopy:=PivotDenseFrame.encoded_frame axis last src
 have H:(fun j=>src (PivotDenseFrame.route axis last j))=child:=funext hframe
 rw [H] at hcopy
 have hrel:Related (copyLayout K) Phase.copy (fun _=>.candidate (.rows (.top (.row .next))))
  (FiniteFanout.cfg (some (.run (LocalRouteCopy.firstPhase (PivotDenseFrame.destCount K)))) none (fun _=>[]) (PivotDenseFrame.wordsIndex src)) (input src):=by
   refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
 obtain ⟨a,ha,hp,hf⟩:=halt_to_next (copyLayout K) Phase.copy (fun _=>.candidate (.rows (.top (.row .next))))
   (PivotDenseFrame.copyMachine axis last) (machine axis last) (fun _=>rfl) hcopy hrel
 have he:a=FiniteFanout.owners child (PivotDenseFrame.wordsIndex src):=by
   funext j;have H:=congrFun hp j
   change (a j).map id=_ at H;rw [List.map_id] at H;exact H
 rw [he] at ha
 rcases z with ⟨q,v,z⟩;change q=none at hl;subst q
 have hrel2:Related (denseLayout K) Phase.candidate (fun _=>.done)
   (PivotDenseCandidate.cfg (some (.rows (.top (.row .next)))) none child)
   (⟨some (.candidate (.rows (.top (.row .next)))),none,FiniteFanout.owners child (PivotDenseFrame.wordsIndex src)⟩:Cfg K):=by
   refine ⟨rfl,rfl,?_⟩;funext j;change List.map id _=_;rw [List.map_id];rfl
 obtain ⟨a2,h2,hp2,hf2⟩:=halt_to_next (denseLayout K) Phase.candidate (fun _=>.done)
    (PivotDenseCandidate.machine axis last axis) (machine axis last) (fun _=>rfl) h hrel2
 have h3:TM2.step (machine axis last) (⟨some .done,v,a2⟩:Cfg K)=some ⟨none,none,a2⟩:=rfl
 refine ⟨_,ticks_join (ticks_join ha h2) (ticks_one h3),rfl,rfl,?_,?_,?_⟩
 · intro j;have H:=congrFun hp2 j;change (a2 (.child j)).map id=z j at H;simpa using H
 · intro i;exact hf2 _ (by intro j e;cases e)
 · exact hf2 _ (by intro j e;cases e)


open WeightedGreedy
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
set_option linter.unusedVariables false in
set_option maxHeartbeats 4000000 in
theorem encoded_source (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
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
    ∃t≤PivotDenseFrame.price axis last src+(R*PivotRowLoop.rowClock N WC+2+R*(7*N+11)+2+1+(N+1)*BucketLoop.passClock scores N N+1+1+(R+3)+
      (N*PivotColumnMarkLoop.price N R mid.length cs+N*(7*cs.length+11)+3)+1)+
      (N*(WC+3)+1+N+2)+
      (PivotBaseDot.setupPrice (PivotBaseDot.source (Bitmap.mask rows) mid emptyLast (WeightScan.rawWeights w weights))+
       2*(R+mid.length+N)+13+WeightScan.clock w weights.length+1)+1+
      (2*N+3+(N*(14*C+23)+5)+(P*PivotRoundLoop.roundBound C P w P+2+4*N+6+(2*N+3)+2*(R+mid.length+N)+13+
        (3*(R+mid.length+N)+5)+2)+2)+1+1,
       ∃out:Cfg (d+2),Ticks (TM2.step (machine axis last)) t (input src) out ∧
       out.l=none ∧ out.var=none ∧ out.stk (queueKey (d+2))=expected ∧
       (∀i,out.stk (.source i)=PivotDenseFrame.wordsIndex src i) ∧ out.stk .work=[]:=by
  intro rad data base axis last WC scores eligible initialBucket rows mid cs startTop startMark startRows obase startOcc weights emptyLast startBase startFilter costMid costLast expected src
  obtain ⟨t,ht,z,hz,hl,he⟩:=PivotDenseCandidate.encoded_dense_candidate b rz order ho hlabels hnd E incidence hinc F z p S P s D W w midWeights tail hw hs hquota hD hR hC hN hNpos hb hDsize hW hmids
  have hne:axis≠last:=by intro h;have H:=congrArg Fin.val h;change 0=d+1 at H;omega
  have hm:emptyLast=List.replicate N false:=by
    apply List.ext_getElem (by simp [emptyLast,Bitmap.mask])
    intro i hi hj
    simp [emptyLast,Bitmap.mask,List.getElem_replicate]
  have hp:PivotDenseFrame.planned axis last rad base p.val R N C w s W eligible mid data (Recount.recountWire cs) (WeightScan.rawWeights w weights) tail=PivotDenseCandidate.owners startRows startOcc startBase startFilter:=by
    dsimp only [PivotDenseFrame.planned,startRows,startTop,startMark,startOcc,startBase,startFilter,obase,PivotOccupancyScan.sourceBase]
    rw [hm]
  have hframe:∀j,src (PivotDenseFrame.route axis last j)=PivotDenseCandidate.owners startRows startOcc startBase startFilter j:=by
    intro j
    exact (PivotDenseFrame.route_exact axis last hne rad base p.val R N C w s W eligible mid data (Recount.recountWire cs) (WeightScan.rawWeights w weights) tail j).trans (congrFun hp j)
  obtain ⟨out,hr,hhalt,hreg,hp,hsrc,hwork⟩:=encoded_from_frame axis last src _ hframe t z hz hl
  change t≤(R*PivotRowLoop.rowClock N WC+2+R*(7*N+11)+2+1+(N+1)*BucketLoop.passClock scores N N+1+1+(R+3)+
      (N*PivotColumnMarkLoop.price N R mid.length cs+N*(7*cs.length+11)+3)+1)+
      (N*(WC+3)+1+N+2)+
      (PivotBaseDot.setupPrice (PivotBaseDot.source (Bitmap.mask rows) mid emptyLast (WeightScan.rawWeights w weights))+
       2*(R+mid.length+N)+13+WeightScan.clock w weights.length+1)+1+
      (2*N+3+(N*(14*C+23)+5)+(P*PivotRoundLoop.roundBound C P w P+2+4*N+6+(2*N+3)+2*(R+mid.length+N)+13+
        (3*(R+mid.length+N)+5)+2)+2)+1 at ht
  exact ⟨_,by omega,out,hr,hhalt,hreg,(hp (.filter (.emit .queue))).trans he,hsrc,hwork⟩
end SharpSparseBases.Algorithm.Binary.PivotDensePrepared

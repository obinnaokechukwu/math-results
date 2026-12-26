module
public import SharpSparseBases.AlgorithmMachinePivotTopRowsExact
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotTopRowsPipeline
open SharpSparseBases.Algorithm WeightedGreedy
open Turing ConditionalTM2
variable {d R N:ℕ} {Z:Fin d→Type} [∀j,DecidableEq (Z j)]
theorem encoded_source_row_frame (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z) (p:Fin R) (U quota:ℕ)
    (hR:R≤U) (hN:N≤U) (hb:∀j,b j≤U):
    let rad:=LocalGridLookup.rad d R N b
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F)
      (LocalGridMembership.dims d R N b)
    let base:=PivotIntersectionScan.baseDigits b rz z
    let axis:Fin (d+2):=0
    let last:=Fin.last (d+1)
    let W:=PivotIntersectionScan.pairClockBound (d+2) U data.length
    let i:Fin (d+2):=0
    let scores:=List.ofFn (pivotIntersection F z p)
    let eligible:=List.ofFn fun x:Fin R=>decide (x≠p)
    let initialBucket:=BucketLoop.owners [false] eligible [] [] [] quota N false (List.replicate R false)
    ∃n≤R*PivotRowLoop.rowClock N W+2+R*(7*N+11)+2+1+(N+1)*BucketLoop.passClock scores N N+1+1,
      ∃out:Cfg (d+2),Ticks (TM2.step (machine axis last i)) n
        (cfg (some (.row .next)) none (PivotRowLoop.owners axis last rad base p.val 0 0 data R N 0 0 [false]) initialBucket) out ∧
      out.l=none ∧ out.var=none ∧ out.stk (.row (.scan (.child (.child .data))))=data ∧
      ∃side:Bool,out.stk (.bucket (.mask side))=(Bitmap.mask (topRows (pivotIntersection F z p) p quota)).reverse ∧
        out.stk (.bucket (.mask (!side)))=[]:=by
  intro rad data base axis last W i scores eligible initialBucket
  obtain ⟨n,hn,hr⟩:=PivotRowLoop.encoded_source_rows b rz F z p U hR hN hb
  let xs:=List.ofFn fun x:Fin R=>List.replicate (pivotIntersection F z p x) true
  let zBucket:=BucketLoop.descend scores eligible N quota (List.replicate R false)
  have hscore:∀x:Fin R,pivotIntersection F z p x≤N:=by
    intro x
    unfold pivotIntersection
    simpa using Finset.card_le_univ (s:=rawPivotColumns F p z∩rawPivotColumns F x z)
  obtain ⟨m,hm,side,hs,hbits⟩:=BucketLoop.encoded_source_topRows (pivotIntersection F z p) p N quota hscore
  let bEnd:=BucketLoop.owners (BucketLoop.scoreWire scores) eligible [] [] [] zBucket.1 0 side zBucket.2
  let rStart:=PivotRowLoop.owners axis last rad base p.val 0 0 data R N 0 0 [false]
  let rEnd:=PivotRowLoop.owners axis last rad base p.val R 0 data 0 N 0 0 (TrialList.queueWire xs.reverse)
  have hq:TrialList.queueWire xs=BucketLoop.scoreWire scores:=by
    unfold BucketLoop.scoreWire scores xs
    congr 1
    simp [List.map_ofFn,BucketScan.tok,Function.comp_def]
  have hrow:rEnd .tail=TrialList.queueWire xs.reverse:=rfl
  have hbt:initialBucket .scores=[false]:=rfl
  have he (ls:List (List Bool)):ls.flatMap (fun word=>true::FieldParse.wire word)++[false]=TrialList.queueWire ls:=by
    induction ls with
    | nil=>rfl
    | cons x ls ih=>simp [TrialList.queueWire,List.flatMap_cons,List.append_assoc,ih]
  rw [he] at hr
  have hh:Ticks (TM2.step (PivotRowLoop.machine axis last i)) n ⟨some .next,none,rStart⟩ ⟨none,none,rEnd⟩:=hr
  have hB:Function.update initialBucket .scores (TrialList.queueWire xs)=BucketLoop.owners
      (BucketLoop.scoreWire scores) eligible [] [] [] quota N false (List.replicate R false):=by
    rw [hq]
    funext k
    cases k <;> rfl
  have ht:Ticks (TM2.step BucketLoop.machine) m
    ⟨some (.copy false false (.read false)),none,Function.update initialBucket .scores (TrialList.queueWire xs.reverse.reverse)⟩ ⟨none,none,bEnd⟩:=by
    rw [List.reverse_reverse,hB]
    exact hs
  have H:=joinStages axis last i rStart rEnd initialBucket bEnd xs.reverse n m hrow hbt hh ht
  have hlen:(xs.reverse.map (fun x=>7*x.length+11)).sum≤R*(7*N+11):=by
    have hL:∀a∈xs.reverse,7*a.length+11≤7*N+11:=by
      intro a ha
      rw [List.mem_reverse] at ha
      obtain ⟨j,rfl⟩:=List.mem_ofFn.mp ha
      simp only [List.length_replicate]
      have :=hscore j
      omega
    calc _≤(xs.reverse.map (fun _=>7*N+11)).sum:=List.sum_le_sum hL
         _=_:=by simp [xs,Function.comp_def]
  refine ⟨_,?_,_,H,rfl,rfl,rfl,side,?_,?_⟩
  · change n≤R*PivotRowLoop.rowClock N W+2 at hn
    change m≤(N+1)*BucketLoop.passClock scores N N+1 at hm
    omega
  · change bEnd (.mask side)=(Bitmap.mask (topRows (pivotIntersection F z p) p quota)).reverse
    have hlen:zBucket.2.length=R:=by
      rw [BucketLoop.descend_length scores eligible _ _ _ (by simp [scores,eligible]) (by simp [scores])]
      simp [scores]
    have he:zBucket.2.reverse=Bitmap.mask (topRows (pivotIntersection F z p) p quota):=by
      apply List.ext_getElem (by simp [hlen,Bitmap.mask_length])
      intro j hj hj'
      have hjR:j<R:=by simpa [hlen] using hj
      have hh:=hbits ⟨j,hjR⟩
      have hget:zBucket.2.reverse[j]?.getD false=zBucket.2.reverse[j]'hj:=by
        rw [List.getElem?_eq_getElem hj];rfl
      change zBucket.2.reverse[j]?.getD false=true↔_ at hh
      rw [hget] at hh
      simp only [Bitmap.mask,List.getElem_ofFn]
      apply Bool.eq_iff_iff.mpr
      simpa using hh
    have hrev:=congrArg List.reverse he
    simpa [bEnd,BucketLoop.owners] using hrev
  · cases side <;> rfl
end SharpSparseBases.Algorithm.Binary.PivotTopRowsPipeline

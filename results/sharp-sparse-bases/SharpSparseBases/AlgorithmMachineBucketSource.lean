module
public import SharpSparseBases.AlgorithmMachineBucketLoop
public import SharpSparseBases.AlgorithmMachinePivotBucketOrder
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.BucketLoop
open SharpSparseBases.Algorithm
open Turing ConditionalTM2

def pick {α:Type}:List α→List Bool→List α
  | x::xs,true::bs=>x::pick xs bs
  | _::xs,false::bs=>pick xs bs
  | _,_=>[]

theorem scan_accumulate (threshold:ℕ) (scores:List ℕ) (eligible dense:List Bool) (quota:ℕ):
    BucketScan.scan threshold scores eligible quota dense=
      ((BucketScan.scan threshold scores eligible quota []).1,
        (BucketScan.scan threshold scores eligible quota []).2++dense):=by
  induction scores generalizing eligible dense quota with
  | nil=>rfl
  | cons a as ih=>
    cases eligible with
    | nil=>rfl
    | cons b bs=>
      rw [BucketScan.scan,BucketScan.scan]
      rw [ih bs (BucketScan.selected b quota threshold a::dense) _,ih bs [BucketScan.selected b quota threshold a] _]
      simp

theorem bucket_pick {α:Type} (xs:List α) (score:α→ℕ) (ok:α→Bool) (threshold quota:ℕ):
    let z:=BucketScan.scan threshold (xs.map score) (xs.map ok) quota []
    let hits:=xs.filter (fun x=>ok x&&decide (score x=threshold))
    pick xs z.2.reverse=hits.take quota ∧ z.1=quota-hits.length:=by
  intro z hits
  induction xs generalizing quota with
  | nil=>simp [z,hits,BucketScan.scan,pick]
  | cons x xs ih=>
    let hit:=BucketScan.selected (ok x) quota threshold (score x)
    let rem:=quota-hit.toNat
    let tail:=BucketScan.scan threshold (xs.map score) (xs.map ok) rem []
    have he:z=(tail.1,tail.2++[hit]):=by
      unfold z
      simp only [List.map_cons,BucketScan.scan]
      exact scan_accumulate threshold (xs.map score) (xs.map ok) [hit] rem
    rw [he]
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
    have hh:=ih rem
    dsimp only at hh
    change pick xs tail.2.reverse=(xs.filter (fun x=>ok x&&decide (score x=threshold))).take rem ∧
      tail.1=rem-(xs.filter (fun x=>ok x&&decide (score x=threshold))).length at hh
    by_cases hx:(ok x&&decide (score x=threshold))=true
    · cases quota with
      | zero=>
        have hhit:hit=false:=by simp [hit,BucketScan.selected]
        rw [hhit,pick]
        simpa [rem,hhit] using hh
      | succ q=>
        have hhit:hit=true:=by
          unfold hit BucketScan.selected
          rw [hx]
          simp
        have hrem:rem=q:=by simp [rem,hhit]
        have hH:hits=x::xs.filter (fun x=>ok x&&decide (score x=threshold)):=by
          unfold hits
          rw [List.filter_cons]
          simp only [hx,ite_true]
        rw [hhit,pick,hh.1,hh.2,hH,hrem,List.take_succ_cons,List.length_cons]
        simp
    · have hf:(ok x&&decide (score x=threshold))=false:=Bool.eq_false_iff.mpr hx
      have hhit:hit=false:=by unfold hit BucketScan.selected;rw [hf];rfl
      have hr:rem=quota:=by simp [rem,hhit]
      have hH:hits=xs.filter (fun x=>ok x&&decide (score x=threshold)):=by
        unfold hits
        rw [List.filter_cons]
        simp only [hf,Bool.false_eq_true,ite_false]
      rw [hhit,pick,hh.1,hh.2,hH,hr]
      exact ⟨rfl,rfl⟩

theorem pick_subset {α:Type} (xs:List α) (bs:List Bool):∀a∈pick xs bs,a∈xs:=by
  induction xs generalizing bs with
  | nil=>simp [pick]
  | cons x xs ih=>
    cases bs with
    | nil=>simp [pick]
    | cons b bs=>
      cases b with
      | false=>intro a ha;exact List.mem_cons_of_mem x (ih bs a ha)
      | true=>
        intro a ha
        rw [pick,List.mem_cons] at ha
        exact ha.elim (fun h=>h ▸ List.mem_cons_self) (fun h=>List.mem_cons_of_mem x (ih bs a h))

theorem pick_mask {R:ℕ} (mask:List Bool) (hm:mask.length=R) (i:Fin R):
    i∈pick (List.ofFn fun x:Fin R=>x) mask ↔ mask[i.val]?.getD false=true:=by
  have aux {α:Type} (xs:List α) (bits:List Bool) (hn:xs.Nodup) (hl:xs.length=bits.length) (j:ℕ)
      (hj:j<xs.length):
      xs[j]∈pick xs bits↔bits[j]?.getD false=true:=by
    induction xs generalizing j bits with
    | nil=>simp at hj
    | cons x xs ih=>
      cases bits with
      | nil=>simp at hl
      | cons b bs=>
        have ht:xs.length=bs.length:=by simpa using hl
        have hnd:=List.nodup_cons.mp hn
        cases j with
        | zero=>
          have hnot:x∉pick xs bs:=by
            exact fun h=>hnd.1 (pick_subset xs bs x h)
          cases b <;> simp [pick,hnot]
        | succ j=>
          have hj':j<xs.length:=by simpa using hj
          have hne:xs[j]≠x:=fun he=>hnd.1 (he ▸ List.getElem_mem hj')
          cases b <;> simp [pick,hne,ih bs hnd.2 ht j hj']
  simpa using aux (List.ofFn fun x:Fin R=>x) mask (List.nodup_ofFn.mpr fun _ _ h=>h) (by simp [hm]) i.val (by simp)

theorem pick_zip_union {α:Type} [DecidableEq α] (xs:List α) (a b:List Bool)
    (ha:a.length=xs.length) (hb:b.length=xs.length):
    (pick xs (List.zipWith (·||·) a b)).toFinset=(pick xs a).toFinset∪(pick xs b).toFinset:=by
  induction xs generalizing a b with
  | nil=>simp [pick]
  | cons x xs ih=>
    cases a with
    | nil=>simp at ha
    | cons aa as=>cases b with
      | nil=>simp at hb
      | cons bb bs=>
        have h:=ih as bs (by simpa using ha) (by simpa using hb)
        cases aa <;> cases bb <;> simp [pick,h]

theorem pass_pick {α:Type} [DecidableEq α] (xs:List α) (score:α→ℕ) (ok:α→Bool)
    (t quota:ℕ) (mask:List Bool) (hm:mask.length=xs.length):
    let z:=pass t (xs.map score) (xs.map ok) quota mask
    let hits:=xs.filter (fun x=>ok x&&decide (score x=t))
    z.1=quota-hits.length ∧
      (pick xs z.2.reverse).toFinset=(pick xs mask.reverse).toFinset∪(hits.take quota).toFinset:=by
  intro z hits
  let b:=BucketScan.scan t (xs.map score) (xs.map ok) quota []
  have hh:=bucket_pick xs score ok t quota
  have hb:b.2.length=xs.length:=by
    simpa [b] using BucketScan.scan_length t (xs.map score) (xs.map ok) [] quota (by simp)
  have hrev:(List.zipWith (·||·) mask b.2).reverse=List.zipWith (·||·) mask.reverse b.2.reverse:=
    List.reverse_zipWith (hm.trans hb.symm)
  change b.1=quota-hits.length ∧ (pick xs (List.zipWith (·||·) mask b.2).reverse).toFinset=_
  refine ⟨hh.2,?_⟩
  rw [hrev,pick_zip_union xs _ _ (by simpa using hm) (by simpa using hb)]
  rw [hh.1]

def orderedHits {α:Type} (xs:List α) (score:α→ℕ) (ok:α→Bool):ℕ→List α
  | 0=>xs.filter (fun x=>ok x&&decide (score x=0))
  | t+1=>xs.filter (fun x=>ok x&&decide (score x=t+1))++orderedHits xs score ok t

theorem descend_pick {α:Type} [DecidableEq α] (xs:List α) (score:α→ℕ) (ok:α→Bool)
    (t quota:ℕ) (mask:List Bool) (hm:mask.length=xs.length):
    let z:=descend (xs.map score) (xs.map ok) t quota mask
    let hits:=orderedHits xs score ok t
    z.1=quota-hits.length ∧
      (pick xs z.2.reverse).toFinset=(pick xs mask.reverse).toFinset∪(hits.take quota).toFinset:=by
  induction t generalizing quota mask with
  | zero=>exact pass_pick xs score ok 0 quota mask hm
  | succ t ih=>
    intro z hits
    let p:=pass (t+1) (xs.map score) (xs.map ok) quota mask
    let h:=xs.filter (fun x=>ok x&&decide (score x=t+1))
    have hp:=pass_pick xs score ok (t+1) quota mask hm
    have hl:p.2.length=xs.length:=by
      simpa [p] using pass_length (t+1) (xs.map score) (xs.map ok) mask quota (by simp) (by simpa using hm)
    have hh:=ih p.1 p.2 hl
    change (descend (xs.map score) (xs.map ok) t p.1 p.2).1=quota-(h++orderedHits xs score ok t).length ∧
      (pick xs (descend (xs.map score) (xs.map ok) t p.1 p.2).2.reverse).toFinset=
        (pick xs mask.reverse).toFinset∪((h++orderedHits xs score ok t).take quota).toFinset
    rw [hh.1,hh.2,hp.1,hp.2,List.length_append,List.take_append,List.toFinset_append]
    exact ⟨by dsimp [h];omega,Finset.union_assoc _ _ _⟩

theorem orderedHits_source {R:ℕ} (score:Fin R→ℕ) (p:Fin R) (t:ℕ):
    orderedHits (List.ofFn fun x:Fin R=>x) score (fun x=>decide (x≠p)) t=
      PivotBucketOrder.buckets score (PivotBucketOrder.eligible p) t:=by
  have H(q:ℕ):(List.ofFn fun x:Fin R=>x).filter (fun x=>decide (x≠p)&&decide (score x=q))=
    PivotBucketOrder.bucket score q (PivotBucketOrder.eligible p):=by
    simp [PivotBucketOrder.bucket,PivotBucketOrder.eligible,List.filter_filter,Bool.and_comm]
  induction t with
  | zero=>exact H 0
  | succ t ih=>rw [orderedHits,PivotBucketOrder.buckets,H,ih]

theorem source_topRows {R:ℕ} (score:Fin R→ℕ) (p:Fin R) (N quota:ℕ) (hN:∀x,score x≤N):
    let xs:=List.ofFn fun x:Fin R=>x
    let z:=descend (xs.map score) (xs.map (fun x=>decide (x≠p))) N quota (List.replicate R false)
    (pick xs z.2.reverse).toFinset=((rowOrder score p).take quota).toFinset:=by
  intro xs z
  have h:=descend_pick xs score (fun x=>decide (x≠p)) N quota (List.replicate R false) (by simp [xs])
  have hzero:pick xs (List.replicate R false).reverse=[]:=by
    rw [List.reverse_replicate]
    have H:∀(l:List (Fin R)) n,pick l (List.replicate n false)=[]:=by
      intro l n
      induction l generalizing n with
      | nil=>rfl
      | cons x l ih=>cases n with
        | zero=>rfl
        | succ n=>rw [List.replicate_succ,pick,ih]
    exact H xs R
  rw [h.2,hzero]
  simp only [List.toFinset_nil,Finset.empty_union]
  rw [orderedHits_source,PivotBucketOrder.source_bucket_order score p N hN]


theorem descend_length (scores:List ℕ) (eligible mask:List Bool) (t quota:ℕ)
    (he:eligible.length=scores.length) (hm:mask.length=scores.length):
    (descend scores eligible t quota mask).2.length=scores.length:=by
  induction t generalizing quota mask with
  | zero=>exact pass_length _ _ _ _ _ he.symm hm
  | succ t ih=>
    exact ih _ _ (pass_length _ _ _ _ _ he.symm hm)

theorem encoded_source_topRows {R:ℕ} (score:Fin R→ℕ) (p:Fin R) (N quota:ℕ) (hN:∀x,score x≤N):
    let scores:=List.ofFn score
    let eligible:=List.ofFn fun x:Fin R=>decide (x≠p)
    let z:=descend scores eligible N quota (List.replicate R false)
    ∃n≤(N+1)*passClock scores N N+1,∃side,Ticks (TM2.step machine) n
      (cfg (some (.copy false false (.read false))) none (scoreWire scores) eligible [] [] [] quota N false (List.replicate R false))
      (cfg none none (scoreWire scores) eligible [] [] [] z.1 0 side z.2) ∧
      ∀i:Fin R,z.2.reverse[i.val]?.getD false=true↔i∈topRows score p quota:=by
  intro scores eligible z
  have hs:∀a∈scores,a≤N:=by
    intro a ha
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
    exact hN i
  obtain ⟨n,hn,side,h⟩:=encoded_loop scores eligible (List.replicate R false) quota N N (by simp [scores,eligible]) (by simp [scores]) hs
  refine ⟨n,hn,side,h,fun i=>?_⟩
  have hlen:z.2.reverse.length=R:=by
    rw [List.length_reverse,descend_length scores eligible _ _ _ (by simp [scores,eligible]) (by simp [scores])]
    simp [scores]
  have ht:=source_topRows score p N quota hN
  have hscore:(List.ofFn fun x:Fin R=>x).map score=scores:=by simp [scores,List.map_ofFn,Function.comp_def]
  have helig:(List.ofFn fun x:Fin R=>x).map (fun x=>decide (x≠p))=eligible:=by simp [eligible,List.map_ofFn,Function.comp_def]
  change (pick (List.ofFn fun x:Fin R=>x) (descend ((List.ofFn fun x:Fin R=>x).map score)
    ((List.ofFn fun x:Fin R=>x).map (fun x=>decide (x≠p))) N quota (List.replicate R false)).2.reverse).toFinset=
      topRows score p quota at ht
  rw [hscore,helig] at ht
  rw [←ht, List.mem_toFinset]
  exact (pick_mask _ hlen i).symm

end SharpSparseBases.Algorithm.Binary.BucketLoop

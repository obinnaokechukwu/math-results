module
public import SharpSparseBases.AlgorithmMachinePivotIntersectionScan
public import SharpSparseBases.AlgorithmPivotCandidate
public import SharpSparseBases.AlgorithmMachineLocalGridLookup
import Mathlib.Tactic
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotIntersectionScan
open SharpSparseBases.Algorithm WeightedGreedy
open LocalGridMembership LocalGridLookup
open scoped BigOperators
variable {d R N:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
theorem count_eq_intersection {K:ℕ} (axis last:Fin K) (rad digit:Fin K→ℕ) (row:Bool→ℕ)
    (data:List Bool) (F:Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z) (p x:Fin R)
    (h:∀k (hk:k<N) b,PivotCellPair.valueAt axis rad (advanceDigits last digit k) row data b=
      decide (((if b then x else p),z,⟨k,hk⟩)∈F)):
    scanCount axis last rad row data N digit=pivotIntersection F z p x:=by
  rw [scanCount_eq_sum]
  let f:Fin N→ℕ:=fun y=>(decide ((p,z,y)∈F)&&decide ((x,z,y)∈F)).toNat
  have he:(List.range N).map (fun k=>pairBit axis rad (advanceDigits last digit k) row data)=List.ofFn f:=by
    apply List.ext_getElem
    · simp
    · intro k h1 h2
      have hk:k<N:=by simpa using h2
      rw [List.getElem_map,List.getElem_range,List.getElem_ofFn]
      simp [pairBit,h k hk false,h k hk true,f]
  rw [he,List.sum_ofFn]
  unfold pivotIntersection rawPivotColumns
  have hset:(Finset.univ.filter fun y=>(p,z,y)∈F)∩(Finset.univ.filter fun y=>(x,z,y)∈F)=
      Finset.univ.filter (fun y=>(p,z,y)∈F ∧ (x,z,y)∈F):=by ext y;simp
  rw [hset,Finset.card_filter]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hp:(p,z,y)∈F <;> by_cases hx:(x,z,y)∈F <;> simp [f,hp,hx]

def baseDigits (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z):Fin (d+2)→ℕ:=
  Fin.cases 0 (Fin.snoc (fun i=>(rz i (z i)).val) 0)

omit [∀i,DecidableEq (Z i)] in
theorem query_key (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z) (p x:Fin R)
    (k:ℕ) (hk:k<N) (side:Bool):
    List.ofFn (PivotCellPair.queryDigits (0:Fin (d+2))
      (advanceDigits (Fin.last (d+1)) (baseDigits b rz z) k)
      (fun side=>if side then x.val else p.val) side)=
    key (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) ((if side then x else p),z,⟨k,hk⟩):=by
  rw [List.ofFn_succ]
  simp only [key,Equiv.refl_apply]
  congr 1
  · cases side <;> simp [PivotCellPair.queryDigits,Function.update]
  · have H:(fun i:Fin (d+1)=>PivotCellPair.queryDigits (0:Fin (d+2))
        (advanceDigits (Fin.last (d+1)) (baseDigits b rz z) k)
        (fun side=>if side then x.val else p.val) side i.succ)=
      Fin.snoc (fun i=>(rz i (z i)).val) k:=by
      funext i
      refine Fin.lastCases ?_ (fun j=>?_) i
      · simp [PivotCellPair.queryDigits,advanceDigits,baseDigits,Function.update,←Fin.succ_last]
      · have hn:j.castSucc.succ≠Fin.last (d+1):=by intro h;have he:=congrArg Fin.val h;simp at he;omega
        simp [PivotCellPair.queryDigits,advanceDigits,baseDigits,Function.update,hn]
    rw [H,List.ofFn_succ']
    simp [List.concat_eq_append]

theorem exact_source_cell (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (F:Finset (GridCell (Fin R) (Fin N) Z))
    (z:GridTuple Z) (p x:Fin R) (k:ℕ) (hk:k<N) (side:Bool):
    let rad:=LocalGridLookup.rad d R N b
    let data:=LocalDense.table (predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F) (dims d R N b)
    data[LocalDense.address (List.ofFn rad) (List.ofFn (PivotCellPair.queryDigits (0:Fin (d+2))
      (advanceDigits (Fin.last (d+1)) (baseDigits b rz z) k) (fun side=>if side then x.val else p.val) side))]?=
      some (decide (((if side then x else p),z,⟨k,hk⟩)∈F)):=by
  intro rad data
  rw [query_key b rz z p x k hk side]
  rw [show List.ofFn rad=dims d R N b from LocalGridLookup.rad_list d R N b]
  rw [LocalDense.table_at _ _ _ (key_valid _ rz _ _),predicate_exact]


omit [∀i,DecidableEq (Z i)] in
theorem base_last (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z):
    baseDigits b rz z (Fin.last (d+1))=0:=by simp [baseDigits,←Fin.succ_last]

omit [∀i,DecidableEq (Z i)] in
theorem base_le (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i)) (z:GridTuple Z) (U:ℕ) (hU:∀i,b i≤U)
    (j:Fin (d+2)):baseDigits b rz z j≤U:=by
  refine Fin.cases ?_ (fun i=>?_) j
  · simp [baseDigits]
  · refine Fin.lastCases ?_ (fun k=>?_) i
    · change baseDigits b rz z (Fin.last (d+1))≤U;rw [base_last];omega
    · have h:((rz k) (z k)).val<b k:=((rz k) (z k)).isLt
      simpa [baseDigits] using h.le.trans (hU k)

theorem encoded_source_intersection (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z) (p x:Fin R) (U:ℕ)
    (hR:R≤U) (hN:N≤U) (hb:∀j,b j≤U):
    let rad:=LocalGridLookup.rad d R N b
    let digit:=baseDigits b rz z
    let data:=LocalDense.table (predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F) (dims d R N b)
    let axis:Fin (d+2):=0
    let last:=Fin.last (d+1)
    let row:=fun side:Bool=>if side then x.val else p.val
    let W:=pairClockBound (d+2) U data.length
    let i:Fin (d+2):=⟨0,by omega⟩
    ∃t≤N*(2*W+5)+2,ConditionalTM2.Ticks (Turing.TM2.step (machine axis last i)) t
      (cfg axis (some .next) none rad digit row data N 0)
      (cfg axis none none rad (advanceDigits last digit N) row data 0 (pivotIntersection F z p x)):=by
  intro rad digit data axis last row W i
  have hne:last≠axis:=by intro h;have he:=congrArg Fin.val h; simp [last,axis] at he
  have hlook (k:ℕ) (hk:k<N) (side:Bool):data[LocalDense.address (List.ofFn rad)
    (List.ofFn (PivotCellPair.queryDigits axis (advanceDigits last digit k) row side))]?=
      some (decide (((if side then x else p),z,⟨k,hk⟩)∈F)):=exact_source_cell b rz F z p x k hk side
  have hRads:∀j,rad j≤U:=by
    intro j
    have h:rad j∈List.ofFn rad:=List.mem_ofFn.mpr ⟨j,rfl⟩
    rw [show List.ofFn rad=dims d R N b from rad_list d R N b] at h
    simp [dims] at h
    rcases h with h|h|h
    · simpa [h] using hR
    · obtain ⟨j,hj⟩:=h
      rw [←hj];exact hb j
    · simpa [h] using hN
  have hDigs (k:ℕ) (hk:k<N) (j:Fin (d+2)):advanceDigits last digit k j≤U:=by
    have hbase:=base_le b rz z U hb j
    have hz:digit last=0:=base_last b rz z
    by_cases he:j=last
    · simp [advanceDigits,Function.update,he,hz];omega
    · simpa [advanceDigits,Function.update,he] using hbase
  have hRows:∀side,row side≤U:=by intro side;cases side <;> simp [row] <;> omega
  have hQ:∀k<N,∀side,data[LocalDense.address (List.ofFn rad)
      (List.ofFn (PivotCellPair.queryDigits axis (advanceDigits last digit k) row side))]?.isSome:=by
    intro k hk side;rw [hlook k hk side];rfl
  have hW:∀k<N,∀side,PivotCellPair.lookupClock axis i rad (advanceDigits last digit k) row side≤W:=by
    intro k hk side;exact lookupClock_bound axis (by omega) rad _ row data side U hRads (hDigs k hk) (hRows side) (hQ k hk side)
  obtain ⟨t,ht,h⟩:=encoded_scan axis last hne (by omega) rad digit row data N W hQ hW
  have hscore:=count_eq_intersection axis last rad digit row data F z p x (fun k hk side=>by unfold PivotCellPair.valueAt;rw [hlook k hk side];rfl)
  rw [hscore] at h
  exact ⟨t,ht,h⟩

end SharpSparseBases.Algorithm.Binary.PivotIntersectionScan

module
public import SharpSparseBases.AlgorithmMachineCellMaskRecount

/-! Exact source raw original incidence evaluation for a single actual
cell. Canonical labels are unique and cover all alphabets. Singleton
box membership is exactly equality of the original row, intermediate
tuple and last column; hence each physically computed raw mark bit
is precisely membership of the cell in E_c. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.CellMaskRecount
open Turing ConditionalTM2
open SharpSparseBases.Algorithm
open WeightedGreedy
variable {d R N C : ℕ} {Z : Fin d→Type} [∀ i,DecidableEq (Z i)] [∀ i,Fintype (Z i)]
def singleBox (c : GridCell (Fin R) (Fin N) Z) : GridBox R N Z:=
  ⟨{c.1},fun i=>{c.2.1 i},{c.2.2}⟩
omit [∀ i,Fintype (Z i)] in
theorem label_single (c : GridCell (Fin R) (Fin N) Z) (q : Recount.Label R N Z) :
    Recount.labelHit (singleBox c) q=true ↔ q∈Recount.labels c := by
  cases q with
  | inl x=>simp [singleBox,Recount.labelHit,Recount.labels]
  | inr q=>cases q with
    | inr y=>simp [singleBox,Recount.labelHit,Recount.labels]
    | inl q=>
      rcases q with ⟨i,z⟩
      simp only [Recount.labelHit,singleBox,Finset.mem_singleton,decide_eq_true_eq,Recount.labels,List.mem_cons,List.mem_append,List.mem_ofFn,Sum.inr.injEq,reduceCtorEq,List.not_mem_nil,false_or,or_false,Sum.inl.injEq]
      constructor
      · intro h;exact ⟨i,by rw [h]⟩
      · rintro ⟨j,h⟩
        cases h
        rfl

omit [∀ i,Fintype (Z i)] in

theorem source_cell_valid (order : List (Recount.Label R N Z)) (ho : ∀ q,q∈order)
    (c : GridCell (Fin R) (Fin N) Z) : ∀ i∈Recount.sourceCell order c,i<order.length := by
  intro i hi;obtain ⟨q,_,rfl⟩:=List.mem_map.mp hi
  exact List.idxOf_lt_length_iff.mpr (ho q)

omit [∀ i,Fintype (Z i)] in
theorem raw_mask_exact (order : List (Recount.Label R N Z)) (ho : ∀ q,q∈order) (hd : order.Nodup)
    (c : GridCell (Fin R) (Fin N) Z) :
    CellMaskSet.setAll (List.replicate order.length false) (Recount.sourceCell order c)=
      Recount.sourceRow order (singleBox c) := by
  let raw:=CellMaskSet.setAll (List.replicate order.length false) (Recount.sourceCell order c)
  let target:=Recount.sourceRow order (singleBox c)
  have hl:raw.length=order.length:=by unfold raw;rw [CellMaskSet.setAll_length,List.length_replicate]
  have ht:target.length=order.length:=by simp [target,Recount.sourceRow]
  change raw=target
  apply List.ext_getElem (hl.trans ht.symm)
  intro j h₁ h₂
  have hj:j<order.length:=by rwa [←hl]
  let q:=order[j]'hj
  have hq:q∈order:=List.getElem_mem hj
  have hidx:order.idxOf q=j:=hd.idxOf_getElem j hj
  have hRaw:raw[j]?.getD false=decide (j∈Recount.sourceCell order c):=
    CellMaskSet.singleton_mask _ _ (source_cell_valid order ho c) j
  have hTarget:target[j]?.getD false=Recount.labelHit (singleBox c) q := by
    rw [←hidx];exact Recount.source_index order (singleBox c) q hq
  have hm : j∈Recount.sourceCell order c ↔ q∈Recount.labels c := by
    constructor
    · intro h
      obtain ⟨a,ha,he⟩:=List.mem_map.mp h
      have ea:=List.getElem?_idxOf (ho a)
      rw [he,List.getElem?_eq_getElem hj] at ea
      have hh := Option.some.inj ea
      have heq : q=a:=hh
      exact heq.symm ▸ ha
    · intro h
      exact List.mem_map.mpr ⟨q,h,hidx⟩
  have hbool : decide (j∈Recount.sourceCell order c)=Recount.labelHit (singleBox c) q := by
    have he:=label_single c q
    cases hb:Recount.labelHit (singleBox c) q
    · have hnot : ¬j∈Recount.sourceCell order c := by intro h;have h':=he.mpr (hm.mp h);rw [hb] at h';simp at h'
      simp [hnot]
    · have hyes : j∈Recount.sourceCell order c:=hm.mpr (he.mp hb)
      simp [hyes]
  rw [hbool] at hRaw
  rw [List.getElem?_eq_getElem h₁,Option.getD_some] at hRaw
  rw [List.getElem?_eq_getElem h₂,Option.getD_some] at hTarget
  exact hRaw.trans hTarget.symm

omit [∀ i,DecidableEq (Z i)] [∀ i,Fintype (Z i)] in
theorem single_covers (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (c : GridCell (Fin R) (Fin N) Z) (m : Fin C) :
    boxCovers E (singleBox c) m ↔ c∈E m := by
  constructor
  · rintro ⟨x,hx,z,hz,y,hy,hm⟩
    have hx':x=c.1:=Finset.mem_singleton.mp hx
    have hy':y=c.2.2:=Finset.mem_singleton.mp hy
    have hz':z=c.2.1:=funext fun i=>Finset.mem_singleton.mp (hz i)
    simpa [hx',hy',hz'] using hm
  · intro h;exact ⟨c.1,by simp [singleBox],c.2.1,by simp [singleBox],c.2.2,by simp [singleBox],h⟩

theorem actualMarkBits (order : List (Recount.Label R N Z)) (ho : ∀ q,q∈order) (hd : order.Nodup)
    (c : GridCell (Fin R) (Fin N) Z) (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence : Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc : ∀ m x,x∈incidence m↔x∈E m) :
    (output order.length (Recount.sourceCell order c) (Recount.sourceRequests order incidence)).stk (.read .marks)=
      List.ofFn (fun m=>decide (c∈E m)) := by
  change (Recount.sourceRequests order incidence).map
    (Recount.requestHit (CellMaskSet.setAll (List.replicate order.length false) (Recount.sourceCell order c)))=_
  rw [raw_mask_exact order ho hd c,Recount.sourceRequests,List.map_ofFn]
  congr 1
  funext m
  have h:Recount.requestHit (Recount.sourceRow order (singleBox c)) ((incidence m).map (Recount.sourceCell order))=true ↔ c∈E m:=
    (Recount.sourceRequest_hit order ho (singleBox c) E incidence hinc m).trans (single_covers E c m)
  cases he:Recount.requestHit (Recount.sourceRow order (singleBox c)) ((incidence m).map (Recount.sourceCell order)) <;>
    simp_all

theorem encoded_source_cell (order : List (Recount.Label R N Z)) (ho : ∀ q,q∈order) (hd : order.Nodup)
    (c : GridCell (Fin R) (Fin N) Z) (E : Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence : Fin C→List (GridCell (Fin R) (Fin N) Z)) (hinc : ∀ m x,x∈incidence m↔x∈E m) :
    let rs:=Recount.sourceRequests order incidence
    let cell:=Recount.sourceCell order c
    Ticks (TM2.step machine) (2*order.length+3+(CellMaskSet.price cell+2)+(2*(Recount.recountWire rs).length+3)+Recount.clock rs+1)
      (input order.length cell rs) (output order.length cell rs) ∧
      (output order.length cell rs).stk (.read .marks)=List.ofFn (fun m=>decide (c∈E m)) := by
  dsimp
  refine ⟨encoded _ _ _ (source_cell_valid order ho c) ?_,actualMarkBits order ho hd c E incidence hinc⟩
  intro q hq a ha i hi
  exact (by simpa [Recount.sourceRow] using
    Recount.sourceRequest_valid order ho (singleBox c) incidence q hq a ha i hi)

end SharpSparseBases.Algorithm.Binary.CellMaskRecount

module
public import SharpSparseBases.AlgorithmMachineRecount
public import SharpSparseBases.AlgorithmMachineBitmap
public import SharpSparseBases.AlgorithmWeightedCandidate
import Mathlib.Tactic

/-! Exact actual source incidence mask: a cell is tested on all of its
coordinate addresses, and each supplied request on its actual cells. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.Recount
open Turing Turing.TM2to1
open ConditionalTM2 (Ticks)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

variable {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)]

abbrev Label (R N:ℕ) (Z:Fin d→Type) := Sum (Fin R) (Sum (Sigma Z) (Fin N))

def labelHit (box:GridBox R N Z):Label R N Z→Bool
  | .inl x=>decide (x∈box.rows)
  | .inr (.inl ⟨i,z⟩)=>decide (z∈box.middle i)
  | .inr (.inr y)=>decide (y∈box.last)

def labels (c:GridCell (Fin R) (Fin N) Z):List (Label R N Z) :=
  .inl c.1::(List.ofFn fun i:Fin d=>.inr (.inl ⟨i,c.2.1 i⟩))++[.inr (.inr c.2.2)]

def sourceCell (order:List (Label R N Z)) (c:GridCell (Fin R) (Fin N) Z):Cell :=
  (labels c).map fun q=>order.idxOf q

def sourceRow (order:List (Label R N Z)) (box:GridBox R N Z):List Bool :=
  order.map (labelHit box)

theorem source_index (order:List (Label R N Z)) (box:GridBox R N Z)
    (q:Label R N Z) (hq:q∈order) :
    (sourceRow order box)[order.idxOf q]?.getD false=labelHit box q := by
  simp [sourceRow,List.getElem?_map,List.getElem?_idxOf hq]

theorem sourceCell_hit (order:List (Label R N Z)) (ho:∀q,q∈order)
    (box:GridBox R N Z) (c:GridCell (Fin R) (Fin N) Z) :
    cellHit (sourceRow order box) (sourceCell order c)=true ↔
    c.1∈box.rows ∧ (∀ i,c.2.1 i∈box.middle i) ∧ c.2.2∈box.last := by
  rw [cellHit,List.all_eq_true]
  simp only [sourceCell,List.mem_map]
  constructor
  · intro h
    have hl:∀q∈labels c,labelHit box q=true:=by
      intro q hq
      rw [←source_index order box q (ho q)]
      exact h _ ⟨q,hq,rfl⟩
    refine ⟨?_,?_,?_⟩
    · have e:=hl (.inl c.1) (by simp [labels])
      simpa [labelHit] using e
    · intro i
      have e:=hl (.inr (.inl ⟨i,c.2.1 i⟩)) (by simp [labels,List.mem_ofFn])
      simpa [labelHit] using e
    · have e:=hl (.inr (.inr c.2.2)) (by simp [labels])
      simpa [labelHit] using e
  · rintro ⟨hx,hz,hy⟩ i ⟨q,hq,rfl⟩
    rw [source_index order box q (ho q)]
    simp only [labels,List.mem_cons,List.mem_append,List.mem_ofFn] at hq
    rcases hq with (rfl | ⟨j,rfl⟩) | (rfl | hnil)
    · simp [labelHit,hx]
    · simp [labelHit,hz]
    · simp [labelHit,hy]
    · simp at hnil

def sourceRequests (order:List (Label R N Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)):List Request :=
  List.ofFn fun c=>(incidence c).map (sourceCell order)

theorem sourceRequest_hit [∀ i,Fintype (Z i)]
    (order:List (Label R N Z)) (ho:∀q,q∈order)
    (box:GridBox R N Z)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c) (c:Fin C) :
    requestHit (sourceRow order box) ((incidence c).map (sourceCell order))=true ↔ boxCovers E box c := by
  rw [requestHit,List.any_eq_true]
  constructor
  · rintro ⟨cell,hmem,hhit⟩
    obtain ⟨⟨x,z,y⟩,hx,rfl⟩:=List.mem_map.mp hmem
    obtain ⟨hr,hm,hl⟩:=(sourceCell_hit order ho box (x,z,y)).mp hhit
    exact ⟨x,hr,z,hm,y,hl,(hinc c _).mp hx⟩
  · rintro ⟨x,hx,z,hz,y,hy,hcell⟩
    exact ⟨sourceCell order (x,z,y),List.mem_map.mpr ⟨_,(hinc c _).mpr hcell,rfl⟩,
      (sourceCell_hit order ho box (x,z,y)).mpr ⟨hx,hz,hy⟩⟩

theorem sourceRequest_valid (order:List (Label R N Z)) (ho:∀q,q∈order)
    (box:GridBox R N Z) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z)) :
    ∀ q∈sourceRequests order incidence,∀ c∈q,∀ i∈c,i<(sourceRow order box).length := by
  intro q hq c hc i hi
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hq
  obtain ⟨x,_,rfl⟩:=List.mem_map.mp hc
  obtain ⟨a,_,rfl⟩:=List.mem_map.mp hi
  simpa [sourceRow] using (List.idxOf_lt_length_iff.mpr (ho a))

noncomputable def actualMarks [∀ i,Fintype (Z i)]
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (box:GridBox R N Z):Finset (Fin C) := by
  classical
  exact Finset.univ.filter (boxCovers E box)

theorem sourceMarks [∀ i,Fintype (Z i)]
    (order:List (Label R N Z)) (ho:∀q,q∈order)
    (box:GridBox R N Z)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c) :
    (sourceRequests order incidence).map (requestHit (sourceRow order box))=Bitmap.mask (actualMarks E box) := by
  classical
  rw [sourceRequests,List.map_ofFn]
  unfold Bitmap.mask
  congr 1
  funext c
  have h:=sourceRequest_hit order ho box E incidence hinc c
  cases e:requestHit (sourceRow order box) ((incidence c).map (sourceCell order)) <;> simp_all [actualMarks]

theorem encoded_source_recount_one_tape [∀ i,Fintype (Z i)]
    (order:List (Label R N Z)) (ho:∀q,q∈order)
    (box:GridBox R N Z)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z))
    (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c) :
    let row:=sourceRow order box
    let requests:=sourceRequests order incidence
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock (inputSize row requests),
      TrCfg (clean none none row [] [] (Bitmap.mask (actualMarks E box))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (inputSize row requests) (input row requests)) z := by
  intro row requests
  obtain ⟨z,t,ht,hrel,hrun⟩:=encoded_recount_one_tape row requests
    (sourceRequest_valid order ho box incidence)
  rw [show requests.map (requestHit row)=Bitmap.mask (actualMarks E box) from sourceMarks order ho box E incidence hinc] at hrel
  exact ⟨z,t,ht,hrel,hrun⟩


theorem sourceCell_length (order:List (Label R N Z)) (c:GridCell (Fin R) (Fin N) Z) :
    (sourceCell order c).length=d+2 := by simp [sourceCell,labels]

theorem cellWire_bound (c:Cell) (L:ℕ) (h:∀i∈c,i≤L) :
    (cellWire c).length≤c.length*(L+2)+1 := by
  induction c with
  | nil=>simp [cellWire]
  | cons i c ih=>
    have hi:=h i (by simp)
    have ht:=ih (fun j hj=>h j (by simp [hj]))
    simp [cellWire,addrWire,Nat.add_mul,List.length_append] at *
    omega

theorem sourceCellWire_bound (order:List (Label R N Z)) (ho:∀q,q∈order)
    (c:GridCell (Fin R) (Fin N) Z) :
    (cellWire (sourceCell order c)).length≤(d+2)*(order.length+2)+1 := by
  rw [←sourceCell_length order c]
  apply cellWire_bound
  intro i hi
  obtain ⟨q,_,rfl⟩:=List.mem_map.mp hi
  exact (List.idxOf_lt_length_iff.mpr (ho q)).le

theorem requestWire_bound (cs:Request) (L:ℕ) (h:∀c∈cs,(cellWire c).length≤L) :
    (requestWire cs).length≤cs.length*(L+1)+1 := by
  induction cs with
  | nil=>simp [requestWire]
  | cons c cs ih=>
    have hc:=h c (by simp)
    have ht:=ih (fun c hc=>h c (by simp [hc]))
    simp [requestWire,Nat.add_mul,List.length_append] at *
    omega

theorem recountWire_bound (cs:List Request) (L:ℕ) (h:∀c∈cs,(requestWire c).length≤L) :
    (recountWire cs).length≤cs.length*(L+1)+1 := by
  induction cs with
  | nil=>simp [recountWire]
  | cons c cs ih=>
    have hc:=h c (by simp)
    have ht:=ih (fun c hc=>h c (by simp [hc]))
    simp [recountWire,Nat.add_mul,List.length_append] at *
    omega

theorem sourceSize_bound (order:List (Label R N Z)) (ho:∀q,q∈order)
    (box:GridBox R N Z) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (M:ℕ) (hi:∀c,(incidence c).length≤M) :
    inputSize (sourceRow order box) (sourceRequests order incidence)≤
      order.length+C*(M*((d+2)*(order.length+2)+2)+2)+1 := by
  have h:=recountWire_bound (sourceRequests order incidence)
    (M*((d+2)*(order.length+2)+2)+1) (by
      intro q hq
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hq
      have h:=requestWire_bound ((incidence i).map (sourceCell order))
        ((d+2)*(order.length+2)+1) (by
          intro c hc
          obtain ⟨x,_,rfl⟩:=List.mem_map.mp hc
          exact sourceCellWire_bound order ho x)
      exact h.trans (by
        simp only [List.length_map]
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (hi i)) 1))
  simp [inputSize,sourceRow,sourceRequests,Nat.add_assoc] at *
  omega

end SharpSparseBases.Algorithm.Binary.Recount

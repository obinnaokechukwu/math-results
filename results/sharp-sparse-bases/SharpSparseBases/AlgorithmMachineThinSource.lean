module
public import SharpSparseBases.AlgorithmMachineThinScan
public import SharpSparseBases.AlgorithmOrderedThinning
public import SharpSparseBases.AlgorithmMachineRecountSource
import Mathlib.Data.List.OfFn
import Mathlib.Tactic

/-! Raw-address disagreement is exactly actual coordinate deletion.
No supplied line incidence or mask is used. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.ThinScan
open ThinPair (Difference mismatch bump addMismatch)

def diffCount : List ℕ→List ℕ→ℕ
  | x::xs,y::ys=> (if x=y then 0 else 1)+diffCount xs ys
  | _,_=>0

def diffNum : Difference→ℕ
  | .zero=>0 | .one=>1 | .many=>2

def cap (n:ℕ):Difference:=if n=0 then .zero else if n=1 then .one else .many

theorem cap_bump (d:Difference) (n:ℕ) :
    cap (diffNum (bump d)+n)=cap (diffNum d+1+n) := by
  have hcap (m:ℕ) (hm:2≤m):cap m=.many:=by simp [cap,show m≠0 by omega,show m≠1 by omega]
  cases d with
  | zero | one=>rfl
  | many=>rw [hcap _ (by simp [diffNum,bump]),hcap _ (by simp [diffNum];omega)]

theorem mismatch_count (d:Difference) (a b:List ℕ) (hlen:a.length=b.length):
    mismatch d a b=cap (diffNum d+diffCount a b) := by
  induction a generalizing b d with
  | nil=>cases b <;> simp at hlen
         cases d <;> rfl
  | cons a as ih=>
    cases b with
    | nil=>simp at hlen
    | cons b bs=>
      by_cases he:a=b
      · simpa [mismatch,addMismatch,diffCount,he] using ih d bs (by simpa using hlen)
      · have hh:=ih (bump d) bs (by simpa using hlen)
        simpa [mismatch,addMismatch,diffCount,he,Nat.add_assoc,cap_bump] using hh

theorem diffCount_ofFn {n:ℕ} (a b:Fin n→ℕ):
    diffCount (List.ofFn a) (List.ofFn b)=∑ i:Fin n,if a i=b i then 0 else 1 := by
  induction n with
  | zero=>simp [diffCount]
  | succ n ih=>
    rw [List.ofFn_succ,List.ofFn_succ,diffCount,Fin.sum_univ_succ,ih]

theorem acceptable_ofFn {n:ℕ} (a b:Fin n→ℕ):
    acceptable (List.ofFn a) (List.ofFn b)=true ↔
      (Finset.univ.filter (fun i=>a i≠b i)).card≠1 := by
  rw [acceptable,decide_eq_true_eq,mismatch_count .zero _ _ (by simp),diffNum,zero_add,diffCount_ofFn]
  have hh:(∑ i:Fin n,if a i=b i then 0 else 1)=(Finset.univ.filter (fun i=>a i≠b i)).card:=by
    rw [Finset.card_eq_sum_ones,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he:a i=b i <;> simp [he]
  rw [hh]
  unfold cap
  by_cases h:(Finset.univ.filter fun i=>a i≠b i).card=0
  · simp [h]
  · simp [h]

variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
abbrev GCell:=GridCell (Fin R) (Fin N) Z

def tagLabel : GridAxisValue (Fin R) (Fin N) Z→Recount.Label R N Z
  | .inl x=>.inl x
  | .inr (.inl y)=>.inr (.inr y)
  | .inr (.inr z)=>.inr (.inl z)

omit [∀i,DecidableEq (Z i)] in
theorem tagLabel_injective : Function.Injective (tagLabel (R:=R) (N:=N) (Z:=Z)) := by
  intro a b h
  rcases a with a|a|a <;> rcases b with b|b|b <;> simp [tagLabel] at h ⊢
  all_goals exact h

omit [∀i,DecidableEq (Z i)] in
theorem labels_eq (a:GCell (R:=R) (N:=N) (Z:=Z)) :
    Recount.labels a=List.ofFn (fun i=>tagLabel (gridCellTuple a i)) := by
  rw [List.ofFn_succ,List.ofFn_succ']
  simp [Recount.labels,tagLabel,List.concat_eq_append,gridCellTuple_last,gridCellTuple_middle]

def rawCoordinate (order:List (Recount.Label R N Z)) (a:GCell (R:=R) (N:=N) (Z:=Z)) :
    Fin (d+2)→ℕ:=fun i=>order.idxOf (tagLabel (gridCellTuple a i))

theorem sourceCell_ofFn (order:List (Recount.Label R N Z)) (a:GCell (R:=R) (N:=N) (Z:=Z)) :
    Recount.sourceCell order a=List.ofFn (rawCoordinate order a) := by
  simp [Recount.sourceCell,labels_eq,List.map_ofFn,rawCoordinate,Function.comp_def]

theorem coord_eq (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (a b:GCell (R:=R) (N:=N) (Z:=Z)) (i:Fin (d+2)) :
    rawCoordinate order a i=rawCoordinate order b i↔gridCellTuple a i=gridCellTuple b i := by
  constructor
  · intro he
    apply tagLabel_injective
    unfold rawCoordinate at he
    have ha:=List.getElem?_idxOf (ho (tagLabel (gridCellTuple a i)))
    have hb:=List.getElem?_idxOf (ho (tagLabel (gridCellTuple b i)))
    rw [he] at ha
    exact Option.some.inj (ha.symm.trans hb)
  · intro he; simp [rawCoordinate,he]

omit [∀i,DecidableEq (Z i)] in
theorem gridTuple_injective : Function.Injective (gridCellTuple (X:=Fin R) (Y:=Fin N) (Z:=Z)) := by
  intro a b h
  obtain ⟨x,z,y⟩:=a
  obtain ⟨x',z',y'⟩:=b
  have hx:=congrFun h 0
  have hy:=congrFun h (Fin.last (d+1))
  simp only [gridCellTuple_row,gridCellTuple_last,Sum.inl.injEq,Sum.inr.injEq] at hx hy
  have hz:z=z':=by
    funext i
    have hh:=congrFun h i.castSucc.succ
    simpa [gridCellTuple_middle] using hh
  simp [hx,hy,hz]

theorem bad_pair_iff (a b:GCell (R:=R) (N:=N) (Z:=Z)):
    (Finset.univ.filter fun i:Fin (d+2)=>gridCellTuple a i≠gridCellTuple b i).card=1 ↔
      a≠b ∧ ∃ i,gridDelete i a=gridDelete i b := by
  classical
  constructor
  · intro h
    obtain ⟨i,hi⟩:=Finset.card_eq_one.mp h
    have hne:gridCellTuple a i≠gridCellTuple b i:=by
      have hm:i∈(Finset.univ.filter fun i:Fin (d+2)=>gridCellTuple a i≠gridCellTuple b i):=by rw [hi];simp
      exact (Finset.mem_filter.mp hm).2
    refine ⟨fun he=>hne (congrArg (fun x=>gridCellTuple x i) he),i,?_⟩
    funext j
    by_contra hj
    have hm:j.val∈(Finset.univ.filter fun i:Fin (d+2)=>gridCellTuple a i≠gridCellTuple b i):=Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩
    rw [hi] at hm
    exact j.property (Finset.mem_singleton.mp hm)
  · rintro ⟨hne,i,he⟩
    have hdi:gridCellTuple a i≠gridCellTuple b i:=by
      intro h
      apply hne
      apply gridTuple_injective
      funext j
      by_cases hj:j=i
      · simpa [hj] using h
      · exact congrFun he ⟨j,hj⟩
    apply Finset.card_eq_one.mpr
    refine ⟨i,?_⟩
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · intro hj
      by_contra hn
      exact hj (congrFun he ⟨j,hn⟩)
    · rintro rfl;exact hdi

theorem acceptable_cell (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (a b:GCell (R:=R) (N:=N) (Z:=Z)) :
    acceptable (Recount.sourceCell order a) (Recount.sourceCell order b)=true ↔
      ∀ i,gridDelete i a=gridDelete i b→a=b := by
  rw [sourceCell_ofFn,sourceCell_ofFn,acceptable_ofFn]
  have he:(Finset.univ.filter fun i:Fin (d+2)=>rawCoordinate order a i≠rawCoordinate order b i)=
      Finset.univ.filter fun i=>gridCellTuple a i≠gridCellTuple b i := by
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,ne_eq,coord_eq order ho]
  rw [he,ne_eq,bad_pair_iff]
  push Not
  tauto


theorem insert_pack_iff (a:GCell (R:=R) (N:=N) (Z:=Z))
    (kept:List (GCell (R:=R) (N:=N) (Z:=Z)))
    (hp:LinePacking (fun i=>gridDelete i) kept.toFinset) :
    LinePacking (fun i=>gridDelete i) (insert a kept.toFinset) ↔
      ∀ b∈kept,∀ i,gridDelete i a=gridDelete i b→a=b := by
  constructor
  · intro h b hb i he
    exact h i (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (List.mem_toFinset.mpr hb)) he
  · intro h i x hx y hy he
    have hx':x=a ∨ x∈kept.toFinset:=Finset.mem_insert.mp hx
    have hy':y=a ∨ y∈kept.toFinset:=Finset.mem_insert.mp hy
    rcases hx' with hxa|hxk
    · subst x
      rcases hy' with hya|hyk
      · exact hya.symm
      · exact h y (List.mem_toFinset.mp hyk) i he
    · rcases hy' with hya|hyk
      · subst y
        exact (h x (List.mem_toFinset.mp hxk) i he.symm).symm
      · exact hp i hxk hyk he

theorem all_accept_iff (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (a:GCell (R:=R) (N:=N) (Z:=Z)) (kept:List (GCell (R:=R) (N:=N) (Z:=Z)))
    (hp:LinePacking (fun i=>gridDelete i) kept.toFinset):
    (kept.map (Recount.sourceCell order)).all (acceptable (Recount.sourceCell order a)) =
      Algorithm.packingTest (fun i=>gridDelete i) (a::kept) := by
  apply Bool.eq_iff_iff.mpr
  rw [Algorithm.packingTest_correct,List.toFinset_cons,insert_pack_iff a kept hp,List.all_eq_true]
  simp only [List.mem_map]
  constructor
  · intro h b hb
    exact (acceptable_cell order ho a b).mp (h _ ⟨b,hb,rfl⟩)
  · rintro h _ ⟨b,hb,rfl⟩
    exact (acceptable_cell order ho a b).mpr (h b hb)

theorem rawThin_source (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (xs kept:List (GCell (R:=R) (N:=N) (Z:=Z)))
    (hp:LinePacking (fun i=>gridDelete i) kept.toFinset):
    rawThin (xs.map (Recount.sourceCell order)) (kept.map (Recount.sourceCell order)) =
      (Algorithm.greedyPackList (fun i=>gridDelete i) xs kept).map (Recount.sourceCell order) := by
  induction xs generalizing kept with
  | nil=>rfl
  | cons a as ih=>
    simp only [List.map_cons,rawThin,Algorithm.greedyPackList,all_accept_iff order ho a kept hp]
    by_cases he:Algorithm.packingTest (fun i=>gridDelete i) (a::kept)=true
    · rw [ite_eq_left he,ite_eq_left he]
      exact ih (a::kept) ((Algorithm.packingTest_correct _ _).mp he)
    · rw [ite_eq_right he,ite_eq_right he]
      exact ih kept hp

def sourceRetained (input:Fin C→List (GCell (R:=R) (N:=N) (Z:=Z))) :
    Fin C→List (GCell (R:=R) (N:=N) (Z:=Z)):=
  fun c=>Algorithm.greedyPackList (fun i=>gridDelete i) (input c) []

theorem sourceRetained_finset [∀i,Fintype (Z i)]
    (input:Fin C→List (GCell (R:=R) (N:=N) (Z:=Z))) (c:Fin C):
    (sourceRetained input c).toFinset=Algorithm.orderedThin input c:=rfl

theorem outputWire_source (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (input:Fin C→List (GCell (R:=R) (N:=N) (Z:=Z))) :
    outputWire (Recount.sourceRequests order input)=
      Recount.recountWire (Recount.sourceRequests order (sourceRetained input)) := by
  unfold outputWire Recount.sourceRequests
  rw [List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext c
  exact rawThin_source order ho (input c) [] (by intro i x hx;simp at hx)

theorem sourceRequests_width (order:List (Recount.Label R N Z))
    (input:Fin C→List (GCell (R:=R) (N:=N) (Z:=Z))) :
    ∀a∈Recount.sourceRequests order input,∀b∈a,b.length=d+2 := by
  intro a ha b hb
  obtain ⟨c,rfl⟩:=List.mem_ofFn.mp ha
  obtain ⟨x,_,rfl⟩:=List.mem_map.mp hb
  simp [sourceCell_ofFn]

end SharpSparseBases.Algorithm.Binary.ThinScan

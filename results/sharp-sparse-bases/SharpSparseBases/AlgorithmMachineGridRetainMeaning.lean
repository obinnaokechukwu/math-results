module
public import SharpSparseBases.AlgorithmMachineGridRetainMask
public import SharpSparseBases.AlgorithmSampleTrials
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridRetainMask

theorem zipWith_ofFn {α β γ:Type} {N:ℕ} (f:α→β→γ) (x:Fin N→α) (y:Fin N→β):
    List.zipWith f (List.ofFn x) (List.ofFn y)=List.ofFn (fun i=>f (x i) (y i)) := by
  induction N with
  | zero=>rfl
  | succ N ih=>simp only [List.ofFn_succ,List.zipWith_cons_cons,ih]

def sites {I:Type} (ts:List I) (N:ℕ):List (I×Fin N):=
  ts.flatMap fun p=>List.ofFn fun y=>(p,y)

def rawList {I:Type} (ts:List I) (N:ℕ) (P:I→Fin N→Bool):List (I×Fin N):=
  (sites ts N).filter fun p=>P p.1 p.2

theorem find_block {I:Type} (x:I) (N:ℕ) (P:I→Fin N→Bool) (y:Fin N):
    ((List.ofFn fun z:Fin N=>(x,z)).filter fun p=>P p.1 p.2).find? (fun p=>decide (p.2=y))=
      if P x y then some (x,y) else none := by
  by_cases hy:P x y
  · have hmem:(x,y)∈(List.ofFn fun z:Fin N=>(x,z)).filter (fun p=>P p.1 p.2):=by
      exact List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨y,rfl⟩,hy⟩
    cases he:((List.ofFn fun z:Fin N=>(x,z)).filter fun p=>P p.1 p.2).find? (fun p=>decide (p.2=y)) with
    | none=>
      have hn:=List.find?_eq_none.mp he (x,y) hmem
      simp at hn
    | some q=>
      have hq:=List.mem_of_find?_eq_some he
      have ht:=List.find?_some (p:=fun p:I×Fin N=>decide (p.2=y)) he
      obtain ⟨z,hz⟩:=List.mem_ofFn.mp (List.mem_filter.mp hq).1
      have hx:q.1=x:=by rw [←hz]
      have heq:q=(x,y):=by
        apply Prod.ext
        · exact hx
        · simpa using ht
      simp [hy,heq]
  · have hnone:((List.ofFn fun z:Fin N=>(x,z)).filter fun p=>P p.1 p.2).find? (fun p=>decide (p.2=y))=none:=by
      apply List.find?_eq_none.mpr
      intro q hq
      obtain ⟨z,hz⟩:=List.mem_ofFn.mp (List.mem_filter.mp hq).1
      have hp: P q.1 q.2=true:=(List.mem_filter.mp hq).2
      intro h
      have he:q.2=y:=by simpa using h
      have hx:q.1=x:=by rw [←hz]
      have hq':q=(x,y):=Prod.ext hx he
      rw [hq'] at hp
      exact hy hp
    simp [hy,hnone]

theorem find_rawList {I:Type} (ts:List I) (N:ℕ) (P:I→Fin N→Bool) (y:Fin N):
    (rawList ts N P).find? (fun p=>decide (p.2=y))=(ts.find? fun p=>P p y).map (fun p=>(p,y)) := by
  induction ts with
  | nil=>rfl
  | cons x xs ih=>
    simp only [rawList,sites,List.flatMap_cons,List.filter_append,List.find?_append] at ih ⊢
    rw [find_block]
    rw [ih]
    cases h:P x y <;> simp [h]

theorem retainBlocks_membership {I:Type} [DecidableEq I] (ts:List I) (N:ℕ)
    (P:I→Fin N→Bool) (seen:Fin N→Bool) (hn:ts.Nodup):
    retainBlocks (List.ofFn seen) (ts.map fun x=>List.ofFn (P x))=
      (sites ts N).map (fun p=> !seen p.2 && decide (ts.find? (fun x=>P x p.2)=some p.1)) := by
  induction ts generalizing seen with
  | nil=>rfl
  | cons x xs ih=>
    have hnot:x∉xs:=(List.nodup_cons.mp hn).1
    simp only [List.map_cons,retainBlocks,retained,covered,zipWith_ofFn,sites,List.flatMap_cons,List.map_append,List.map_ofFn]
    rw [ih _ (List.nodup_cons.mp hn).2]
    congr 1
    · congr 1
      funext y
      have hNo:xs.find? (fun p=>P p y)≠some x:=fun h=>hnot (List.mem_of_find?_eq_some h)
      cases hp:P x y <;> simp [hp,hNo]
    · apply List.map_congr_left
      intro p hp
      have hp':p.1∈xs:=by
        obtain ⟨x,hx,hs⟩:=List.mem_flatMap.mp hp
        obtain ⟨y,hy⟩:=List.mem_ofFn.mp hs
        exact (congrArg Prod.fst hy) ▸ hx
      cases hs:seen p.2 <;> cases hP:P x p.2 <;> simp [hP]
      exact fun h=>hnot (h ▸ hp')

theorem selected_first {I:Type} [DecidableEq I] (ts:List I) (N:ℕ)
    (P:I→Fin N→Bool) (p:I×Fin N):
    p∈selectSites (rawList ts N P) (List.ofFn id) ↔
      ts.find? (fun x=>P x p.2)=some p.1 := by
  rw [selectSites_mem]
  constructor
  · rintro ⟨y,_,h⟩
    rw [find_rawList] at h
    cases he:ts.find? (fun x=>P x y) with
    | none=>simp [he] at h
    | some x=>
      simp only [he,Option.map_some,Option.some.injEq] at h
      have hy:y=p.2:=congrArg Prod.snd h
      have hx:x=p.1:=congrArg Prod.fst h
      rwa [←hy,←hx]
  · intro h
    refine ⟨p.2,List.mem_ofFn.mpr ⟨p.2,rfl⟩,?_⟩
    rw [find_rawList,h]
    rfl

theorem retain_actual {I:Type} [DecidableEq I] (ts:List I) (N:ℕ)
    (P:I→Fin N→Bool) (hn:ts.Nodup):
    retainBlocks (tokens N) (ts.map fun x=>List.ofFn (P x))=
      (sites ts N).map (fun p=>decide (p∈selectSites (rawList ts N P) (List.ofFn id))) := by
  have he:tokens N=List.ofFn (fun _ : Fin N=>false):=by simp [tokens,List.ofFn_const]
  rw [he,retainBlocks_membership ts N P _ hn]
  apply List.map_congr_left
  intro p _
  simp [selected_first]

end SharpSparseBases.Algorithm.Binary.GridRetainMask

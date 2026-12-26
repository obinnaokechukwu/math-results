module
public import SharpSparseBases.AlgorithmWeightedJ
import all SharpSparseBases.WeightedMarked
import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
namespace SharpSparseBases.Algorithm

theorem draws_nodup {α : Type} (ss : List (List α)) (h : ∀ s∈ss,s.Nodup) : (draws ss).Nodup := by
  induction ss with
  | nil => simp [draws]
  | cons s ss ih =>
    unfold draws
    rw [List.nodup_flatMap]
    refine ⟨fun x _=>(ih (fun u hu=>h u (by simp [hu]))).map (fun _ _ h=> (List.cons.inj h).2),?_⟩
    have hn := h s (by simp)
    apply hn.imp
    intro x y hxy z hx hy
    obtain ⟨a,_,ha⟩ := List.mem_map.mp hx
    obtain ⟨b,_,hb⟩ := List.mem_map.mp hy
    exact hxy (List.cons.inj (ha.trans hb.symm)).1

theorem draws_ofFn_mem {α : Type} {n : ℕ} (ss : Fin n→List α) (f : Fin n→α) :
    List.ofFn f ∈ draws (List.ofFn ss) ↔ ∀ i,f i∈ss i := by
  induction n with
  | zero => simp [draws]
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,draws,List.mem_flatMap]
    constructor
    · rintro ⟨x,hx,hy⟩
      obtain ⟨ys,hy,he⟩ := List.mem_map.mp hy
      have hcons := List.cons.inj he
      have hh := (ih (fun j=>ss j.succ) (fun j=>f j.succ)).mp (hcons.2 ▸ hy)
      intro i
      refine Fin.cases ?_ hh i
      exact hcons.1 ▸ hx
    · intro h
      exact ⟨f 0,h 0,List.mem_map.mpr ⟨_,(ih _ _).mpr (fun i=>h i.succ),rfl⟩⟩

theorem draws_mem_ofFn {α : Type} {n : ℕ} (ss : Fin n→List α) {w : List α}
    (h : w∈draws (List.ofFn ss)) :
    ∃ f : Fin n→α,w=List.ofFn f ∧ ∀ i,f i∈ss i := by
  induction n generalizing w with
  | zero => simp [draws] at h; subst w; exact ⟨Fin.elim0,rfl,fun i=>Fin.elim0 i⟩
  | succ n ih =>
    rw [List.ofFn_succ,draws,List.mem_flatMap] at h
    obtain ⟨x,hx,hy⟩ := h
    obtain ⟨ys,hy',rfl⟩ := List.mem_map.mp hy
    obtain ⟨f,hf,hm⟩ := ih (fun i=>ss i.succ) hy'
    refine ⟨Fin.cases x f,?_,?_⟩
    · rw [List.ofFn_succ,hf]
      rfl
    · exact Fin.cases hx hm

def columnSupports (b N : ℕ) : List (List (ColumnToken b N)) :=
  List.ofFn fun i=>List.ofFn fun j=>(i,j)

theorem columnSupports_nonempty (b N : ℕ) (hN : 0<N) : AllNonempty (columnSupports b N) := by
  intro s hs
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
  intro hnil
  have h := congrArg List.length hnil
  simp at h
  omega

theorem columnDraws_nodup (b N : ℕ) : (draws (columnSupports b N)).Nodup := by
  apply draws_nodup
  intro s hs
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
  rw [List.nodup_ofFn]
  exact fun _ _ h=>congrArg Prod.snd h

theorem columnDraws_mem (b N : ℕ) (w : List (ColumnToken b N)) :
    w∈draws (columnSupports b N) ↔ ∃ Y : WeightedMarked.Sample N b,w=tokenWord Y := by
  constructor
  · intro h
    obtain ⟨f,hf,hm⟩ := draws_mem_ofFn _ h
    refine ⟨fun i=>(f i).2,hf.trans ?_⟩
    congr 1
    funext i
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (hm i)
    simp only [←hj]
  · rintro ⟨Y,rfl⟩
    apply (draws_ofFn_mem _ _).mpr
    intro i
    exact List.mem_ofFn.mpr ⟨Y i,rfl⟩

theorem tokenWord_injective (b N : ℕ) : Function.Injective (@tokenWord b N) := by
  intro x y h
  have he := List.ofFn_injective h
  funext i
  exact congrArg Prod.snd (congrFun he i)

theorem columnSample_size (b N : ℕ) : sampleSize (columnSupports b N)=N^b := by
  simp [sampleSize,columnSupports,List.map_ofFn,List.prod_ofFn,Finset.prod_const]

theorem uniform_expectation {b N : ℕ} (score : List (ColumnToken b N)→ℚ) :
    (expectation score [] (columnSupports b N) : ℝ) =
      WeightedMarked.average (fun Y : WeightedMarked.Sample N b => (score (tokenWord Y) : ℝ)) := by
  classical
  unfold expectation WeightedMarked.average
  rw [columnSample_size]
  push_cast
  simp only [List.nil_append]
  have hsum : ((draws (columnSupports b N)).map fun w => (score w : ℝ)).sum =
      ∑ Y : WeightedMarked.Sample N b,(score (tokenWord Y) : ℝ) := by
    rw [←List.sum_toFinset _ (columnDraws_nodup b N)]
    symm
    apply Finset.sum_bij (fun Y _=>tokenWord Y)
    · intro Y _
      exact List.mem_toFinset.mpr ((columnDraws_mem b N _).mpr ⟨Y,rfl⟩)
    · intro a _ b _ h
      exact tokenWord_injective _ _ h
    · intro w hw
      obtain ⟨Y,rfl⟩ := (columnDraws_mem b N _).mp (List.mem_toFinset.mp hw)
      exact ⟨Y,Finset.mem_univ _,rfl⟩
    · intros; rfl
  simp only [List.map_map,Function.comp_def]
  rw [hsum]
  simp [WeightedMarked.Sample]

end SharpSparseBases.Algorithm

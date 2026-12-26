module
public import SharpSparseBases.AlgorithmMachineDescriptorFactor
public import SharpSparseBases.AlgorithmMachineDescriptorTagSource

/-! The machine's raw prefix support cursor is exactly the ordered
source conditional-evaluation prefix and suffix of columnSupports.
The only premise about the prefix is its actual coordinate order;
its ranks are the literal physical input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorFactor
open Turing ConditionalTM2 StackLinker SharpSparseBases.Algorithm WeightedGreedy

theorem ordered_iff {B N : ℕ} (p : ℕ) (ss : List (List (ColumnToken B N))):
    TokenTagStream.orderedSupports p ss ↔ ∀ k (hk:k<ss.length),∀ t∈ss[k],t.1.val=p+k := by
  induction ss generalizing p with
  | nil=>simp [TokenTagStream.orderedSupports]
  | cons cs ss ih=>
    simp only [TokenTagStream.orderedSupports,ih]
    constructor
    · rintro ⟨h1,h2⟩ k hk t ht
      cases k with
      | zero=>simpa using h1 t ht
      | succ k=>
        have h:=h2 k (by simpa using hk) t (by simpa using ht)
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    · intro h
      refine ⟨?_,?_⟩
      · intro t ht;simpa using h 0 (by simp) t (by simpa)
      · intro k hk t ht
        have h':=h (k+1) (by simpa using hk) t (by simpa)
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h'

theorem range_projection (N : ℕ):List.ofFn (fun j:Fin N=>j.val)=List.range N:=by
  apply List.ext_getElem (by simp)
  intro k hk h'k;simp

theorem projected_supports (B N : ℕ): (columnSupports B N).map (List.map (fun t=>t.2.val))=List.replicate B (List.range N) := by
  simp [columnSupports,List.map_ofFn,Function.comp_def,range_projection,List.ofFn_const]

theorem ordered_prefix_suffix {B N : ℕ} (pre : List (ColumnToken B N)) (hp:∀ k (hk:k<pre.length),pre[k].1.val=k) :
    TokenTagStream.orderedSupports 0 ((pre.map fun t=>[t])++(columnSupports B N).drop pre.length) := by
  rw [ordered_iff]
  intro k hk t ht
  simp only [Nat.zero_add]
  by_cases h:k<pre.length
  · have h':k<(pre.map fun t=>[t]).length:=by simpa
    rw [List.getElem_append_left h',List.getElem_map] at ht
    have he:t=pre[k]:=by simpa using ht
    rw [he];exact hp k h
  · have hk':(pre.map fun t=>[t]).length≤k:=by simpa using Nat.le_of_not_gt h
    rw [List.getElem_append_right hk',List.getElem_drop] at ht
    simp only [List.length_map,columnSupports,List.getElem_ofFn,List.mem_ofFn] at ht
    obtain ⟨j,rfl⟩:=ht
    simp;omega

theorem raw_ranks_exact {B N : ℕ} (pre : List (ColumnToken B N)) :
    ((pre.map fun t=>[t])++(columnSupports B N).drop pre.length).map (List.map (fun t=>t.2.val))=
      RawTokenStream.supportLists (pre.map (fun t=>t.2.val)) N (B-pre.length) := by
  simp [RawTokenStream.supportLists,List.map_append,List.map_map,Function.comp_def,List.map_drop,projected_supports,List.drop_replicate]

theorem tags_exact {R C N B : ℕ} (m : TokenTagStream.Mode) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (i j : Fin B) (a d : Fin N)
    (k : ℕ) (u : ℚ) (pre : List (ColumnToken B N)) (hp:∀ j (hj:j<pre.length),pre[j].1.val=j):
    tags m I marks x y c i.val j.val a.val d.val (pre.map (fun t=>t.2.val)) (B-pre.length)=
      WeightedTagSource.supports ⟨TokenTagStream.descriptorKind m I marks x y c i j a d,k,u⟩ pre ((columnSupports B N).drop pre.length) := by
  have h:=TokenTagStream.tags_source m I marks x y c i j a d 0 _ (ordered_prefix_suffix pre hp)
  rw [raw_ranks_exact] at h
  have hr:TokenTagStream.actualRows m I marks x y c=(fun k=>DescriptorMask.sourceRow (maskMode m) k I marks x y c):=by cases m <;> rfl
  rw [hr] at h
  simpa [tags,WeightedTagSource.supports,List.map_append,List.map_map,Function.comp_def] using h

theorem encoded_source {R C N B : ℕ} (m : TokenTagStream.Mode) (I : Fin R→Finset (Fin N))
    (marks : Fin R→Fin N→Finset (Fin C)) (x y : Fin R) (c : Fin C) (i j : Fin B) (a d : Fin N)
    (k : ℕ) (u : ℚ) (pre : List (ColumnToken B N)) (hp:∀ j (hj:j<pre.length),pre[j].1.val=j) (b w : ℕ) (hb:0<b) (hw:0<w):
    let ranks:=pre.map (fun t=>t.2.val)
    let l:=B-pre.length
    let descr:WeightedTagSource.Descr B N:=⟨TokenTagStream.descriptorKind m I marks x y c i j a d,k,u⟩
    ∃ n≤price m I marks x y c i.val j.val a.val d.val ranks l b w,∃ out:Cfg,
      Ticks (TM2.step (machine m)) n (input m I marks x y c i.val j.val a.val d.val ranks l b w) out ∧ out.l=none ∧ out.var=none ∧
      out.stk (.raw .prefix)=RawTokenStream.prefixWire ranks ∧
      out.stk (.desc .tableI)=DenseRowRead.dense I ∧ out.stk (.desc .tableM)=DenseRowRead.markedDense I marks ∧
      out.stk (.factor .out)=CompactFactor.factorsWire b w (aggregate (sampleOf (WeightedTagSource.term descr).factors pre ((columnSupports B N).drop pre.length))).reverse := by
  dsimp
  obtain ⟨n,hn,out,h,hl,hv,hprefix,hI,hM,ho⟩:=encoded m I marks x y c i.val j.val a.val d.val (pre.map fun t=>t.2.val) (B-pre.length) b w
    (by intro z hz;obtain ⟨t,_,rfl⟩:=List.mem_map.mp hz;exact t.2.isLt) hb hw
  refine ⟨n,hn,out,h,hl,hv,hprefix,hI,hM,?_⟩
  have h' := congrFun ho WeightedFactor.Bank.out
  change (out.stk (.factor .out)).map id=_ at h'
  rw [List.map_id,tags_exact m I marks x y c i j a d k u pre hp] at h'
  exact h'.trans (WeightedFactors.source_output b w _ pre _)
end SharpSparseBases.Algorithm.Binary.DescriptorFactor

module
public import SharpSparseBases.AlgorithmMachineGridRawRun
public import SharpSparseBases.AlgorithmMachineGridWithinRun
public import SharpSparseBases.AlgorithmMachineGridCrossRun
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridJobIteration
open GridJobs GridOnline
variable {d a R N:ℕ} {b:Fin d→ℕ}

noncomputable def allJobs (b:Fin d→ℕ) (R N a:ℕ)
    (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i):List (Job (Fin R) (Fin N) b a):=
  rawJobs b R N a hr++withinJobs b R N a hw++(List.ofFn (fun i:Fin d=>i)).flatMap (fun axis=>crossJobs b R N a axis hc)

theorem rawJobs_nodup (hr:∀i,0<blockRadix b R N 1 1 i):(rawJobs b R N a hr).Nodup:=by
  unfold rawJobs
  rw [List.nodup_ofFn]
  intro i j h
  exact (rawCursor b R N hr).injective (Sum.inl.inj h)

theorem withinJobs_nodup (hw:∀i,0<blockRadix b R N 1 2 i):(withinJobs b R N a hw).Nodup:=by
  unfold withinJobs
  rw [List.nodup_ofFn]
  intro i j h
  exact (withinCursor b R N hw).injective (Sum.inl.inj (Sum.inr.inj h))

theorem crossJobs_nodup (axis:Fin d) (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i):(crossJobs b R N a axis hc).Nodup:=by
  unfold crossJobs
  rw [List.nodup_ofFn]
  intro i j h
  have e:=Sum.inr.inj (Sum.inr.inj h)
  exact (crossCursor b R N a hc).injective (Prod.ext (congrArg (fun z:CrossJobIndex (Fin R) (Fin N) b a=>z.1) e)
    (Prod.ext (congrArg (fun z:CrossJobIndex (Fin R) (Fin N) b a=>z.2.1) e)
      (congrArg (fun z:CrossJobIndex (Fin R) (Fin N) b a=>z.2.2.2) e)))

theorem in_rawJobs (hr:∀i,0<blockRadix b R N 1 1 i) (q:Job (Fin R) (Fin N) b a):
    q∈rawJobs b R N a hr↔∃ x:RawIndex (Fin R) (Fin N) b,q=.inl x:=by
  unfold rawJobs
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩;exact ⟨_,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(rawCursor b R N hr).symm x,congrArg Sum.inl (Equiv.apply_symm_apply _ _)⟩

theorem in_withinJobs (hw:∀i,0<blockRadix b R N 1 2 i) (q:Job (Fin R) (Fin N) b a):
    q∈withinJobs b R N a hw↔∃ x:WithinIndex (Fin R) (Fin N) b,q=.inr (.inl x):=by
  unfold withinJobs
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩;exact ⟨_,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨(withinCursor b R N hw).symm x,congrArg (fun x=>Sum.inr (Sum.inl x)) (Equiv.apply_symm_apply _ _)⟩

theorem in_crossJobs (axis:Fin d) (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i) (q:Job (Fin R) (Fin N) b a):
    q∈crossJobs b R N a axis hc↔∃ x:CrossJobIndex (Fin R) (Fin N) b a,x.2.2.1=axis ∧ q=.inr (.inr x):=by
  unfold crossJobs
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩;exact ⟨_,rfl,rfl⟩
  · rintro ⟨⟨x,y,j,p⟩,rfl,rfl⟩
    refine ⟨(crossCursor b R N a hc).symm (x,y,p),?_⟩
    rw [Equiv.apply_symm_apply]

theorem cross_disjoint (i j:Fin d) (h:i≠j) (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i):
    List.Disjoint (crossJobs b R N a i hc) (crossJobs b R N a j hc):=by
  intro q hq hq'
  obtain ⟨x,hx,rfl⟩:=(in_crossJobs i hc q).mp hq
  obtain ⟨y,hy,e⟩:=(in_crossJobs j hc (.inr (.inr x))).mp hq'
  have he:=Sum.inr.inj (Sum.inr.inj e)
  subst y;exact h (hx.symm.trans hy)

theorem allJobs_nodup (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i):(allJobs b R N a hr hw hc).Nodup:=by
  unfold allJobs
  rw [List.nodup_append']
  refine ⟨?_,?_,?_⟩
  · rw [List.nodup_append']
    refine ⟨rawJobs_nodup hr,withinJobs_nodup hw,?_⟩
    intro q hq hq'
    obtain ⟨x,rfl⟩:=(in_rawJobs hr q).mp hq
    obtain ⟨y,e⟩:=(in_withinJobs hw (.inl x)).mp hq'
    cases e
  · rw [List.nodup_flatMap]
    refine ⟨fun i _=>crossJobs_nodup i hc,?_⟩
    have hn:(List.ofFn (fun j:Fin d=>j)).Nodup:=List.nodup_ofFn.mpr Function.injective_id
    exact hn.imp (fun h=>cross_disjoint _ _ h hc)
  · intro q hq hq'
    obtain ⟨i,_,hmem⟩:=List.mem_flatMap.mp hq'
    obtain ⟨x,_,rfl⟩:=(in_crossJobs i hc q).mp hmem
    rcases List.mem_append.mp hq with hq|hq
    · obtain ⟨y,e⟩:=(in_rawJobs hr (.inr (.inr x))).mp hq;cases e
    · obtain ⟨y,e⟩:=(in_withinJobs hw (.inr (.inr x))).mp hq;cases e

theorem allJobs_perm (hr:∀i,0<blockRadix b R N 1 1 i) (hw:∀i,0<blockRadix b R N 1 2 i)
    (hc:∀i,0<rankedBlockRadix (crossRadix b N) R 2 a i):
    (allJobs b R N a hr hw hc).Perm ((Finset.univ:Finset (Job (Fin R) (Fin N) b a)).toList):=by
  apply (List.perm_ext_iff_of_nodup (allJobs_nodup hr hw hc) (Finset.nodup_toList _)).mpr
  intro q
  simp only [Finset.mem_toList,Finset.mem_univ,iff_true]
  unfold allJobs
  cases q with
  | inl x=>exact List.mem_append_left _ (List.mem_append_left _ ((in_rawJobs hr (.inl x)).mpr ⟨x,rfl⟩))
  | inr q=>cases q with
    | inl x=>exact List.mem_append_left _ (List.mem_append_right _ ((in_withinJobs hw (.inr (.inl x))).mpr ⟨x,rfl⟩))
    | inr x=>apply List.mem_append_right
             exact List.mem_flatMap.mpr ⟨x.2.2.1,by simp,(in_crossJobs x.2.2.1 hc _).mpr ⟨x,rfl,rfl⟩⟩

end SharpSparseBases.Algorithm.Binary.GridJobIteration

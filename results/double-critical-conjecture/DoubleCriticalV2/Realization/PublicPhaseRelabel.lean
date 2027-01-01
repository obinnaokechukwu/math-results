module

public import DoubleCriticalV2.Realization.PublicRequestFacts
public import DoubleCritical.Relabel

/-! Relabel the public partition data through arbitrary finite carrier
bijections. This preserves the same bins, special sets, graph, and types. -/

@[expose] public section
namespace DoubleCritical.PhaseData

universe u v w z u' v' w' z'
variable {V : Type u} {P : Type v} {B : Type w} {K : Type z}
variable {V' : Type u'} {P' : Type v'} {B' : Type w'} {K' : Type z'}
variable [DecidableEq V] [DecidableEq V']

omit [DecidableEq V] [DecidableEq V'] in
theorem mem_equiv_finset_map (e : V ≃ V') (S : Finset V) (x : V') :
    x∈S.map e.toEmbedding ↔ e.symm x∈S := by
  constructor
  · rintro h
    obtain ⟨y,hy,he⟩ := Finset.mem_map.mp h
    have he' : e y=x := he
    rw [←he', e.symm_apply_apply]
    exact hy
  · intro h
    exact Finset.mem_map.mpr ⟨e.symm x,h,e.apply_symm_apply x⟩

variable (D : PhaseData V P B K)
variable (eV : V ≃ V') (eP : P ≃ P') (eB : B ≃ B') (eK : K ≃ K')

/-- The transported phase graph has exactly the image sets, no new choice
of partitions or changes to which vertices are marked or special. -/
def publicRelabel : PhaseData V' P' B' K' where
  block := fun x=>eK (D.block (eV.symm x))
  root := fun π=>eK (D.root (eP.symm π))
  marks := D.marks.map eV.toEmbedding
  markedGraph := D.markedGraph.comap eV.symm
  special := fun π=>(D.special (eP.symm π)).map eV.toEmbedding
  bin := fun π b=>(D.bin (eP.symm π) (eB.symm b)).map eV.toEmbedding
  specialRoot := by
    intro π x hx
    exact congrArg eK (D.specialRoot _ _ ((mem_equiv_finset_map eV _ _).mp hx))
  marksSameBlock := by
    intro x y hx hy
    exact congrArg eK (D.marksSameBlock _ _
      ((mem_equiv_finset_map eV _ _).mp hx) ((mem_equiv_finset_map eV _ _).mp hy))
  binAtMostOnePerBlock := by
    intro π b x y hx hy he
    apply eV.symm.injective
    exact D.binAtMostOnePerBlock _ _ _ _
      ((mem_equiv_finset_map eV _ _).mp hx) ((mem_equiv_finset_map eV _ _).mp hy) (eK.injective he)
  specialBinDisjoint := by
    intro π b
    exact Finset.disjoint_left.mpr (fun x hx hy =>
      Finset.disjoint_left.mp (D.specialBinDisjoint (eP.symm π) (eB.symm b))
        ((mem_equiv_finset_map eV _ _).mp hx) ((mem_equiv_finset_map eV _ _).mp hy))
  binsDisjoint := by
    intro π b c hbc
    exact Finset.disjoint_left.mpr (fun x hx hy =>
      Finset.disjoint_left.mp (D.binsDisjoint (eP.symm π) (eB.symm b) (eB.symm c)
        (fun he=>hbc (eB.symm.injective he)))
        ((mem_equiv_finset_map eV _ _).mp hx) ((mem_equiv_finset_map eV _ _).mp hy))
  partition := by
    intro π x
    obtain hs|⟨b,hb⟩ := D.partition (eP.symm π) (eV.symm x)
    · exact Or.inl ((mem_equiv_finset_map eV _ _).mpr hs)
    · refine Or.inr ⟨eB b,?_⟩
      apply (mem_equiv_finset_map eV _ _).mpr
      simpa only [eB.symm_apply_apply] using hb
  marksSpecialClique := by
    intro π x y hx hy hxs hys hxy
    exact D.marksSpecialClique (eP.symm π) (eV.symm x) (eV.symm y)
      ((mem_equiv_finset_map eV _ _).mp hx) ((mem_equiv_finset_map eV _ _).mp hy)
      ((mem_equiv_finset_map eV _ _).mp hxs) ((mem_equiv_finset_map eV _ _).mp hys)
      (fun he=>hxy (eV.symm.injective he))

theorem publicRelabel_mark_mem (x : V) :
    eV x∈(D.publicRelabel eV eP eB eK).marks ↔ x∈D.marks := by
  simpa only [publicRelabel,eV.symm_apply_apply] using (mem_equiv_finset_map eV D.marks (eV x))

theorem publicRelabel_special_eq (π : P) :
    (D.publicRelabel eV eP eB eK).special (eP π)=(D.special π).map eV.toEmbedding := by
  simp only [publicRelabel,eP.symm_apply_apply]

theorem publicRelabel_bin_eq (π : P) (b : B) :
    (D.publicRelabel eV eP eB eK).bin (eP π) (eB b)=(D.bin π b).map eV.toEmbedding := by
  simp only [publicRelabel,eP.symm_apply_apply,eB.symm_apply_apply]

theorem publicRelabel_special_mem (π : P) (x : V) :
    eV x∈(D.publicRelabel eV eP eB eK).special (eP π) ↔ x∈D.special π := by
  rw [D.publicRelabel_special_eq eV eP eB eK]
  simpa only [eV.symm_apply_apply] using (mem_equiv_finset_map eV (D.special π) (eV x))

theorem publicRelabel_bin_mem (π : P) (b : B) (x : V) :
    eV x∈(D.publicRelabel eV eP eB eK).bin (eP π) (eB b) ↔ x∈D.bin π b := by
  rw [D.publicRelabel_bin_eq eV eP eB eK]
  simpa only [eV.symm_apply_apply] using (mem_equiv_finset_map eV (D.bin π b) (eV x))

def publicRelabelGraphIso :
    D.graph ≃g (D.publicRelabel eV eP eB eK).graph where
  toEquiv := eV
  map_rel_iff' := by
    intro x y
    let R := D.publicRelabel eV eP eB eK
    change R.graph.Adj (eV x) (eV y) ↔ D.graph.Adj x y
    have hx := D.publicRelabel_mark_mem eV eP eB eK x
    have hy := D.publicRelabel_mark_mem eV eP eB eK y
    by_cases hm : x∈D.marks ∧ y∈D.marks
    · rw [R.adj_marked_iff (hx.mpr hm.1) (hy.mpr hm.2),D.adj_marked_iff hm.1 hm.2]
      change D.markedGraph.Adj (eV.symm (eV x)) (eV.symm (eV y)) ↔ D.markedGraph.Adj x y
      rw [eV.symm_apply_apply,eV.symm_apply_apply]
    · have hm' : ¬(eV x∈R.marks ∧ eV y∈R.marks) :=
        fun h=>hm ⟨hx.mp h.1,hy.mp h.2⟩
      rw [R.adj_unmarked_pair_iff hm',D.adj_unmarked_pair_iff hm]
      constructor
      · rintro ⟨hne,h⟩
        refine ⟨fun he=>hne (congrArg eV he),?_⟩
        intro π b hb
        exact h (eP π) (eB b)
          ⟨(D.publicRelabel_bin_mem eV eP eB eK π b x).mpr hb.1,
            (D.publicRelabel_bin_mem eV eP eB eK π b y).mpr hb.2⟩
      · rintro ⟨hne,h⟩
        refine ⟨fun he=>hne (eV.injective he),?_⟩
        intro π b hb
        obtain ⟨π₀,rfl⟩ := eP.surjective π
        obtain ⟨b₀,rfl⟩ := eB.surjective b
        exact h π₀ b₀
          ⟨(D.publicRelabel_bin_mem eV eP eB eK π₀ b₀ x).mp hb.1,
            (D.publicRelabel_bin_mem eV eP eB eK π₀ b₀ y).mp hb.2⟩


variable [Fintype V] [Fintype V'] [Fintype P] [Fintype P'] [Fintype B] [Fintype B']
variable [DecidableEq P] [DecidableEq P'] [DecidableEq B] [DecidableEq B']

omit [Fintype B] [Fintype B'] [DecidableEq B] [DecidableEq B'] in
omit [Fintype V] [Fintype V'] [DecidableEq P] [DecidableEq P'] in
theorem publicRelabel_recognitionCount (X : Finset V) :
    (D.publicRelabel eV eP eB eK).recognitionCount (X.map eV.toEmbedding)=
      D.recognitionCount X := by
  classical
  let R := D.publicRelabel eV eP eB eK
  have hc (π : P) :
      ((X.map eV.toEmbedding)∩R.special (eP π)).card=(X∩D.special π).card := by
    rw [D.publicRelabel_special_eq eV eP eB eK,← Finset.map_inter,Finset.card_map]
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro π _
    obtain ⟨π₀,rfl⟩ := eP.surjective π
    rw [hc]
    exact Finset.le_sup (f:=fun ρ : P=>(X∩D.special ρ).card) (Finset.mem_univ π₀)
  · apply Finset.sup_le_iff.mpr
    intro π _
    rw [←hc π]
    exact Finset.le_sup (f:=fun ρ : P'=>((X.map eV.toEmbedding)∩R.special ρ).card)
      (Finset.mem_univ (eP π))

omit [Fintype P] [Fintype P'] [Fintype B] [Fintype B']
  [DecidableEq P] [DecidableEq P'] [DecidableEq B] [DecidableEq B'] in
theorem publicRelabel_loss (X : Finset V) :
    loss (D.publicRelabel eV eP eB eK).graph ((X.map eV.toEmbedding) : Set V')=
      loss D.graph (X : Set V) := by
  let e := D.publicRelabelGraphIso eV eP eB eK
  have him : e '' (X : Set V) = ((X.map eV.toEmbedding : Finset V') : Set V') := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
    · intro hy
      obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hy
      exact ⟨x,hx,he⟩
  have he := chi_congr (deleteIso e (X : Set V))
  rw [him] at he
  unfold loss
  rw [←chi_congr e,←he]

omit [Fintype V] [Fintype V'] [Fintype P] [Fintype P'] [Fintype B] [Fintype B']
  [DecidableEq P] [DecidableEq P'] [DecidableEq B] [DecidableEq B'] in
/-- Pullback of an optimum after the empty deletion, on exactly the old
vertex set. No color or special representative is changed. -/
def publicRelabelColorPullback {k : ℕ}
    (C : (deleteVertices (D.publicRelabel eV eP eB eK).graph ((∅ : Finset V') : Set V')).Coloring (Fin k)) :
    (deleteVertices D.graph ((∅ : Finset V) : Set V)).Coloring (Fin k) :=
  SimpleGraph.Coloring.mk (fun x=>C ⟨eV x.val,by simp⟩) (by
    intro x y ha he
    change D.graph.Adj x.val y.val at ha
    have hm : (deleteVertices (D.publicRelabel eV eP eB eK).graph ((∅ : Finset V') : Set V')).Adj
        ⟨eV x.val,by simp⟩ ⟨eV y.val,by simp⟩ := by
      change (D.publicRelabel eV eP eB eK).graph.Adj (eV x.val) (eV y.val)
      exact (D.publicRelabelGraphIso eV eP eB eK).map_adj_iff.mpr ha
    exact C.valid hm he)

omit [Fintype P] [Fintype P'] [Fintype B] [Fintype B']
  [DecidableEq P] [DecidableEq P'] [DecidableEq B] [DecidableEq B'] in
theorem publicRelabel_classVertices {k : ℕ}
    (C : (deleteVertices (D.publicRelabel eV eP eB eK).graph ((∅ : Finset V') : Set V')).Coloring (Fin k))
    (c : Fin k) :
    (D.classVertices (D.publicRelabelColorPullback eV eP eB eK C) c).map eV.toEmbedding=
      (D.publicRelabel eV eP eB eK).classVertices C c := by
  let R := D.publicRelabel eV eP eB eK
  ext y
  rw [mem_equiv_finset_map,D.mem_classVertices_iff,R.mem_classVertices_iff]
  constructor
  · rintro ⟨_,he⟩
    refine ⟨by simp,?_⟩
    change C ⟨eV (eV.symm y),by simp⟩=c at he
    have hy : (⟨eV (eV.symm y),by simp⟩ : (((∅ : Finset V') : Set V')ᶜ : Set V'))=
        ⟨y,by simp⟩ := Subtype.ext (eV.apply_symm_apply y)
    rw [hy] at he
    exact he
  · rintro ⟨_,he⟩
    refine ⟨by simp,?_⟩
    change C ⟨eV (eV.symm y),by simp⟩=c
    have hy : (⟨eV (eV.symm y),by simp⟩ : (((∅ : Finset V') : Set V')ᶜ : Set V'))=
        ⟨y,by simp⟩ := Subtype.ext (eV.apply_symm_apply y)
    rw [hy]
    exact he

omit [DecidableEq B] [DecidableEq B'] in
omit [DecidableEq P] [DecidableEq P'] in
theorem publicRelabel_facts {β : K→Bool} {p s q h : ℕ}
    (F : D.PublicRequestFacts β p s q h) :
    (D.publicRelabel eV eP eB eK).PublicRequestFacts (fun k=>β (eK.symm k)) p s q h := by
  classical
  let R := D.publicRelabel eV eP eB eK
  let e := D.publicRelabelGraphIso eV eP eB eK
  have hχ : chi D.graph=chi R.graph := chi_congr e
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,hχ.symm.trans F.chiExact,?_,?_,?_⟩
  · change (D.marks.map eV.toEmbedding).card≤h
    rw [Finset.card_map]
    exact F.markedCard
  · intro π
    obtain ⟨π₀,rfl⟩ := eP.surjective π
    rw [D.publicRelabel_special_eq eV eP eB eK,Finset.card_map]
    exact F.specialCard π₀
  · exact (Fintype.card_congr eB).symm.trans F.binCount
  · intro x
    obtain ⟨x₀,rfl⟩ := eV.surjective x
    obtain ⟨π,θ,hne,hπ,hθ⟩ := F.specialTwice x₀
    exact ⟨eP π,eP θ,fun he=>hne (eP.injective he),
      (D.publicRelabel_special_mem eV eP eB eK π x₀).mpr hπ,
      (D.publicRelabel_special_mem eV eP eB eK θ x₀).mpr hθ⟩
  · intro x y hne
    obtain ⟨x₀,rfl⟩ := eV.surjective x
    obtain ⟨y₀,rfl⟩ := eV.surjective y
    obtain ⟨π,θ,hπθ,hπx,hπy,hθx,hθy⟩ :=
      F.separateTwice x₀ y₀ (fun he=>hne (congrArg eV he))
    exact ⟨eP π,eP θ,fun he=>hπθ (eP.injective he),
      (D.publicRelabel_special_mem eV eP eB eK π x₀).mpr hπx,
      fun he=>hπy ((D.publicRelabel_special_mem eV eP eB eK π y₀).mp he),
      (D.publicRelabel_special_mem eV eP eB eK θ x₀).mpr hθx,
      fun he=>hθy ((D.publicRelabel_special_mem eV eP eB eK θ y₀).mp he)⟩
  · intro π θ hne
    obtain ⟨π₀,rfl⟩ := eP.surjective π
    obtain ⟨θ₀,rfl⟩ := eP.surjective θ
    rw [D.publicRelabel_special_eq eV eP eB eK π₀,D.publicRelabel_special_eq eV eP eB eK θ₀,
      ← Finset.map_inter,Finset.card_map]
    exact F.overlap π₀ θ₀ (fun he=>hne (congrArg eP he))
  · intro π b
    obtain ⟨π₀,rfl⟩ := eP.surjective π
    obtain ⟨b₀,rfl⟩ := eB.surjective b
    rw [D.publicRelabel_bin_eq eV eP eB eK,Finset.card_map]
    exact F.binLower π₀ b₀
  · intro π θ b c hne
    obtain ⟨π₀,rfl⟩ := eP.surjective π
    obtain ⟨θ₀,rfl⟩ := eP.surjective θ
    obtain ⟨b₀,rfl⟩ := eB.surjective b
    obtain ⟨c₀,rfl⟩ := eB.surjective c
    rw [D.publicRelabel_bin_eq eV eP eB eK π₀ b₀,D.publicRelabel_bin_eq eV eP eB eK θ₀ c₀,
      ← Finset.map_inter,Finset.card_map]
    exact F.crossBinIntersection π₀ θ₀ b₀ c₀ (fun he=>hne (congrArg eP he))
  · intro X hX
    let Y := X.map eV.symm.toEmbedding
    have hY : Y.card≤h := by change (X.map eV.symm.toEmbedding).card≤h; rw [Finset.card_map]; exact hX
    have he : Y.map eV.toEmbedding=X := by
      ext x
      simp only [Y,mem_equiv_finset_map,Equiv.symm_symm,eV.apply_symm_apply]
    rw [←he,D.publicRelabel_loss eV eP eB eK,D.publicRelabel_recognitionCount eV eP eB eK]
    exact F.lossExact Y hY
  · rw [←hχ]
    intro C
    let C' := D.publicRelabelColorPullback eV eP eB eK C
    obtain ⟨π,f,HF⟩ := F.followed C'
    let f' := eB.symm.toEmbedding.trans f
    have hclass (c : Fin (chi D.graph)) :
        (D.classVertices C' c).map eV.toEmbedding=R.classVertices C c :=
      D.publicRelabel_classVertices eV eP eB eK C c
    refine ⟨eP π,f',?_,?_,?_,?_⟩
    · intro b x hx
      obtain ⟨b₀,rfl⟩ := eB.surjective b
      obtain ⟨x₀,rfl⟩ := eV.surjective x
      have hx' : x₀∈D.classVertices C' (f b₀) := by
        have hx₁ : eV x₀∈R.classVertices C (f b₀) := by
          simpa only [f',Function.Embedding.trans_apply,Equiv.toEmbedding_apply,eB.symm_apply_apply] using hx
        rw [←hclass (f b₀)] at hx₁
        simpa only [eV.symm_apply_apply] using (mem_equiv_finset_map eV _ _).mp hx₁
      exact (D.publicRelabel_bin_mem eV eP eB eK π b₀ x₀).mpr (HF.binSubset b₀ hx')
    · intro b
      obtain ⟨b₀,rfl⟩ := eB.surjective b
      change q≤(R.classVertices C (f (eB.symm (eB b₀)))).card
      rw [eB.symm_apply_apply,←hclass,Finset.card_map]
      exact HF.binSize b₀
    · intro b
      obtain ⟨b₀,rfl⟩ := eB.surjective b
      obtain ⟨x,hx,ht⟩ := HF.binRootType b₀
      refine ⟨eV x,?_,?_⟩
      · change eV x∈R.classVertices C (f (eB.symm (eB b₀)))
        rw [eB.symm_apply_apply,←hclass]
        exact Finset.mem_map.mpr ⟨x,hx,rfl⟩
      · simpa only [R,publicRelabel,eV.symm_apply_apply,eP.symm_apply_apply,eK.symm_apply_apply] using ht
    · intro c hn
      have hn₀ : c∉Set.range f := by
        rintro ⟨b,hb⟩
        exact hn ⟨eB b,by simpa only [f',Function.Embedding.trans_apply,Equiv.toEmbedding_apply,eB.symm_apply_apply] using hb⟩
      obtain ⟨x,hsp,hx⟩ := HF.specialRepresentative c hn₀
      exact ⟨eV x,(D.publicRelabel_special_mem eV eP eB eK π x).mpr hsp,
        by rw [←hclass]; exact Finset.mem_map.mpr ⟨x,hx,rfl⟩⟩
  · intro i
    have he : ((Finset.univ : Finset V).filter (fun x=>β (D.block x)=i)).map eV.toEmbedding=
        ((Finset.univ : Finset V').filter (fun x=>β (eK.symm (R.block x))=i)) := by
      ext x
      simp only [mem_equiv_finset_map,Finset.mem_filter,Finset.mem_univ,true_and,
        R,publicRelabel,eK.symm_apply_apply]
    rw [←he,Finset.card_map]
    exact F.typePopulation i

end DoubleCritical.PhaseData

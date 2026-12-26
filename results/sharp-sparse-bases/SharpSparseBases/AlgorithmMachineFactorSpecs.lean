module
public import SharpSparseBases.AlgorithmMachineFactorLoop
public import SharpSparseBases.AlgorithmMachineDegreeWire
public import SharpSparseBases.AlgorithmCoefficientBounds
import Mathlib.Tactic

/-! # Exact full source coefficientDP refinement and uniform width.
Prepared factor order is the source recursive order (tail first).
All actual row keys are the canonical bounded exponent enumeration.
The encoded factor stream depends only on these keys and literal factor
weights, not the previously computed numeric rows. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.FactorLoop

def preparedFactors (w : ℕ) (caps : Degree) : List Factor→List Entries
  | []=>[]
  | f::fs=>preparedFactors w caps fs++[RowLoop.makeRowSpecs w caps f (coefficientDP caps fs)]

theorem lastRow_append (w : ℕ) (row : List Bool) (es qs : List Entries) :
    lastRow w row (es++qs)=lastRow w (lastRow w row es) qs := by
  induction es generalizing row with
  | nil=>rfl
  | cons e es ih=>exact ih _

theorem valid_append (w : ℕ) (row : List Bool) (es qs : List Entries)
    (he : Valid w row es) (hq : Valid w (lastRow w row es) qs) :
    Valid w row (es++qs) := by
  induction es generalizing row with
  | nil=>exact hq
  | cons e es ih=>
    exact ⟨he.1,he.2.1,ih _ he.2.2 hq⟩

theorem coefficientDP_keys (caps : Degree) (fs : List Factor) :
    (coefficientDP caps fs).map Prod.fst=degrees caps := by
  cases fs <;> simp [coefficientDP,baseTable,coeffStep,List.map_map,Function.comp_def]

theorem coefficientDP_all_fits (caps : Degree) (fs : List Factor) (T W : ℕ)
    (hT : ∀ f∈fs,f.length≤2^T) (hW : ∀ f∈fs,∀ m∈f,m.2≤2^W) :
    ∀ p∈coefficientDP caps fs,p.2<2^(fs.length*(T+W)+1) := by
  intro p hp
  have hmem : p.1∈degrees caps := by
    rw [←coefficientDP_keys caps fs]
    exact List.mem_map.mpr ⟨p,hp,rfl⟩
  have hq : BoundedDegree caps p.1 := (mem_degrees caps p.1).mp hmem
  have hf:=coefficientDP_word_fits caps p.1 hq hT hW
  have he : lookup (coefficientDP caps fs) p.1 = p.2 := by
    cases fs with
    | nil=>
      unfold coefficientDP baseTable at hp ⊢
      obtain ⟨q,hq',rfl⟩:=List.mem_map.mp hp
      exact lookup_mapped _ hq'
    | cons f fs=>
      unfold coefficientDP coeffStep at hp ⊢
      obtain ⟨q,hq',rfl⟩:=List.mem_map.mp hp
      exact lookup_mapped _ hq'
  rw [he] at hf
  exact hf

theorem preparedFactors_result (w : ℕ) (caps : Degree) (fs : List Factor) :
    lastRow w (encodeRow w (baseTable caps)) (preparedFactors w caps fs)=
      encodeRow w (coefficientDP caps fs) := by
  induction fs with
  | nil=>rfl
  | cons f fs ih=>
    rw [preparedFactors,lastRow_append,ih]
    change RowLoop.resultRow w (RowLoop.makeRowSpecs w caps f (coefficientDP caps fs))=_
    rw [RowLoop.makeRowSpecs_result]
    rfl

theorem rowSpecs_valid (w : ℕ) (caps : Degree) (f : Factor) (prev : CoeffTable)
    (hc : ∀ m∈f,m.2<2^w) (hp : ∀ p∈prev,p.2<2^w)
    (hfit : ∀ p∈coeffStep caps f prev,p.2<2^w) :
    Valid w (encodeRow w prev) [RowLoop.makeRowSpecs w caps f prev] := by
  refine ⟨?_,?_,trivial⟩
  · intro qs hqs
    obtain ⟨q,_,rfl⟩:=List.mem_map.mp hqs
    exact CoeffLoop.makeSpecs_valid w prev q f hc hp
  · intro qs hqs
    obtain ⟨q,hq,rfl⟩:=List.mem_map.mp hqs
    rw [CoeffLoop.makeSpecs_sum]
    exact hfit _ (List.mem_map.mpr ⟨q,hq,rfl⟩)

theorem preparedFactors_valid (w : ℕ) (caps : Degree) (fs : List Factor)
    (hc : ∀ f∈fs,∀ m∈f,m.2<2^w)
    (hrows : ∀ fs',fs'.IsSuffix fs→∀ p∈coefficientDP caps fs',p.2<2^w) :
    Valid w (encodeRow w (baseTable caps)) (preparedFactors w caps fs) := by
  induction fs with
  | nil=>trivial
  | cons f fs ih=>
    rw [preparedFactors]
    apply valid_append
    · apply ih
      · intro t ht
        exact hc t (by simp [ht])
      · intro suffix hs
        exact hrows suffix (hs.trans (List.suffix_cons f fs))
    · rw [preparedFactors_result]
      apply rowSpecs_valid
      · exact hc f (by simp)
      · exact hrows fs (List.suffix_cons f fs)
      · exact hrows (f::fs) (List.suffix_refl _)

def commonWidth (fs : List Factor) (T W : ℕ) := fs.length*(T+W)+1

theorem preparedFactors_uniform (caps : Degree) (fs : List Factor) (T W : ℕ)
    (hT : ∀ f∈fs,f.length≤2^T) (hW : ∀ f∈fs,∀ m∈f,m.2≤2^W) :
    let w:=commonWidth fs T W
    Valid w (encodeRow w (baseTable caps)) (preparedFactors w caps fs) := by
  intro w
  apply preparedFactors_valid
  · intro f hf m hm
    have hx:=hW f hf m hm
    have hl : 0<fs.length := List.length_pos_iff.mpr (by intro he;simp [he] at hf)
    have hbound : W< w := by
      unfold w commonWidth
      have h1:=Nat.mul_le_mul_right (T+W) (show 1≤fs.length by omega)
      omega
    exact hx.trans_lt (Nat.pow_lt_pow_right (by decide) hbound)
  · intro fs' hs
    have hT' : ∀ f∈fs',f.length≤2^T := fun f hf=>hT f (hs.subset hf)
    have hW' : ∀ f∈fs',∀ m∈f,m.2≤2^W := fun f hf m hm=>hW f (hs.subset hf) m hm
    have hl:=hs.length_le
    have hle : fs'.length*(T+W)+1≤w := by
      unfold w commonWidth
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hl) _
    intro p hp
    exact (coefficientDP_all_fits caps fs' T W hT' hW' p hp).trans_le
      (Nat.pow_le_pow_right (by decide) hle)

theorem actual_DP_loop (caps : Degree) (fs : List Factor) (T W : ℕ)
    (hT : ∀ f∈fs,f.length≤2^T) (hW : ∀ f∈fs,∀ m∈f,m.2≤2^W) :
    let w:=commonWidth fs T W
    let row:=encodeRow w (baseTable caps)
    let es:=preparedFactors w caps fs
    ∃ n≤price w row es,
      ConditionalTM2.Ticks (Turing.TM2.step machine) n (input w row es)
        (output w (encodeRow w (coefficientDP caps fs))) := by
  intro w row es
  obtain ⟨n,hn,ht⟩:=full_factors w row es (preparedFactors_uniform caps fs T W hT hW)
  rw [preparedFactors_result] at ht
  exact ⟨n,hn,ht⟩

end SharpSparseBases.Algorithm.Binary.FactorLoop

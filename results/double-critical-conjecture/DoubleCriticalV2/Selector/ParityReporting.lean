module

public import DoubleCriticalV2.Selector.ParityPrefixPartition
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Finite.Sigma

@[expose] public section
namespace DoubleCritical.V2.Parity

open DoubleCritical.Cube

abbrev LogicalIndex (j : ℕ) := YIndex j ⊕ (Bool × Fin j)

def flattenLogicalWord {j : ℕ} (w : LogicalWord j) : LogicalIndex j → Bool :=
  Sum.elim w.y (fun p => w.z p.1 p.2)

def logicalWordOf {j : ℕ} (w : LogicalIndex j → Bool) : LogicalWord j :=
  ⟨fun i => w (Sum.inl i),fun c i => w (Sum.inr (c,i))⟩

def flattenLogicalBox {j : ℕ} (B : LogicalBox j) : LogicalIndex j → Option Bool :=
  Sum.elim B.y (fun p => B.z p.1 p.2)

theorem logicalWord_roundtrip {j : ℕ} (w : LogicalWord j) :
    logicalWordOf (flattenLogicalWord w) = w := by
  cases w
  rfl

theorem flattenLogical_matches {j : ℕ} (B : LogicalBox j) (w : LogicalIndex j → Bool) :
    matchesGeneric (flattenLogicalBox B) w ↔ logicalMatches B (logicalWordOf w) := by
  constructor
  · intro h
    exact ⟨fun i b hb => h (Sum.inl i) b hb,
      fun c i b hb => h (Sum.inr (c,i)) b hb⟩
  · rintro ⟨hy,hz⟩ i b hb
    cases i with
    | inl i => exact hy i b hb
    | inr p => exact hz p.1 p.2 b hb

abbrev DoubledOccurrence {j : ℕ} (code : Cell j) (c : Bool) :=
  Σ o : AvoidingOccurrence code, LiftMask (flattenLogicalBox (avoidingBox code c o))

noncomputable def doubledBox {j : ℕ} (code : Cell j) (c : Bool)
    (p : DoubledOccurrence code c) : LogicalIndex j → Bool → Option Bool :=
  twinMaskBox (flattenLogicalBox (avoidingBox code c p.1)) p.2

def doubledReport {j : ℕ} {L : Type*} (C : ColorCode j L)
    (w : Twin (LogicalIndex j)) : L :=
  logicalReport C (logicalWordOf (decodeTwin w))

theorem avoidingOccurrence_finite {j : ℕ} (code : Cell j) :
    Finite (AvoidingOccurrence code) := by
  classical
  have : Fintype (Word j) := by unfold Word; infer_instance
  have : Fintype {i : Fin j // code i=none} := Fintype.ofFinite _
  have : Fintype {q : YIndex j // sliceFree code q} := Fintype.ofFinite _
  exact Finite.of_injective
    (fun o : AvoidingOccurrence code => (o.fixedZ,o.tail,o.q))
    (by
      intro s t h
      cases s
      cases t
      simp_all)

theorem doubledOccurrence_finite {j : ℕ} (code : Cell j) (c : Bool) :
    Finite (DoubledOccurrence code c) := by
  classical
  have _ := avoidingOccurrence_finite code
  unfold DoubledOccurrence
  have hfinite (o : AvoidingOccurrence code) :
      Finite (LiftMask (flattenLogicalBox (avoidingBox code c o))) := by
    unfold LiftMask
    infer_instance
  infer_instance

theorem doubledReport_prescribed {j : ℕ} {L : Type*} (C : ColorCode j L)
    (a : L) (q : LogicalIndex j) (k b : Bool) :
    ∃ w : Twin (LogicalIndex j), doubledReport C w=a ∧ w q k=b := by
  classical
  obtain ⟨x,hx⟩ := logicalReport_surjective C a
  let B : LogicalIndex j → Option Bool := fun _ => none
  let d : LiftMask B := fun _ => false
  have hm : matchesGeneric B (flattenLogicalWord x) := by
    intro i v hv
    cases hv
  have hp : allowedTwin (twinMaskBox B d) q k b := by
    intro v hv
    simp [twinMaskBox,B] at hv
  obtain ⟨hw,_,hbit⟩ := twin_lift_point B d (flattenLogicalWord x) q k b hm hp
  refine ⟨twinLiftPoint B d (flattenLogicalWord x) q k b,?_,hbit⟩
  unfold doubledReport
  rw [hw,logicalWord_roundtrip]
  exact hx

theorem doubled_avoidance_cover {j : ℕ} {L : Type*} (C : ColorCode j L)
    (a : L) (w : Twin (LogicalIndex j)) :
    doubledReport C w ≠ a ↔ ∃ p : DoubledOccurrence (C.code a) (C.color a),
      matchesTwin (doubledBox (C.code a) (C.color a) p) w := by
  classical
  constructor
  · intro hn
    obtain ⟨o,ho⟩ := (logical_avoidance_cover C a (logicalWordOf (decodeTwin w))).mp hn
    have h := (flattenLogical_matches (avoidingBox (C.code a) (C.color a) o) (decodeTwin w)).mpr ho
    obtain ⟨d,hd,_⟩ := (twin_decode_partition _ w).mp h
    exact ⟨⟨o,d⟩,hd⟩
  · rintro ⟨p,hp⟩
    have h := twin_mask_decodes _ p.2 w hp
    have hl := (flattenLogical_matches (avoidingBox (C.code a) (C.color a) p.1) (decodeTwin w)).mp h
    exact (logical_avoidance_cover C a (logicalWordOf (decodeTwin w))).mpr ⟨p.1,hl⟩

theorem doubled_private_point {j : ℕ} {L : Type*} (C : ColorCode j L)
    (a b : L) (hopp : C.color b = !C.color a)
    (p : DoubledOccurrence (C.code a) (C.color a))
    (q : LogicalIndex j) (k v : Bool)
    (hv : allowedTwin (doubledBox (C.code a) (C.color a) p) q k v) :
    ∃ w : Twin (LogicalIndex j), doubledReport C w=b ∧ w q k=v ∧
      matchesTwin (doubledBox (C.code a) (C.color a) p) w ∧
      ∀ p', matchesTwin (doubledBox (C.code a) (C.color a) p') w → p'=p := by
  classical
  let B := flattenLogicalBox (avoidingBox (C.code a) (C.color a) p.1)
  obtain ⟨x,hx,hxm,hpriv⟩ := logical_private_point C a b hopp p.1
  have hm : matchesGeneric B (flattenLogicalWord x) := by
    apply (flattenLogical_matches _ _).mpr
    rw [logicalWord_roundtrip]
    exact hxm
  let w := twinLiftPoint B p.2 (flattenLogicalWord x) q k v
  have hl := twin_lift_point B p.2 (flattenLogicalWord x) q k v hm hv
  have hw : decodeTwin w = flattenLogicalWord x := hl.1
  have hmatch : matchesTwin (doubledBox (C.code a) (C.color a) p) w := hl.2.1
  refine ⟨w,?_,hl.2.2,hmatch,?_⟩
  · unfold doubledReport
    rw [hw,logicalWord_roundtrip]
    exact hx
  · intro p' hp'
    have hs := twin_mask_decodes _ p'.2 w hp'
    have ht := (flattenLogical_matches (avoidingBox (C.code a) (C.color a) p'.1) (decodeTwin w)).mp hs
    rw [hw,logicalWord_roundtrip] at ht
    have he : p'.1=p.1 := hpriv p'.1 ht
    rcases p with ⟨o,d⟩
    rcases p' with ⟨o',d'⟩
    change o'=o at he
    subst o'
    have hd : matchesTwin
        (twinMaskBox (flattenLogicalBox (avoidingBox (C.code a) (C.color a) o)) d) w := hmatch
    have hd' : matchesTwin
        (twinMaskBox (flattenLogicalBox (avoidingBox (C.code a) (C.color a) o)) d') w := hp'
    obtain ⟨m,_,hu⟩ := (twin_decode_partition _ w).mp (twin_mask_decodes _ d w hd)
    have hh : d'=d := (hu d' hd').trans (hu d hd).symm
    subst d'
    rfl

theorem doubled_index_card (j : ℕ) :
    Fintype.card (LogicalIndex j × Bool)=6*j+2 := by
  simp [LogicalIndex,YIndex]; omega

/-- Exact physical cube dimension. Avoiding boxes retain occurrence
indices, with prescribed coordinate and private witness. -/
theorem parity_reporting_exists {L : Type*} [Fintype L] (j : ℕ) (color : L → Bool)
    (hne : ∀ c : Bool, Nonempty {a : L // color a=c})
    (hcap : ∀ c : Bool, Fintype.card {a : L // color a=c}≤2^j) :
    ∃ (report : Word (6*j+2) → L) (A : L → Type)
      (boxes : ∀ a, A a → Cell (6*j+2)),
      (∀ a, Finite (A a)) ∧
      (∀ a i b, ∃ w, report w=a ∧ w i=b) ∧
      (∀ a w, report w≠a ↔ ∃ o : A a, Matches (boxes a o) w) ∧
      (∀ a b, color b = !color a → ∀ (o : A a) (p : Fin (6*j+2)) (v : Bool),
        DoubleCritical.V2.AllowsPrescription (boxes a o) (some (p,v)) →
        ∃ w, report w=b ∧ w p=v ∧ Matches (boxes a o) w ∧
          ∀ o', Matches (boxes a o') w → o'=o) := by
  classical
  obtain ⟨C,hcolor,_⟩ := colorCode_exists j color hne hcap
  let e : Fin (6*j+2) ≃ LogicalIndex j × Bool :=
    (Fintype.equivFinOfCardEq (doubled_index_card j)).symm
  let tw (w : Word (6*j+2)) : Twin (LogicalIndex j) := fun i k => w (e.symm (i,k))
  let fw (w : Twin (LogicalIndex j)) : Word (6*j+2) := fun i => w (e i).1 (e i).2
  let box (a : L) (o : DoubledOccurrence (C.code a) (C.color a)) : Cell (6*j+2) :=
    fun i => doubledBox (C.code a) (C.color a) o (e i).1 (e i).2
  have ht (w : Twin (LogicalIndex j)) : tw (fw w)=w := by
    funext i k
    simp [tw,fw]
  have hm (a : L) (o : DoubledOccurrence (C.code a) (C.color a)) (w : Word (6*j+2)) :
      Matches (box a o) w ↔ matchesTwin (doubledBox (C.code a) (C.color a) o) (tw w) := by
    constructor
    · intro h i k b hb
      exact h (e.symm (i,k)) b (by simpa [box] using hb)
    · intro h i b hb
      have he := h (e i).1 (e i).2 b hb
      change w (e.symm ((e i).1,(e i).2))=b at he
      simpa using he
  refine ⟨fun w => doubledReport C (tw w),
    fun a => DoubledOccurrence (C.code a) (C.color a),box,
    fun a => doubledOccurrence_finite (C.code a) (C.color a),?_,?_,?_⟩
  · intro a i b
    obtain ⟨w,hw,hbit⟩ := doubledReport_prescribed C a (e i).1 (e i).2 b
    refine ⟨fw w,?_,hbit⟩
    change doubledReport C (tw (fw w)) = a
    rwa [ht]
  · intro a w
    constructor
    · intro h
      obtain ⟨o,ho⟩ := (doubled_avoidance_cover C a (tw w)).mp h
      exact ⟨o,(hm a o w).mpr ho⟩
    · rintro ⟨o,ho⟩
      exact (doubled_avoidance_cover C a (tw w)).mpr ⟨o,(hm a o w).mp ho⟩
  · intro a b hcol o p v ha
    have hcol' : C.color b = !C.color a := by rw [hcolor]; exact hcol
    have hv : allowedTwin (doubledBox (C.code a) (C.color a) o) (e p).1 (e p).2 v := ha
    obtain ⟨w,hw,hbit,hbox,hpriv⟩ := doubled_private_point C a b hcol' o (e p).1 (e p).2 v hv
    refine ⟨fw w,?_,hbit,?_,?_⟩
    · change doubledReport C (tw (fw w)) = b
      rwa [ht]
    · apply (hm a o (fw w)).mpr
      rwa [ht]
    · intro o' ho'
      have he := (hm a o' (fw w)).mp ho'
      rw [ht] at he
      exact hpriv o' he

end DoubleCritical.V2.Parity

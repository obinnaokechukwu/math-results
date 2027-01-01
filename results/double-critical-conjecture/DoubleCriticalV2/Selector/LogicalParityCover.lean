module

public import DoubleCriticalV2.Selector.ParityCorner

@[expose] public section
namespace DoubleCritical.V2.Parity

open DoubleCritical.Cube
open scoped BigOperators

/-- A two-color partition of the j-bit input cube into one subcube per
symbol of its color. The prefix splitting construction still has to
produce this data from the size bound in §3.2. -/
structure ColorCode (j : ℕ) (L : Type*) where
  color : L → Bool
  code : L → Cell j
  report : Bool → Word j → L
  report_color : ∀ c x, color (report c x) = c
  report_iff : ∀ a c x, color a = c → (report c x = a ↔ Matches (code a) x)

structure LogicalWord (j : ℕ) where
  y : YWord j
  z : Bool → Word j

def logicalReport {j : ℕ} {L : Type*} (C : ColorCode j L) (w : LogicalWord j) : L :=
  C.report (colorOf w.y) (fun i => bitXor (w.y (some i)) (w.z (colorOf w.y) i))

theorem logicalReport_color {j : ℕ} {L : Type*} (C : ColorCode j L) (w : LogicalWord j) :
    C.color (logicalReport C w) = colorOf w.y :=
  C.report_color _ _

/-- Choose z of the specified color to achieve any code word for that
color, for every fixed y of that parity. -/
theorem logicalReport_surjective {j : ℕ} {L : Type*} (C : ColorCode j L) :
    Function.Surjective (logicalReport C) := by
  classical
  intro a
  obtain ⟨x,hx⟩ := matches_exists (C.code a)
  let y : YWord j := fun i => match i with
    | none => C.color a
    | some _ => false
  have hy : colorOf y = C.color a := by
    unfold colorOf parity
    have h : (∑ i : Fin j, if y (some i) then (1 : ℕ) else 0) = 0 := by
      simp [y]
    rw [h]
    change bitXor (C.color a) false = C.color a
    cases C.color a <;> rfl
  let z : Bool → Word j := fun c i => if c=C.color a then bitXor (x i) (y (some i)) else false
  refine ⟨⟨y,z⟩,?_⟩
  unfold logicalReport
  change C.report (colorOf y) (fun i => bitXor (y (some i)) (z (colorOf y) i)) = a
  rw [hy]
  apply (C.report_iff a (C.color a) _ rfl).mpr
  intro i b hb
  have he : bitXor (y (some i)) (bitXor (x i) (y (some i))) = x i := by
    cases y (some i) <;> cases x i <;> rfl
  have he1 : bitXor (y (some i)) (z (C.color a) i) = x i := by simpa [z] using he
  exact he1.trans (hx i b hb)

structure LogicalBox (j : ℕ) where
  y : YIndex j → Option Bool
  z : Bool → Fin j → Option Bool

def logicalMatches {j : ℕ} (B : LogicalBox j) (w : LogicalWord j) : Prop :=
  YMatches B.y w.y ∧ ∀ c i b, B.z c i = some b → w.z c i = b

/-- One slice per fixed z^c and genuine frozen tail, and one occurrence
per free y-coordinate. No duplicate padding on the frozen tail. -/
structure AvoidingOccurrence {j : ℕ} (code : Cell j) where
  fixedZ : Word j
  tail : {i : Fin j // code i = none} → Bool
  q : {q : YIndex j // sliceFree code q}

noncomputable def avoidingBox {j : ℕ} (code : Cell j) (c : Bool)
    (o : AvoidingOccurrence code) : LogicalBox j := by
  classical
  exact ⟨cornerBox code (forbiddenCorner code c o.fixedZ o.tail) o.q.val,
    fun k i => if k=c then some (o.fixedZ i) else none⟩

theorem avoidingBox_frozenZ {j : ℕ} (code : Cell j) (c : Bool)
    (o : AvoidingOccurrence code) (w : LogicalWord j)
    (hm : logicalMatches (avoidingBox code c o) w) : w.z c = o.fixedZ := by
  funext i
  exact hm.2 c i (o.fixedZ i) (by simp [avoidingBox])

theorem avoidingBox_frozenTail {j : ℕ} (code : Cell j) (c : Bool)
    (o : AvoidingOccurrence code) (w : LogicalWord j)
    (hm : logicalMatches (avoidingBox code c o) w) :
    ∀ i hi, w.y (some i) = o.tail ⟨i,hi⟩ := by
  intro i hi
  have hn : ¬ sliceFree code (some i) := by simpa [sliceFree] using hi
  have hq : some i ≠ o.q.val := by
    intro he
    exact hn (he.symm ▸ o.q.property)
  have hc := corner_tail code c o.fixedZ o.tail i hi
  have hy := hm.1 (some i) (o.tail ⟨i,hi⟩)
    (by simp [avoidingBox,cornerBox,hq,hn,hc])
  exact hy

/-- Exact union of the logical avoiding boxes equals report ≠ a. -/
theorem logical_avoidance_cover {j : ℕ} {L : Type*} (C : ColorCode j L) (a : L)
    (w : LogicalWord j) :
    logicalReport C w ≠ a ↔ ∃ o : AvoidingOccurrence (C.code a),
      logicalMatches (avoidingBox (C.code a) (C.color a) o) w := by
  classical
  let c := C.color a
  let code := C.code a
  constructor
  · intro hne
    let fixedZ := w.z c
    let tail : {i : Fin j // code i = none} → Bool := fun i => w.y (some i.val)
    let k := forbiddenCorner code c fixedZ tail
    have ht : ∀ q, ¬ sliceFree code q → w.y q = k q := by
      intro q hq
      cases q with
      | none => exact (hq trivial).elim
      | some i =>
        have hi : code i = none := by by_contra h; exact hq h
        exact (corner_tail code c fixedZ tail i hi).symm
    have hk : w.y ≠ k := by
      intro he
      have h := (forbidden_corner_unique code c fixedZ tail w.y (fun _ _ => rfl)).mpr he
      apply hne
      unfold logicalReport
      rw [h.1]
      exact (C.report_iff a c _ rfl).mpr h.2
    obtain ⟨q,hq,hm⟩ := (cornerBoxes_cover_slice code k w.y ht).mp hk
    refine ⟨⟨fixedZ,tail,⟨q,hq⟩⟩,hm,?_⟩
    intro b i x hx
    by_cases hb : b=c
    · subst b
      have he : fixedZ i = x := by simpa [avoidingBox,c] using hx
      exact he
    · change (if b=c then some (fixedZ i) else none) = some x at hx
      simp [hb] at hx
  · rintro ⟨o,hm⟩ he
    have hc : colorOf w.y = c := (logicalReport_color C w).symm.trans (congrArg C.color he)
    have hz := avoidingBox_frozenZ code c o w hm
    have ht := avoidingBox_frozenTail code c o w hm
    have hcode : Matches code (fun i => bitXor (w.y (some i)) (o.fixedZ i)) := by
      unfold logicalReport at he
      rw [hc,hz] at he
      exact (C.report_iff a c _ rfl).mp he
    have hy := (forbidden_corner_unique code c o.fixedZ o.tail w.y ht).mp ⟨hc,hcode⟩
    have hbad := cornerBox_disagreement code (forbiddenCorner code c o.fixedZ o.tail)
      o.q.val w.y hm.1
    rw [hy] at hbad
    cases forbiddenCorner code c o.fixedZ o.tail o.q.val <;> simp_all

/-- Every occurrence has a private logical point reporting any opposite
color symbol. Privacy is across all slices and all disagreement positions. -/
theorem logical_private_point {j : ℕ} {L : Type*} (C : ColorCode j L) (a b : L)
    (hopp : C.color b = !C.color a) (o : AvoidingOccurrence (C.code a)) :
    ∃ w, logicalReport C w = b ∧
      logicalMatches (avoidingBox (C.code a) (C.color a) o) w ∧
      ∀ p : AvoidingOccurrence (C.code a),
        logicalMatches (avoidingBox (C.code a) (C.color a) p) w → p = o := by
  classical
  let c := C.color a
  let code := C.code a
  let corner := forbiddenCorner code c o.fixedZ o.tail
  let y := flip corner o.q.val
  have hy : colorOf y = !c := (color_flip corner o.q.val).trans
    (congrArg Bool.not (corner_color code c o.fixedZ o.tail))
  obtain ⟨x,hx⟩ := matches_exists (C.code b)
  let z : Bool → Word j := fun k i => if k=c then o.fixedZ i else bitXor (x i) (y (some i))
  let w : LogicalWord j := ⟨y,z⟩
  have hreport : logicalReport C w = b := by
    unfold logicalReport
    change C.report (colorOf y) (fun i => bitXor (y (some i)) (z (colorOf y) i)) = b
    rw [hy]
    apply (C.report_iff b (!c) _ hopp).mpr
    intro i v hv
    have hne : !c ≠ c := by cases c <;> decide
    have he : bitXor (y (some i)) (bitXor (x i) (y (some i))) = x i := by
      cases y (some i) <;> cases x i <;> rfl
    have he1 : bitXor (y (some i)) (z (!c) i) = x i := by simpa [z,hne] using he
    exact he1.trans (hx i v hv)
  have hm : logicalMatches (avoidingBox code c o) w := by
    refine ⟨cornerBox_flip code corner o.q.val,?_⟩
    intro k i v hv
    by_cases hk : k=c
    · subst k
      have he : o.fixedZ i = v := by simpa [avoidingBox] using hv
      simpa [w,z] using he
    · simp [avoidingBox,hk] at hv
  refine ⟨w,hreport,hm,?_⟩
  intro p hp
  have hZ : p.fixedZ = o.fixedZ :=
    (avoidingBox_frozenZ code c p w hp).symm.trans (avoidingBox_frozenZ code c o w hm)
  have ht : p.tail = o.tail := by
    funext i
    exact (avoidingBox_frozenTail code c p w hp i.val i.property).symm.trans
      (avoidingBox_frozenTail code c o w hm i.val i.property)
  have eqCorner : forbiddenCorner code c p.fixedZ p.tail = corner := by
    rw [hZ,ht]
  have hpq : p.q = o.q := by
    apply Subtype.ext
    by_contra hn
    have hmatch : YMatches (cornerBox code corner p.q.val) y := by
      have h := hp.1
      change YMatches (cornerBox code (forbiddenCorner code c p.fixedZ p.tail) p.q.val) y at h
      rw [eqCorner] at h
      exact h
    exact cornerBox_private code corner o.q.val p.q.val hn hmatch
  cases o
  cases p
  simp_all

end DoubleCritical.V2.Parity

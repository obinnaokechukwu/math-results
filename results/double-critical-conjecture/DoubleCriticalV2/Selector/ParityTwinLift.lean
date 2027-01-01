module

public import DoubleCriticalV2.Selector.LogicalParityCover

@[expose] public section
namespace DoubleCritical.V2.Parity

theorem xor_pair (a b : Bool) : bitXor a (bitXor b a) = b := by
  cases a <;> cases b <;> rfl

abbrev Twin (I : Type*) := I → Bool → Bool

def decodeTwin {I : Type*} (w : Twin I) : I → Bool :=
  fun i => bitXor (w i false) (w i true)

def matchesGeneric {I : Type*} (B : I → Option Bool) (x : I → Bool) : Prop :=
  ∀ i b, B i = some b → x i = b

def matchesTwin {I : Type*} (B : I → Bool → Option Bool) (w : Twin I) : Prop :=
  ∀ i k b, B i k = some b → w i k = b

/-- A lift retains one bit choice for every fixed logical position; free
logical pairs have no mask choice and hence no duplicated occurrence. -/
abbrev LiftMask {I : Type*} (B : I → Option Bool) :=
  {i : I // B i ≠ none} → Bool

def twinMaskBox {I : Type*} (B : I → Option Bool) (a : LiftMask B) :
    I → Bool → Option Bool :=
  fun i k => if h : B i = none then none else
    if k then some (bitXor ((B i).getD false) (a ⟨i,h⟩))
    else some (a ⟨i,h⟩)

theorem twin_mask_decodes {I : Type*} (B : I → Option Bool) (a : LiftMask B)
    (w : Twin I) (h : matchesTwin (twinMaskBox B a) w) :
    matchesGeneric B (decodeTwin w) := by
  intro i b hb
  let u := a ⟨i,by simp [hb]⟩
  have h0 : w i false = u := h i false _ (by simp [twinMaskBox,hb,u])
  have h1 : w i true = bitXor b u := h i true _ (by simp [twinMaskBox,hb,u])
  unfold decodeTwin
  rw [h0,h1]
  exact xor_pair u b

/-- Every physical preimage of a logical point in B chooses exactly the
first bit of every fixed pair, and so belongs to that unique mask. -/
theorem twin_decode_partition {I : Type*} (B : I → Option Bool) (w : Twin I) :
    matchesGeneric B (decodeTwin w) ↔ ∃! a : LiftMask B,
      matchesTwin (twinMaskBox B a) w := by
  constructor
  · intro h
    let a : LiftMask B := fun i => w i.val false
    have hm : matchesTwin (twinMaskBox B a) w := by
      intro i k v hv
      cases hb : B i with
      | none => simp [twinMaskBox,hb] at hv
      | some b =>
        have he : bitXor (w i false) (w i true) = b := h i b hb
        have h1 : w i true = bitXor b (w i false) := by
          cases hu : w i false <;> cases hv' : w i true <;> cases b <;>
            simp_all [bitXor,Bool.xor]
        cases k
        · simpa [twinMaskBox,hb,a] using hv
        · exact h1.trans (by simpa [twinMaskBox,hb,a] using hv)
    refine ⟨a,hm,?_⟩
    intro d hd
    funext i
    cases hi : B i.val with
    | none => exact (i.property hi).elim
    | some b =>
      have he := hd i.val false (d i) (by simp [twinMaskBox,hi])
      exact he.symm
  · rintro ⟨a,ha,_⟩
    exact twin_mask_decodes B a w ha

def allowedTwin {I : Type*} (B : I → Bool → Option Bool)
    (q : I) (k a : Bool) : Prop := ∀ b, B q k = some b → a=b

/-- In a fixed pair, the mask forces both bits. In a free pair, retain
the prescribed bit and choose its partner to give the logical sum. -/
noncomputable def twinLiftPoint {I : Type*} [DecidableEq I] (B : I → Option Bool)
    (d : LiftMask B) (x : I → Bool) (q : I) (side v : Bool) : Twin I :=
  fun i k => if h : B i = none then
    if i=q then if k=side then v else bitXor (x i) v
    else if k then x i else false
  else if k then bitXor ((B i).getD false) (d ⟨i,h⟩) else d ⟨i,h⟩

theorem twin_lift_point {I : Type*} [DecidableEq I] (B : I → Option Bool)
    (d : LiftMask B) (x : I → Bool) (q : I) (side v : Bool)
    (hx : matchesGeneric B x) (hv : allowedTwin (twinMaskBox B d) q side v) :
    let w := twinLiftPoint B d x q side v
    decodeTwin w = x ∧ matchesTwin (twinMaskBox B d) w ∧ w q side = v := by
  classical
  let w := twinLiftPoint B d x q side v
  have hd : decodeTwin w = x := by
    funext i
    cases hb : B i with
    | some b =>
      have he := hx i b hb
      change bitXor (w i false) (w i true) = x i
      simpa [w,twinLiftPoint,hb,he] using xor_pair
        (d ⟨i,by simp [hb]⟩) b
    | none =>
      by_cases hi : i=q
      · subst i
        cases side <;> cases hxq : x q <;> cases v <;>
          simp [decodeTwin,w,twinLiftPoint,hb,hxq,bitXor,Bool.xor]
      · cases hxi : x i <;> simp [decodeTwin,w,twinLiftPoint,hb,hi,hxi,bitXor,Bool.xor]
  have hm : matchesTwin (twinMaskBox B d) w := by
    intro i k b hb
    cases hi : B i with
    | none => simp [twinMaskBox,hi] at hb
    | some c =>
      cases k <;> simpa [twinMaskBox,w,twinLiftPoint,hi] using hb
  have hw : w q side = v := by
    cases hq : B q with
    | none => simp [w,twinLiftPoint,hq]
    | some b =>
      cases side
      · have he := hv (d ⟨q,by simp [hq]⟩) (by simp [twinMaskBox,hq])
        simpa [w,twinLiftPoint,hq] using he.symm
      · have he := hv (bitXor b (d ⟨q,by simp [hq]⟩)) (by simp [twinMaskBox,hq])
        simpa [w,twinLiftPoint,hq] using he.symm
  exact ⟨hd,hm,hw⟩

end DoubleCritical.V2.Parity

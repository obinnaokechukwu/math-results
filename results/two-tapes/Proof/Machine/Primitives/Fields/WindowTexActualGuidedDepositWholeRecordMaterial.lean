module
public import WindowTexActualEndpointDepositPrefixPosesMaterial
public import WindowTexOriginalDirectActualAViewRun
public import WindowTexOriginalDirectDepositActuallyAuthorsRecordLeft
public import WindowTexActualEpochRecordLeftGuideLens
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual data observed from the selected old donor A word through
the proven physical radix view; not an extra write or a new field. -/
def texActualGuidedDepositDataMaterial {p h : Nat} (hp : 0<p)
    (w : Fin (2*TexOriginalDirectDonorA p h)) : Fin p :=
  stationaryTaggedSlotData hp (texOriginalDirectEndpointOld
    (texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp w))

/-- The literal original record-left-authoring physical deposit, now
retaining all real scan positions and whole B exterior, and reporting
the actual observed record data. Actual endpoint measurements, actual
A-view projection and actual prefix chart discharge the guide author
premises. No assumed completed segment or invented old field alias. -/
theorem texActualGuidedDepositWholeRecordMaterial {p h b r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (hg : 0<r) (c : Configuration 2 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b))
    (Aj C : Int) (m : Nat) (entry : c.state=0) (atA : c.headA=Aj) (atB : c.headB=C)
    (endChart : ∀ i≤4*m,stationarySlotPayload (by decide : 0<2) (c.tapeA (Aj+Int.ofNat i))=
      (if i=4*m then (1 : Fin 2) else 0))
    (ownsA ownsB writeB : Int → Prop) (grantA : ∀ i≤4*m,ownsA (Aj+Int.ofNat i))
    (grantB : ∀ i≤4*m,ownsB (C+Int.ofNat i) ∧ writeB (C+Int.ofNat i))
    (slotLow : Fin (2*TexOriginalDirectDonorA p h) → Bool)
    (lowChart : ∀ i≤4*m,slotLow (c.tapeA (Aj+Int.ofNat i))=decide (i=0)) :
    let gv := texEpochRecordGuidePos hg
    let view := texOriginalDirectActualAFieldOrder (h:=TexChildHeaderAlphabet h) hp
    let copy := texOriginalDirectEndpointDepositTable (h:=2*TexChildHeaderAlphabet h) hp hd hh hr
    let body := texOriginalDirectAViewTable view copy
    let put := fun (w : Fin (TexEpochRecordGuideSize r)) (f : Bool) =>
      stationarySlotWord (if f then (1 : Fin 2) else 0) (stationarySlotOld (by decide : 0<2) w)
    let T := texOriginalDirectDepositLeftPlane gv body slotLow put
    let R := run T c
    let n := 4*m+1
    let x := R n
    let raw := fun w : Fin (TexEpochRecordGuideSize r*TexOriginalSharedFrameB p b) =>
      unitRulerOld hd (unitRulerOld hh (unitRulerOld hr (stationarySlotOld gv w)))
    (∀ t<n,(R t).state≠1) ∧ x.state=1 ∧ x.headA=Aj+Int.ofNat (4*m) ∧ x.headB=C+Int.ofNat (4*m) ∧
    (∀ t≤n,(R t).tapeA=c.tapeA ∧ ownsA (R t).headA ∧ ownsB (R t).headB) ∧
    (∀ i≤4*m,texEpochRecordLeftRead hg (x.tapeB (C+Int.ofNat i))=decide (i=0)) ∧
    (∀ t≤n,∀ z,texEpochRecordGuideRead hg ((R t).tapeB z)=texEpochRecordGuideRead hg (c.tapeB z)) ∧
    (∀ z,(∀ i≤4*m,z≠C+Int.ofNat i)→texEpochRecordLeftRead hg (x.tapeB z)=texEpochRecordLeftRead hg (c.tapeB z)) ∧
    (∀ z,(∀ i≤4*m,z≠C+Int.ofNat i)→x.tapeB z=c.tapeB z) ∧
    (∀ i≤4*m,stationaryTaggedSlotData hp (raw (x.tapeB (C+Int.ofNat i)))=
      texActualGuidedDepositDataMaterial hp (c.tapeA (Aj+Int.ofNat i))) ∧
    (∀ t,texOriginalFixedGuidePlaneOldProject gv (R t)=
      run body (texOriginalFixedGuidePlaneOldProject gv c) t) := by
  intro gv view copy body put T R n x raw
  let rawCfg := texOriginalFixedGuidePlaneOldProject gv c
  let input := texOriginalDirectAViewConfiguration view rawCfg
  let Q := run copy input
  let plain := run body rawCfg
  have ends (i : Nat) (cap : i≤4*m) :
      texOriginalDirectEndpointBit (input.tapeA (Aj+Int.ofNat i))=(if i=4*m then (1 : Fin 2) else 0) :=
    (texOriginalDirectActualAFieldOrderEndpoint hp (c.tapeA (Aj+Int.ofNat i))).trans (endChart i cap)
  obtain ⟨early,done,hA,hB,held,words,_,_⟩ :=
    texOriginalDirectEndpointDepositMeasured hp hd hh hr input Aj C m entry atA atB ends
      ownsA ownsB writeB grantA grantB
  have poses := texActualEndpointDepositPrefixPosesMaterial hp hd hh hr input Aj C m entry atA atB ends
    ownsA ownsB writeB grantA grantB
  have plainEq (t : Nat) : texOriginalDirectAViewConfiguration view (plain t)=Q t :=
    texOriginalDirectAViewRun view copy rawCfg t
  have current (t : Nat) : texOriginalFixedGuidePlaneOldProject gv (R t)=plain t :=
    texOriginalDirectDepositLeftPlaneRun gv body slotLow put c t
  have both (t : Nat) : texOriginalDirectAViewConfiguration view
      (texOriginalFixedGuidePlaneOldProject gv (R t))=Q t :=
    (congrArg (texOriginalDirectAViewConfiguration view) (current t)).trans (plainEq t)
  have positions (t : Nat) (cap : t<n) :
      (plain t).state=0 ∧ (plain t).headA=Aj+Int.ofNat t ∧
      (plain t).headB=C+Int.ofNat t ∧ (plain t).tapeA=c.tapeA := by
    have atMin : min t (n-1)=t := Nat.min_eq_left (by dsimp [n] at cap ⊢; omega)
    have pa := (congrArg Configuration.headA (plainEq t)).trans (poses t (Nat.le_of_lt cap)).1
    have pb := (congrArg Configuration.headB (plainEq t)).trans (poses t (Nat.le_of_lt cap)).2
    change (plain t).headA=Aj+Int.ofNat (min t (n-1)) at pa
    change (plain t).headB=C+Int.ofNat (min t (n-1)) at pb
    rw [atMin] at pa pb
    refine ⟨(congrArg Configuration.state (plainEq t)).trans (early t cap),pa,pb,?_⟩
    funext z
    apply view.injective
    exact (congrArg (fun cfg=>cfg.tapeA z) (plainEq t)).trans
      (congrFun (held t (Nat.le_of_lt cap)).1 z)
  let read := fun w : Fin (TexEpochRecordGuideSize r)=>decide (stationarySlotPayload (by decide : 0<2) w=(1 : Fin 2))
  let guide := fun w : Fin (TexEpochRecordGuideSize r)=>stationarySlotOld (by decide : 0<2) w
  let other := fun w : Fin (TexEpochRecordGuideSize r)=>stationarySlotWord (0 : Fin 2) (guide w)
  have readPut (w : Fin (TexEpochRecordGuideSize r)) (f : Bool) : read (put w f)=f := by
    change decide (stationarySlotPayload (by decide : 0<2)
      (stationarySlotWord (if f then (1 : Fin 2) else 0) (guide w))=(1 : Fin 2))=f
    rw [stationarySlotPayload_word]
    cases f <;> decide
  have keep (w : Fin (TexEpochRecordGuideSize r)) (f : Bool) : other (put w f)=other w := by
    have h : guide (put w f)=guide w := stationarySlotOld_word (by decide) _ _
    exact congrArg (stationarySlotWord (0 : Fin 2)) h
  obtain ⟨newLeft,unchangedGuide,exteriorLeft⟩ :=
    texOriginalDirectDepositActuallyAuthorsRecordLeft gv body slotLow put read readPut other keep c Aj C n
      (fun i cap=>lowChart i (by change i<4*m+1 at cap; omega)) positions
  have whole (t : Nat) (cap : t≤n) :
      ∀ z,(∀ i<t,z≠C+Int.ofNat i)→(R t).tapeB z=c.tapeB z := by
    induction t with
    | zero => intro z _; rfl
    | succ t ih =>
      have small : t<n := Nat.lt_of_succ_le cap
      have posB : (R t).headB=C+Int.ofNat t :=
        (congrArg Configuration.headB (current t)).trans (positions t small).2.2.1
      intro z off
      have away : z≠(R t).headB := by rw [posB]; exact off t (Nat.lt_succ_self _)
      change (step T (R t)).tapeB z=c.tapeB z
      unfold step
      dsimp only
      rw [overwrite,ite_eq_right away]
      exact ih (Nat.le_of_lt small) z (fun i hi=>off i (by omega))
  refine ⟨?_,(congrArg Configuration.state (both n)).trans done,
    (congrArg Configuration.headA (both n)).trans hA,(congrArg Configuration.headB (both n)).trans hB,
    ?_,?_,?_,?_,?_,?_,current⟩
  · intro t cap bad
    have st : (R t).state=0 := (congrArg Configuration.state (both t)).trans (early t cap)
    rw [st] at bad
    exact (by decide : (0 : Fin 2)≠1) bad
  · intro t cap
    obtain ⟨a,b1,b2,_⟩ := held t cap
    have pa : (R t).headA=(Q t).headA := congrArg Configuration.headA (both t)
    have pb : (R t).headB=(Q t).headB := congrArg Configuration.headB (both t)
    refine ⟨?_,pa.symm ▸ b1,pb.symm ▸ b2⟩
    funext z
    apply view.injective
    exact (congrArg (fun cfg=>cfg.tapeA z) (both t)).trans (congrFun a z)
  · intro i cap
    exact newLeft i (by change i<4*m+1; omega)
  · intro t cap z
    have same := unchangedGuide t cap z
    have decoded := congrArg (stationarySlotOld (by decide : 0<2)) same
    change stationarySlotOld (by decide : 0<2)
        (stationarySlotWord (0 : Fin 2) (guide (stationarySlotPayload gv ((R t).tapeB z))))=
      stationarySlotOld (by decide : 0<2)
        (stationarySlotWord (0 : Fin 2) (guide (stationarySlotPayload gv (c.tapeB z)))) at decoded
    rw [stationarySlotOld_word,stationarySlotOld_word] at decoded
    exact decoded
  · intro z away
    exact congrArg read (exteriorLeft z (fun i cap=>away i (by change i<4*m+1 at cap; omega)))
  · intro z away
    exact whole n (Nat.le_refl _) z (fun i cap=>away i (by change i<4*m+1 at cap; omega))
  · intro i cap
    let addr := C+Int.ofNat i
    have old : stationarySlotOld gv ((R n).tapeB addr)=(Q n).tapeB addr :=
      congrArg (fun cfg=>cfg.tapeB addr) (both n)
    have eq : raw ((R n).tapeB addr)=
        unitRulerOld hd (unitRulerOld hh (unitRulerOld hr ((Q n).tapeB addr))) :=
      congrArg (fun w=>unitRulerOld hd (unitRulerOld hh (unitRulerOld hr w))) old
    change stationaryTaggedSlotData hp (raw ((R n).tapeB addr))=_
    rw [eq]
    exact (words i cap).1

end TwoTapes.Physical.Preparation

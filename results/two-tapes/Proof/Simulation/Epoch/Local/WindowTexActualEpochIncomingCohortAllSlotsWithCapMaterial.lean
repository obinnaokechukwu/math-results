module
public import WindowTexActualEpochIncomingCohortRows
public import WindowTexActualEpochIncomingTemplateFields
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- One actual ordinary cohort iteration. The full-slot high
observer is a genuine protectedHeld navigation field independent of
the incoming scratch tuple. The template controls only source
movement; the physically reached slot high determines the tail.
The final paid right row reaches the next slot origin in the same
five-mode loop; no parameter b occurs in the table. -/
theorem texEpochActualIncomingCohortOneSlotWithCapMaterial {p h b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (gr : 0<r)
    (cap slotHigh : Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (highFactors : ∀ x y,texEpochIncomingTemplateBody hp x=texEpochIncomingTemplateBody hp y →
      slotHigh x=slotHigh y)
    (filler : Fin g) (reverse : Bool)
    (c : Configuration 5 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*(TexOriginalSharedFrameB p b)))
    (m used width : Nat) (mp : 0<m) (fit : used≤m) (room : m≤width) (entry : c.state=0)
    (ordinary : texEpochIncomingTemplateStop hp (c.tapeA c.headA)=false)
    (template : ∀ i<m,let x:=c.tapeA (c.headA+Int.ofNat i)
      texEpochIncomingTemplatePrefix hp E lane x=decide (i<used) ∧
      cap x=decide (i+1=m))
    (whole : ∀ i<width,slotHigh (c.tapeA (c.headA+Int.ofNat i))=decide (i+1=width))
    (ownsA ownsB writeA : Int→Prop)
    (leaseA : ∀ i≤width,ownsA (c.headA+Int.ofNat i))
    (scratch : ∀ i<m,writeA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤used,ownsB (texWindowTemplateBAddress reverse c.headB i)) :
    let prefRead := texEpochIncomingTemplatePrefix hp E lane
    let sentinel := texEpochIncomingTemplateStop hp
    let T := texEpochIncomingCohortTable hp hd hh hr E lane gr prefRead cap slotHigh sentinel filler reverse
    let raw := texEpochAssignIncomingLaneTable hp hd hh hr E lane gr prefRead cap filler reverse
    let r0 := texEpochCohortView c
    let mid := run raw r0 m
    let u := width-m+1
    let paid := 1+m+u+1
    let y := run T c paid
    (∀ t<paid,(run T c t).state≠(4:Fin 5)) ∧
    y=⟨0,mid.tapeA,c.tapeB,c.headA+Int.ofNat width,texWindowTemplateBAddress reverse c.headB used⟩ ∧
    (∀ t≤paid,ownsA (run T c t).headA ∧ ownsB (run T c t).headB) ∧
    (∀ i<m,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat i)) lane=
      if i<used then
        ((texSharedWindowLaneWord hp hd hh hr E
          (stationarySlotOld (texEpochRecordGuidePos gr)
            (c.tapeB (texWindowTemplateBAddress reverse c.headB i))) lane).1,true)
      else (filler,false)) ∧
    (∀ z,(∀ i<m,z≠c.headA+Int.ofNat i) → y.tapeA z=c.tapeA z) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) j=
      texEpochIncomingSlotDatum hp E (c.tapeA z) j) := by
  intro prefRead sentinel T raw r0 mid u paid y
  have echo {z : Nat} (w : Int→Fin z) (i : Int) : overwrite w i (w i)=w := by
    funext j
    by_cases h : j=i <;> simp [overwrite,h]
  have activate : run T c 1=texEpochCohortEmbed r0 1 2 := by
    change step T c=_
    unfold step T texEpochIncomingCohortTable texEpochCohortEmbed
    dsimp only [r0,texEpochCohortView]
    rw [entry]
    simp [sentinel,ordinary,echo,Motion.delta]
  have aScratch (i : Nat) (ht : i<m) : ownsA (r0.headA+Int.ofNat i) ∧ writeA (r0.headA+Int.ofNat i) :=
    ⟨leaseA i (ht.le.trans room),scratch i ht⟩
  obtain ⟨frames,datum,protectedHeld,other⟩ :=
    texEpochAssignIncomingLaneMeasured hp hd hh hr E lane gr prefRead cap filler reverse r0
      m used mp fit rfl template ownsA ownsB writeA aScratch leaseB
  have early (t : Nat) (ht : t<m) : (run raw r0 t).state=0 :=
    (frames t ht.le).1.trans (ite_eq_right (Nat.ne_of_lt ht))
  have firstPhase (t : Nat) (ht : t≤m) : run T c (1+t)=texEpochCohortEmbed (run raw r0 t) 1 2 := by
    rw [←texEpochCohortRunAppend T c 1 t,activate]
    exact texEpochCohortAssignmentReplay hp hd hh hr E lane gr prefRead cap slotHigh sentinel filler reverse r0 m early t ht
  obtain ⟨mode,atA,atB,heldB,_,_,_,outside⟩ := frames m (Nat.le_refl _)
  rw [ite_eq_left rfl] at mode
  rw [Nat.min_eq_right (Nat.sub_le _ _)] at atA
  rw [Nat.min_eq_right fit] at atB
  let tailSeed : Configuration 2 _ _ := ⟨0,mid.tapeA,mid.tapeB,mid.headA,mid.headB⟩
  let tail := signedRulerDriveTable (b:=TexEpochRecordGuideSize r*(TexOriginalSharedFrameB p b)) slotHigh .right .stay false
  have up : 0<u := by dsimp [u]; omega
  have tailAddress (i : Nat) : signedRulerAddress mid.headA .right i=
      c.headA+Int.ofNat (m-1+i) := by
    rw [atA]
    change signedRulerAddress (c.headA+Int.ofNat (m-1)) .right i=_
    simp only [signedRulerAddress,Motion.delta,Int.one_mul,Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
  have tailChart (i : Nat) (hi : i<u) :
      slotHigh (tailSeed.tapeA (signedRulerAddress tailSeed.headA .right i))=decide (i+1=u) := by
    have index : m-1+i<width := by dsimp [u] at hi; omega
    have eq : (m-1+i+1=width)↔i+1=u := by dsimp [u]; omega
    change slotHigh (mid.tapeA (signedRulerAddress mid.headA .right i))=_
    rw [tailAddress]
    have rawHeld : texEpochIncomingSlotProtected hp (mid.tapeA (c.headA+Int.ofNat (m-1+i)))=
      texEpochIncomingSlotProtected hp (c.tapeA (c.headA+Int.ofNat (m-1+i))) :=
      protectedHeld m (Nat.le_refl _) (c.headA+Int.ofNat (m-1+i))
    have bodyHeld:=congrArg Prod.fst rawHeld
    exact (highFactors _ _ bodyHeld).trans ((whole (m-1+i) index).trans (decide_eq_decide.mpr eq))
  have tailA (i : Nat) (hi : i<u) : ownsA (signedRulerAddress tailSeed.headA .right i) := by
    change ownsA (signedRulerAddress mid.headA .right i)
    rw [tailAddress]
    exact leaseA _ (by dsimp [u] at hi; omega)
  have tailB (i : Nat) (_ : i≤(if false then u else u-1)) : ownsB (signedRulerAddress tailSeed.headB .stay i) := by
    change ownsB (signedRulerAddress mid.headB .stay i)
    rw [atB]
    change ownsB (signedRulerAddress (texWindowTemplateBAddress reverse c.headB used) .stay i)
    simpa [signedRulerAddress,Motion.delta] using leaseB used (Nat.le_refl _)
  obtain ⟨tailEarly,tailEnd,tailVisits⟩ := signedRulerDriveRun slotHigh .right .stay false tailSeed
    u up rfl tailChart ownsA ownsB tailA tailB
  have tailStart : run T c (1+m)=texEpochCohortEmbed tailSeed 2 3 := by
    rw [firstPhase m (Nat.le_refl _)]
    unfold texEpochCohortEmbed
    dsimp only [tailSeed]
    rw [show mid.state=1 from mode]
    rfl
  have tailMode (i : Nat) (hi : i<u) : (run tail tailSeed i).state=0 := congrArg Configuration.state (tailEarly i hi)
  have secondPhase (i : Nat) (hi : i≤u) :
      run T c (1+m+i)=texEpochCohortEmbed (run tail tailSeed i) 2 3 := by
    rw [←texEpochCohortRunAppend T c (1+m) i,tailStart]
    exact texEpochCohortTailReplay hp hd hh hr E lane gr prefRead cap slotHigh sentinel filler reverse tailSeed u tailMode i hi
  have tailPose : run tail tailSeed u=⟨1,mid.tapeA,c.tapeB,c.headA+Int.ofNat (width-1),
      texWindowTemplateBAddress reverse c.headB used⟩ := by
    have addr : m-1+(u-1)=width-1 := by dsimp [u]; omega
    rw [tailEnd]
    change (⟨1,mid.tapeA,mid.tapeB,signedRulerAddress mid.headA .right (u-1),
      signedRulerAddress mid.headB .stay (u-1)⟩ : Configuration 2 _ _)=_
    rw [tailAddress,atB,heldB,addr]
    change (⟨1,mid.tapeA,c.tapeB,c.headA+Int.ofNat (width-1),
      signedRulerAddress (texWindowTemplateBAddress reverse c.headB used) .stay (u-1)⟩ : Configuration 2 _ _)=_
    simp [signedRulerAddress,Motion.delta]
  have final : y=⟨0,mid.tapeA,c.tapeB,c.headA+Int.ofNat width,texWindowTemplateBAddress reverse c.headB used⟩ := by
    change step T (run T c (1+m+u))=_
    rw [secondPhase u (Nat.le_refl _),tailPose]
    let v : Configuration 5 _ _ := ⟨3,mid.tapeA,c.tapeB,c.headA+Int.ofNat (width-1),
      texWindowTemplateBAddress reverse c.headB used⟩
    change step T v=_
    have row : T v.state (v.tapeA v.headA) (v.tapeB v.headB)=
      ⟨0,v.tapeA v.headA,v.tapeB v.headB,.right,.stay⟩ := rfl
    unfold step
    rw [row]
    dsimp only
    rw [echo,echo]
    simp only [Motion.delta,Int.add_zero]
    have widthEq : width-1+1=width := by omega
    change (⟨0,mid.tapeA,c.tapeB,c.headA+Int.ofNat (width-1)+1,
      texWindowTemplateBAddress reverse c.headB used⟩ : Configuration 5 _ _)=_
    have h : c.headA+Int.ofNat (width-1)+1=c.headA+Int.ofNat width := by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [h]
  refine ⟨?_,final,?_,?_,?_,?_,?_⟩
  · intro t ht bad
    by_cases initial : t=0
    · subst t; exact (by decide : (0:Fin 5)≠4) (entry.symm.trans bad)
    · by_cases during : t≤1+m
      · have eq : 1+(t-1)=t := by omega
        rw [←eq,firstPhase (t-1) (by omega)] at bad
        unfold texEpochCohortEmbed at bad
        split at bad
        · exact (by decide : (1:Fin 5)≠4) bad
        · exact (by decide : (2:Fin 5)≠4) bad
      · have eq : 1+m+(t-(1+m))=t := by omega
        rw [←eq,secondPhase (t-(1+m)) (by dsimp [paid] at ht; omega)] at bad
        unfold texEpochCohortEmbed at bad
        split at bad
        · exact (by decide : (2:Fin 5)≠4) bad
        · exact (by decide : (3:Fin 5)≠4) bad
  · intro t ht
    by_cases initial : t=0
    · subst t
      change ownsA c.headA ∧ ownsB c.headB
      exact ⟨by simpa using leaseA 0 (Nat.zero_le _),by
        have h:=leaseB 0 (Nat.zero_le _)
        cases reverse <;> simpa [texWindowTemplateBAddress] using h⟩
    · by_cases during : t≤1+m
      · rw [←show 1+(t-1)=t by omega,firstPhase (t-1) (by omega)]
        exact ⟨(frames (t-1) (by omega)).2.2.2.2.1,(frames (t-1) (by omega)).2.2.2.2.2.1⟩
      · by_cases tailLive : t≤1+m+u
        · rw [←show 1+m+(t-(1+m))=t by omega,secondPhase (t-(1+m)) (by omega)]
          exact tailVisits (t-(1+m)) (by omega)
        · have eq : t=paid := by dsimp [paid] at *; omega
          rw [eq]
          change ownsA y.headA ∧ ownsB y.headB
          rw [final]
          exact ⟨leaseA width (Nat.le_refl _),leaseB used (Nat.le_refl _)⟩
  · intro i hi
    rw [final]
    exact datum i hi
  · intro z off
    rw [final]
    exact outside z off
  · intro z
    rw [final]
    exact protectedHeld m (Nat.le_refl _) z
  · intro j ne z
    rw [final]
    exact other m (Nat.le_refl _) j ne z

end TwoTapes.Physical.Preparation

namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Actual same fixed five-state cohort run through every ordinary
slot and then its already authored last-child sentinel. The
number of slots is a proof index; the physical table never reads
that number. All future slot words remain raw-identical until
their own measured physical iteration. The true signed source
is contiguous and each ordinary slot gets its actually assigned
symbols, including zero-length inputs. -/
theorem texEpochActualIncomingCohortAllSlotsWithCapMaterial {p h b k g r : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b)))) (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (E : Fin p≃TexOriginalLogicalRecord k g) (lane : Fin k) (gr : 0<r)
    (cap slotHigh : Fin (2*TexOriginalDirectDonorA p h)→Bool)
    (highFactors : ∀ x y,texEpochIncomingTemplateBody hp x=texEpochIncomingTemplateBody hp y → slotHigh x=slotHigh y)
    (filler : Fin g) (reverse : Bool)
    (c : Configuration 5 (2*TexOriginalDirectDonorA p h) (TexEpochRecordGuideSize r*(TexOriginalSharedFrameB p b)))
    (m used width N : Nat) (mp : 0<m) (fit : used≤m) (room : m≤width) (entry : c.state=0)
    (sentinels : ∀ j≤N,texEpochIncomingTemplateStop hp (c.tapeA (c.headA+Int.ofNat (j*width)))=decide (j=N))
    (templates : ∀ j<N,∀ i<m,let x:=c.tapeA (c.headA+Int.ofNat (j*width+i))
      texEpochIncomingTemplatePrefix hp E lane x=decide (i<used) ∧
      cap x=decide (i+1=m))
    (whole : ∀ j<N,∀ i<width,slotHigh (c.tapeA (c.headA+Int.ofNat (j*width+i)))=decide (i+1=width))
    (ownsA ownsB writeA : Int→Prop)
    (leaseA : ∀ i≤N*width,ownsA (c.headA+Int.ofNat i))
    (scratch : ∀ j<N,∀ i<m,writeA (c.headA+Int.ofNat (j*width+i)))
    (leaseB : ∀ i≤N*used,ownsB (texWindowTemplateBAddress reverse c.headB i)) :
    let prefRead := texEpochIncomingTemplatePrefix hp E lane
    let sentinel := texEpochIncomingTemplateStop hp
    let T := texEpochIncomingCohortTable hp hd hh hr E lane gr prefRead cap slotHigh sentinel filler reverse
    let paid := N*(width+3)+1
    let y := run T c paid
    (∀ t<paid,(run T c t).state≠(4:Fin 5)) ∧
    y.state=4 ∧ y.headA=c.headA+Int.ofNat (N*width) ∧
    y.headB=texWindowTemplateBAddress reverse c.headB (N*used) ∧ y.tapeB=c.tapeB ∧
    (∀ j<N,∀ i<m,texEpochIncomingSlotDatum hp E (y.tapeA (c.headA+Int.ofNat (j*width+i))) lane=
      if i<used then
        ((texSharedWindowLaneWord hp hd hh hr E
          (stationarySlotOld (texEpochRecordGuidePos gr) (c.tapeB
            (texWindowTemplateBAddress reverse c.headB (j*used+i)))) lane).1,true)
      else (filler,false)) ∧
    (∀ t≤paid,ownsA (run T c t).headA ∧ ownsB (run T c t).headB) ∧
    (∀ z,texEpochIncomingSlotProtected hp (y.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ j≠lane,∀ z,texEpochIncomingSlotDatum hp E (y.tapeA z) j=texEpochIncomingSlotDatum hp E (c.tapeA z) j) := by
  intro prefRead sentinel T paid y
  let per := width+3
  let B := texWindowTemplateBAddress reverse c.headB
  let A := fun j:Nat=>c.headA+Int.ofNat (j*width)
  let V := fun j i=>if i<used then
    ((texSharedWindowLaneWord hp hd hh hr E
      (stationarySlotOld (texEpochRecordGuidePos gr) (c.tapeB (B (j*used+i)))) lane).1,true)
    else (filler,false)
  have widthPos : 0<width := mp.trans_le room
  have bZero : B 0=c.headB := by cases reverse <;> simp [B,texWindowTemplateBAddress]
  have bCompose (x i : Nat) : texWindowTemplateBAddress reverse (B x) i=B (x+i) := by
    cases reverse <;> simp [B,texWindowTemplateBAddress,Int.ofNat_eq_natCast] <;> omega
  let inv (j : Nat) : Prop :=
    let x:=run T c (j*per)
    x.state=0 ∧ x.headA=A j ∧ x.headB=B (j*used) ∧ x.tapeB=c.tapeB ∧
    (∀ z,A j≤z→x.tapeA z=c.tapeA z) ∧
    (∀ l<j,∀ i<m,texEpochIncomingSlotDatum hp E (x.tapeA (A l+Int.ofNat i)) lane=V l i) ∧
    (∀ t≤j*per,(run T c t).state≠(4:Fin 5) ∧ ownsA (run T c t).headA ∧ ownsB (run T c t).headB) ∧
    (∀ z,texEpochIncomingSlotProtected hp (x.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
    (∀ l≠lane,∀ z,texEpochIncomingSlotDatum hp E (x.tapeA z) l=texEpochIncomingSlotDatum hp E (c.tapeA z) l)
  have stepInv (j : Nat) (hj : j<N) (prior : inv j) : inv (j+1) := by
    let x:=run T c (j*per)
    obtain ⟨mode,atA,atB,heldB,future,assigned,oldVisits,oldProtected,oldOther⟩ := prior
    have addr (i : Nat) : x.headA+Int.ofNat i=c.headA+Int.ofNat (j*width+i) := by
      rw [atA]
      change c.headA+Int.ofNat (j*width)+Int.ofNat i=_
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
    have unmodified (i : Nat) : x.tapeA (x.headA+Int.ofNat i)=c.tapeA (x.headA+Int.ofNat i) := by
      apply future
      rw [atA]
      exact le_add_of_nonneg_right (Int.ofNat_le.mpr (Nat.zero_le _))
    have ordinary : sentinel (x.tapeA x.headA)=false := by
      have f:=future x.headA (by rw [atA])
      rw [f,atA]
      exact (sentinels j hj.le).trans (decide_eq_false (Nat.ne_of_lt hj))
    have slotTemplate (i : Nat) (hi : i<m) :
        let w:=x.tapeA (x.headA+Int.ofNat i)
        prefRead w=decide (i<used) ∧ cap w=decide (i+1=m) := by
      rw [unmodified i,addr i]
      exact templates j hj i hi
    have slotWhole (i : Nat) (hi : i<width) :
        slotHigh (x.tapeA (x.headA+Int.ofNat i))=decide (i+1=width) := by
      rw [unmodified i,addr i]
      exact whole j hj i hi
    have aLease (i : Nat) (hi : i≤width) : ownsA (x.headA+Int.ofNat i) := by
      rw [addr]
      apply leaseA
      have bound := Nat.mul_le_mul_right width (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul j width] at bound
      omega
    have slotScratch (i : Nat) (hi : i<m) : writeA (x.headA+Int.ofNat i) := by
      rw [addr]; exact scratch j hj i hi
    have bLease (i : Nat) (hi : i≤used) : ownsB (texWindowTemplateBAddress reverse x.headB i) := by
      rw [atB,bCompose]
      apply leaseB
      have bound := Nat.mul_le_mul_right used (Nat.succ_le_of_lt hj)
      rw [Nat.succ_mul j used] at bound
      omega
    obtain ⟨early,pose,visits,ink,outside,keep,other⟩ :=
      texEpochActualIncomingCohortOneSlotWithCapMaterial hp hd hh hr E lane gr cap slotHigh highFactors filler reverse
        x m used width mp fit room mode ordinary slotTemplate slotWhole ownsA ownsB writeA aLease slotScratch bLease
    have bill : 1+m+(width-m+1)+1=per := by dsimp [per]; omega
    let next:=run T x per
    have real : run T c ((j+1)*per)=next := by
      rw [Nat.succ_mul j per]
      exact (texEpochCohortRunAppend T c (j*per) per).symm
    have nextPose : next=⟨0,next.tapeA,c.tapeB,A (j+1),B ((j+1)*used)⟩ := by
      have rawPose := pose
      rw [bill] at rawPose
      change next=_ at rawPose
      have aNext : x.headA+Int.ofNat width=A (j+1) := by
        rw [addr]
        change c.headA+Int.ofNat (j*width+width)=c.headA+Int.ofNat ((j+1)*width)
        rw [Nat.succ_mul j width]
      have bNext : texWindowTemplateBAddress reverse x.headB used=B ((j+1)*used) := by
        rw [atB,bCompose,Nat.succ_mul j used]
      have heldNext := congrArg (fun d : Configuration 5 _ _=>d.tapeA) rawPose
      nth_rw 1 [rawPose]
      rw [heldNext,heldB,aNext,bNext]
    have futureNext (z : Int) (hz : A (j+1)≤z) : next.tapeA z=c.tapeA z := by
      have off (i : Nat) (hi : i<m) : z≠x.headA+Int.ofNat i := by
        rw [addr]
        have cap : j*width+i<(j+1)*width := by
          rw [Nat.succ_mul j width]
          omega
        have h : c.headA+Int.ofNat (j*width+i)<A (j+1) :=
          Int.add_lt_add_left (Int.ofNat_lt.mpr cap) c.headA
        exact ne_of_gt (h.trans_le hz)
      have previous : A j≤z := by
        have cap : j*width≤(j+1)*width := Nat.mul_le_mul_right width (Nat.le_succ _)
        have h : A j≤A (j+1) := Int.add_le_add_left (Int.ofNat_le.mpr cap) c.headA
        exact h.trans hz
      have held := outside z off
      rw [bill] at held
      exact held.trans (future z previous)
    have inkNext (l : Nat) (hl : l<j+1) (i : Nat) (hi : i<m) :
        texEpochIncomingSlotDatum hp E (next.tapeA (A l+Int.ofNat i)) lane=V l i := by
      by_cases earlier : l<j
      · have lm := Nat.mul_le_mul_right width (Nat.succ_le_of_lt earlier)
        rw [Nat.succ_mul l width] at lm
        have off (t : Nat) (ht : t<m) : A l+Int.ofNat i≠x.headA+Int.ofNat t := by
          rw [addr]
          have idx : l*width+i<j*width+t := by omega
          have addrL : A l+Int.ofNat i=c.headA+Int.ofNat (l*width+i) := by
            change c.headA+Int.ofNat (l*width)+Int.ofNat i=_
            simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
          rw [addrL]
          exact ne_of_lt (Int.add_lt_add_left (Int.ofNat_lt.mpr idx) c.headA)
        have held := outside _ off
        rw [bill] at held
        rw [held]
        exact assigned l earlier i hi
      · have eq : l=j := by omega
        subst l
        have currentInk := ink i hi
        rw [bill,atA,atB,heldB,bCompose] at currentInk
        exact currentInk
    have prefixVisits (t : Nat) (ht : t≤(j+1)*per) :
        (run T c t).state≠(4:Fin 5) ∧ ownsA (run T c t).headA ∧ ownsB (run T c t).headB := by
      by_cases before : t≤j*per
      · exact oldVisits t before
      · let i:=t-j*per
        have eq : j*per+i=t := by dsimp [i]; omega
        have cap : i≤per := by
          rw [Nat.succ_mul j per] at ht
          dsimp [i]
          omega
        rw [←eq,←texEpochCohortRunAppend T c (j*per) i]
        have own := visits i (by rw [bill]; exact cap)
        refine ⟨?_,own.1,own.2⟩
        by_cases last : i=per
        · rw [last]
          change next.state≠4
          rw [nextPose]
          exact (by decide : (0:Fin 5)≠4)
        · exact early i (by rw [bill]; omega)
    unfold inv
    dsimp only
    rw [real]
    refine ⟨?_,?_,?_,?_,futureNext,inkNext,prefixVisits,?_,?_⟩
    · rw [nextPose]
    · rw [nextPose]
    · rw [nextPose]
    · rw [nextPose]
    · intro z
      have h:=keep z
      rw [bill] at h
      exact h.trans (oldProtected z)
    · intro l ne z
      have h:=other l ne z
      rw [bill] at h
      exact h.trans (oldOther l ne z)
  have initialInv : inv 0 := by
    unfold inv
    rw [Nat.zero_mul]
    change c.state=0 ∧ c.headA=A 0 ∧ c.headB=B (0*used) ∧ c.tapeB=c.tapeB ∧
      (∀ z,A 0≤z→c.tapeA z=c.tapeA z) ∧
      (∀ l<0,∀ i<m,texEpochIncomingSlotDatum hp E (c.tapeA (A l+Int.ofNat i)) lane=V l i) ∧
      (∀ t≤0,(run T c t).state≠(4:Fin 5) ∧ ownsA (run T c t).headA ∧ ownsB (run T c t).headB) ∧
      (∀ z,texEpochIncomingSlotProtected hp (c.tapeA z)=texEpochIncomingSlotProtected hp (c.tapeA z)) ∧
      (∀ l≠lane,∀ z,texEpochIncomingSlotDatum hp E (c.tapeA z) l=texEpochIncomingSlotDatum hp E (c.tapeA z) l)
    refine ⟨entry,?_,?_,rfl,fun _ _=>rfl,?_,?_,fun _=>rfl,fun _ _ _=>rfl⟩
    · simp [A]
    · rw [Nat.zero_mul,bZero]
    · intro l impossible
      exact (Nat.not_lt_zero _ impossible).elim
    · intro t ht
      have eq : t=0 := by omega
      subst t
      change c.state≠4 ∧ ownsA c.headA ∧ ownsB c.headB
      exact ⟨by rw [entry]; decide,by simpa using leaseA 0 (Nat.zero_le _),
        by have h:=leaseB 0 (Nat.zero_le _); change ownsB (B 0) at h; rw [bZero] at h; exact h⟩
  have allInv (j : Nat) (hj : j≤N) : inv j := by
    induction j with
    | zero=>exact initialInv
    | succ j ih=>exact stepInv j (by omega) (ih (by omega))
  let x:=run T c (N*per)
  obtain ⟨mode,atA,atB,heldB,future,assigned,visits,protectedHeld,other⟩ := allInv N (Nat.le_refl _)
  have stop : sentinel (x.tapeA x.headA)=true := by
    rw [future x.headA (by rw [atA]),atA]
    exact (sentinels N (Nat.le_refl _)).trans (decide_eq_true rfl)
  have echo {n : Nat} (f : Int→Fin n) (x : Int) : overwrite f x (f x)=f := by
    funext z
    by_cases eq : z=x <;> simp [overwrite,eq]
  have last : y=⟨4,x.tapeA,c.tapeB,A N,B (N*used)⟩ := by
    change step T x=_
    have row : T x.state (x.tapeA x.headA) (x.tapeB x.headB)=
      ⟨4,x.tapeA x.headA,x.tapeB x.headB,.stay,.stay⟩ := by
      rw [mode]
      unfold T texEpochIncomingCohortTable
      dsimp only
      rw [stop]
      rfl
    unfold step
    rw [row]
    dsimp only
    rw [echo,echo]
    simp only [Motion.delta,Int.add_zero]
    rw [atA,atB,heldB]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t ht
    exact (visits t (by dsimp [paid,per] at *; omega)).1
  · rw [last]
  · rw [last]
  · rw [last]
  · rw [last]
  · intro j hj i hi
    rw [last]
    have h := assigned j hj i hi
    have address : A j+Int.ofNat i=c.headA+Int.ofNat (j*width+i) := by
      change c.headA+Int.ofNat (j*width)+Int.ofNat i=_
      simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
    rw [address] at h
    exact h
  · intro t ht
    by_cases before : t≤N*per
    · exact ⟨(visits t before).2.1,(visits t before).2.2⟩
    · have eq : t=paid := by dsimp [paid,per] at *; omega
      rw [eq]
      change ownsA y.headA ∧ ownsB y.headB
      rw [last]
      exact ⟨leaseA (N*width) (Nat.le_refl _),leaseB (N*used) (Nat.le_refl _)⟩
  · rw [last]
    exact protectedHeld
  · rw [last]
    exact other

end TwoTapes.Physical.Preparation

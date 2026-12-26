module
public import WindowTexActualRootBDirectionalSweepMaterial
public import WindowTexActualEpochRecordLeftGuideLens

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Two fixed states. The actually authored independent B-left
guide alone drives the B-only reverse scan; A stays parked, without reading
a stale A ruler or logical virtual-head mark. -/
def texActualRootClosingBRewindTableMaterial {a b h : Nat} (hg : 0<h) :
    Table 2 a (TexEpochRecordGuideSize h*b) :=
  texActualRootSwapTableMaterial (signedRulerDriveTable (b:=a) (texEpochRecordLeftRead hg) .left .stay false)

/-- Actual B-only rewind after a root copyback lane. B returns
precisely 4N cells while A remains at its attained positive right end, with every paid configuration
and the terminal’s physical ownership no changed records. -/
theorem texActualRootClosingBRewindMaterial {a b h : Nat} (hg : 0<h)
    (c : Configuration 2 a (TexEpochRecordGuideSize h*b)) (entry : c.state=0)
    (N : Nat)
    (chart : ∀ i≤4*N,texEpochRecordLeftRead hg (c.tapeB (c.headB-Int.ofNat i))=decide (i=4*N))
    (ownsA ownsB : Int→Prop) (park : ownsA c.headA)
    (grantB : ∀ i≤4*N,ownsB (c.headB-Int.ofNat i)) :
    let T:=texActualRootClosingBRewindTableMaterial hg
    let R:=run T c
    let paid:=4*N+1
    let out:=R paid
    TexEpochMeasuredBankCut T c paid 1 ownsA ownsB ∧
    out.headA=c.headA ∧ out.headB=c.headB-Int.ofNat (4*N) ∧
    (∀ t≤paid,(R t).tapeA=c.tapeA ∧ (R t).tapeB=c.tapeB) :=by
  intro T R paid out
  let d:=texActualRootSwapCfgMaterial c
  let V:=signedRulerDriveTable (b:=a) (texEpochRecordLeftRead (b:=b) hg) .left .stay false
  have addr (base : Int) (i : Nat) : signedRulerAddress base .left i=base-Int.ofNat i:=by
    simp [signedRulerAddress,Motion.delta,Int.sub_eq_add_neg]
  have parked (base : Int) (i : Nat) : signedRulerAddress base .stay i=base:=by
    simp [signedRulerAddress,Motion.delta]
  have pos : 0<paid:=by dsimp only [paid]; omega
  have observed (i : Nat) (hi : i<paid) : texEpochRecordLeftRead hg (d.tapeA (signedRulerAddress d.headA .left i))=decide (i+1=paid) :=by
    rw [addr]
    change texEpochRecordLeftRead hg (c.tapeB (c.headB-Int.ofNat i))=_
    have e:=chart i (by dsimp only [paid] at hi; omega)
    exact e.trans (decide_eq_decide.mpr (by dsimp only [paid]; omega))
  obtain ⟨active,done,visits⟩:=signedRulerDriveRun (texEpochRecordLeftRead hg) .left .stay false d paid pos entry
    observed ownsB ownsA (fun i hi=>by rw [addr]; exact grantB i (by dsimp only [paid] at hi; omega))
    (fun i _=>by rw [parked]; exact park)
  have both (t : Nat) : texActualRootSwapCfgMaterial (R t)=run V d t:=texActualRootSwapRunMaterial V c t
  have terminal : texActualRootSwapCfgMaterial out=⟨1,c.tapeB,c.tapeA,c.headB-Int.ofNat (4*N),c.headA⟩ :=by
    have h:=(both paid).trans done
    change texActualRootSwapCfgMaterial out =
      ⟨1,c.tapeB,c.tapeA,signedRulerAddress c.headB .left (paid-1),signedRulerAddress c.headA .stay (paid-1)⟩ at h
    rw [addr,parked,show paid-1=4*N from by dsimp only [paid]; omega] at h
    exact h
  refine ⟨⟨?_,congrArg (fun x=>x.state) terminal,?_⟩,
    congrArg (fun x=>x.headB) terminal,congrArg (fun x=>x.headA) terminal,?_⟩
  · intro t ht bad
    have h:=(both t).trans (active t ht)
    have q:=congrArg (fun x=>x.state) h
    change (R t).state=0 at q
    rw [bad] at q
    exact (show (1:Fin 2)≠0 from by decide) q
  · intro t ht
    have v:=visits t ht
    have ha:=congrArg (fun x=>x.headB) (both t)
    have hb:=congrArg (fun x=>x.headA) (both t)
    exact ⟨by change ownsA (texActualRootSwapCfgMaterial (R t)).headB; rw [ha]; exact v.2,
      by change ownsB (texActualRootSwapCfgMaterial (R t)).headA; rw [hb]; exact v.1⟩
  · intro t ht
    by_cases e : t=paid
    · rw [e]
      exact ⟨congrArg (fun x=>x.tapeB) terminal,congrArg (fun x=>x.tapeA) terminal⟩
    · have h:=(both t).trans (active t (Nat.lt_of_le_of_ne ht e))
      exact ⟨congrArg (fun x=>x.tapeB) h,congrArg (fun x=>x.tapeA) h⟩

end TwoTapes.Physical.Preparation

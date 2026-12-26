module
public import WindowTexActualRootSelectedLanePrefixFieldsMaterial
public import WindowTexActualEpochMeasuredBankAppend

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Literal current-carrier three-state loader; the source decoder
is finite and reads the physically scanned A word on every paid
write, not a supplied data list or coordinate oracle. -/
def texActualRootSelectedLaneLoadTableMaterial {a p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (lane : Fin k) (consume : Bool) (readA : Fin a→Fin g×Bool) :
    Table 3 a (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b) :=
  texActualRootStationaryCopyTableMaterial (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
    (fun w x=>texActualRootSelectedLanePutMaterial hp hd hh hr hg D E lane consume w (readA x))

/-- Real first reached rightmost column, with exact selected
physical data at every one of the 4N+1 cells. The independent
left guide remains valid for the actual next author, even when
the final selected lane consumes the temporary right guide on
its genuine last paid write. All prefix visits and retained
fields are properties of this same literal measured run. -/
theorem texActualRootSelectedLaneLoadMeasuredMaterial {a p b h k g : Nat}
    (hp : 0<p) (hd : 0<2*(p*(UnitRulerB b)))
    (hh : 0<UnitRulerB (2*(p*(UnitRulerB b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b)))) (hg : 0<h)
    (D : (Fin (k+1)→Bool)≃Fin h) (E : Fin p≃(Fin k→Fin g×Bool))
    (lane : Fin k) (consume : Bool) (readA : Fin a→Fin g×Bool)
    (c : Configuration 3 a (TexEpochRecordGuideSize h*TexOriginalSharedFrameB p b))
    (N : Nat) (entry : c.state=0)
    (highChart : ∀ i≤4*N,texEpochLaneGuideRead D hg (c.tapeB (c.headB+Int.ofNat i)) (Fin.last k)=decide (i=4*N))
    (leftChart : ∀ i≤4*N,texEpochRecordLeftRead hg (c.tapeB (c.headB+Int.ofNat i))=decide (i=0))
    (ownsA ownsB writesB : Int→Prop)
    (grantA : ∀ i≤4*N,ownsA (c.headA+Int.ofNat i))
    (grantB : ∀ i≤4*N,ownsB (c.headB+Int.ofNat i) ∧ writesB (c.headB+Int.ofNat i)) :
    let gr:=texEpochRecordGuidePos hg
    let read:=texActualSharedUnitLaneMaterial hp hd hh hr gr E
    let T:=texActualRootSelectedLaneLoadTableMaterial hp hd hh hr hg D E lane consume readA
    let R:=run T c
    let paid:=8*N+1
    let out:=R paid
    TexEpochMeasuredBankCut T c paid 2 ownsA ownsB ∧
    out.headA=c.headA+Int.ofNat (4*N) ∧ out.headB=c.headB+Int.ofNat (4*N) ∧
    (∀ t≤paid,(R t).tapeA=c.tapeA) ∧
    (∀ t≤paid,∀ z,texEpochRecordLeftRead hg ((R t).tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr ((R t).tapeB z)).2=
        (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2 ∧
      (∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg ((R t).tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j)) ∧
    (∀ i≤4*N,let z:=c.headB+Int.ofNat i;
      (∀ j,read (out.tapeB z) j=if j=lane then readA (c.tapeA (c.headA+Int.ofNat i)) else read (c.tapeB z) j) ∧
      texEpochRecordLeftRead hg (out.tapeB z)=decide (i=0) ∧
      texEpochLaneGuideRead D hg (out.tapeB z) (Fin.last k)=(if consume then false else decide (i=4*N))) ∧
    (∀ z,z<c.headB ∨ c.headB+Int.ofNat (4*N)<z → out.tapeB z=c.tapeB z) := by
  intro gr read T R paid out
  let put:=fun w x=>texActualRootSelectedLanePutMaterial hp hd hh hr hg D E lane consume w (readA x)
  let pat:=texActualRootStationaryLoadedPrefixMaterial c put
  obtain ⟨even,odd,early,finish,visits,_⟩:=
    texActualRootStationaryLoadRunMaterial N (fun w=>texEpochLaneGuideRead D hg w (Fin.last k))
      put c entry highChart ownsA ownsB writesB grantA (fun i hi=>(grantB i hi).1) (fun i hi=>(grantB i hi).2)
  change (∀ i≤4*N,R (2*i)=⟨0,c.tapeA,pat i,c.headA+Int.ofNat i,c.headB+Int.ofNat i⟩) at even
  change (∀ i≤4*N,R (2*i+1)=⟨if i=4*N then 2 else 1,c.tapeA,pat (i+1),
    c.headA+Int.ofNat i,c.headB+Int.ofNat i⟩) at odd
  change out=⟨2,c.tapeA,pat (4*N+1),c.headA+Int.ofNat (4*N),c.headB+Int.ofNat (4*N)⟩ at finish
  have allVisit (t : Nat) (ht : t≤paid) : ownsA (R t).headA ∧ ownsB (R t).headB := by
    by_cases eq : t=paid
    · rw [eq]
      change ownsA out.headA ∧ ownsB out.headB
      rw [finish]
      exact ⟨grantA _ (Nat.le_refl _),(grantB _ (Nat.le_refl _)).1⟩
    · exact visits t (by dsimp only [paid] at ht eq; omega)
  have actualPrefix (t : Nat) (ht : t≤paid) :
      (R t).tapeA=c.tapeA ∧ ∃ n,(R t).tapeB=pat n :=by
    let i:=t/2
    have hi : i≤4*N:=by dsimp only [i,paid] at *; omega
    have parity : t%2=0 ∨ t%2=1:=by omega
    rcases parity with e|o
    · have eq : t=2*i:=by dsimp only [i]; omega
      rw [eq,even i hi]
      exact ⟨rfl,i,rfl⟩
    · have eq : t=2*i+1:=by dsimp only [i]; omega
      rw [eq,odd i hi]
      exact ⟨rfl,i+1,rfl⟩
  have preserved (t : Nat) (ht : t≤paid) (z : Int) :
      texEpochRecordLeftRead hg ((R t).tapeB z)=texEpochRecordLeftRead hg (c.tapeB z) ∧
      (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr ((R t).tapeB z)).2=
        (texActualSharedUnitStationaryObserverMaterial hp hd hh hr gr (c.tapeB z)).2 ∧
      (∀ j : Fin (k+1),j≠Fin.last k → texEpochLaneGuideRead D hg ((R t).tapeB z) j=texEpochLaneGuideRead D hg (c.tapeB z) j) := by
    obtain ⟨_,n,eq⟩:=actualPrefix t ht
    rw [eq]
    exact (texActualRootSelectedLanePrefixFieldsMaterial hp hd hh hr hg D E lane consume readA c n).1 z
  have finalFields:=texActualRootSelectedLanePrefixFieldsMaterial hp hd hh hr hg D E lane consume readA c (4*N+1)
  refine ⟨⟨early,congrArg (fun x=>x.state) finish,allVisit⟩,
    congrArg (fun x=>x.headA) finish,congrArg (fun x=>x.headB) finish,
    fun t ht=>(actualPrefix t ht).1,preserved,?_,?_⟩
  · intro i hi
    let z:=c.headB+Int.ofNat i
    have f:=finalFields.2.1 i (by omega)
    change (∀ j,read (out.tapeB z) j=if j=lane then readA (c.tapeA (c.headA+Int.ofNat i)) else read (c.tapeB z) j) ∧ _
    rw [finish]
    refine ⟨f.1,(finalFields.1 z).1.trans (leftChart i hi),?_⟩
    exact f.2.trans (congrArg (fun flag=>if consume then false else flag) (highChart i hi))
  · intro z off
    rw [finish]
    apply finalFields.2.2
    rcases off with left|right
    · left
      exact left
    · right
      have cast : Int.ofNat (4*N+1)=Int.ofNat (4*N)+1:=Int.natCast_add _ _
      rw [cast]
      omega

end TwoTapes.Physical.Preparation

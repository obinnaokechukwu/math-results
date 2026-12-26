module
public import WindowTexActualRootAWriteSweepPairMaterial

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

structure TexActualRootAWriteFoldBankMaterial (a b : Nat) where
  count : Nat
  table : Table count a b
  enter : Configuration 2 a b→Configuration count a b
  stop : Fin count

/-- The number of physical meter sweeps is a chosen finite
controller constant (three pairs for the actual six-radius
bounded clearing), independent of N or the input. -/
def texActualRootAWriteFoldPushMaterial {a b : Nat} (low high : Fin b→Bool) (put : Fin a→Fin a)
    (old : TexActualRootAWriteFoldBankMaterial a b) : TexActualRootAWriteFoldBankMaterial a b :=
  ⟨old.count+4,phaseSpliceTable old.table (texActualRootAWriteSweepPairTableMaterial low high put) old.stop 0,
    fun c=>phaseSpliceOldCfg 4 (old.enter c),phaseSpliceNewMode old.count 3⟩

def texActualRootAWriteFoldBankMaterial {a b : Nat} (low high : Fin b→Bool) (put : Fin a→Fin a) :
    Nat→TexActualRootAWriteFoldBankMaterial a b
  | 0=>⟨2,fun q x y=>⟨q,x,y,.stay,.stay⟩,id,0⟩
  | n+1=>texActualRootAWriteFoldPushMaterial low high put (texActualRootAWriteFoldBankMaterial low high put n)

/-- The exact physical finite fold of meter pairs. Each next
pair genuinely starts at the previous reached configuration
and the retained ruler. Actual same-machine splice firstness,
all prefix contents, and ownership follow by induction. -/
theorem texActualRootAWriteSweepFoldMaterial {a b : Nat}
    (low high : Fin b→Bool) (put : Fin a→Fin a) (c : Configuration 2 a b)
    (N pairs : Nat) (positive : 0<N) (entry : c.state=0)
    (chart : ∀ i<N,let w:=c.tapeB (c.headB+Int.ofNat i);
      low w=decide (i=0) ∧ high w=decide (i+1=N))
    (ownsA ownsB writesA : Int→Prop)
    (grantA : ∀ i≤pairs*(N+N),ownsA (c.headA+Int.ofNat i))
    (grantB : ∀ i<N,ownsB (c.headB+Int.ofNat i))
    (writeA : ∀ i<pairs*(N+N),writesA (c.headA+Int.ofNat i)) :
    let F:=texActualRootAWriteFoldBankMaterial low high put pairs
    let R:=run F.table (F.enter c)
    let paid:=pairs*(N+N)
    let out:=R paid
    TexEpochMeasuredBankCut F.table (F.enter c) paid F.stop ownsA ownsB ∧
    out.headA=c.headA+Int.ofNat paid ∧ out.headB=c.headB ∧
    (∀ t≤paid,(R t).tapeB=c.tapeB ∧
      (R t).tapeA=texActualRootAWritePrefixMaterial put c.tapeA c.headA t) :=by
  induction pairs with
  | zero =>
    intro F R paid out
    have clock : paid=0:=Nat.zero_mul _
    have exactOut : out=c:=by
      change R paid=c
      exact (congrArg R clock).trans (show R 0=c from rfl)
    have empty : texActualRootAWritePrefixMaterial put c.tapeA c.headA 0=c.tapeA:=by
      funext z
      exact ite_eq_right (by change ¬(c.headA≤z ∧ z<c.headA+0); omega)
    refine ⟨⟨?_,?_,?_⟩,?_,?_,?_⟩
    · intro t ht
      rw [clock] at ht
      exact (Nat.not_lt_zero t ht).elim
    · change out.state=F.stop
      rw [exactOut]
      exact entry
    · intro t ht
      have eq : t=0:=by rw [clock] at ht; omega
      subst t
      change ownsA (R 0).headA ∧ ownsB (R 0).headB
      have r0 : R 0=c:=rfl
      rw [r0]
      exact ⟨by simpa using grantA 0 (Nat.zero_le _),by simpa using grantB 0 positive⟩
    · rw [exactOut,clock]
      exact (Int.add_zero _).symm
    · rw [exactOut]
    · intro t ht
      have eq : t=0:=by rw [clock] at ht; omega
      subst t
      exact ⟨rfl,empty.symm⟩
  | succ n ih =>
    intro F R paid out
    let old:=texActualRootAWriteFoldBankMaterial low high put n
    let oldPaid:=n*(N+N)
    let Q:=run old.table (old.enter c)
    let prior:=Q oldPaid
    let d:=phaseSpliceView (0:Fin 2) prior
    let T:=texActualRootAWriteSweepPairTableMaterial low high put
    let d0:=phaseSpliceOldCfg 2 d
    let S:=run T d0
    have paidEq : paid=oldPaid+(N+N):=by
      change (n+1)*(N+N)=n*(N+N)+(N+N)
      exact Nat.succ_mul n (N+N)
    obtain ⟨oldCut,oldA,oldB,oldFrames⟩:=ih
      (fun i hi=>grantA i (by rw [Nat.succ_mul]; omega))
      (fun i hi=>writeA i (by rw [Nat.succ_mul]; omega))
    have dA : d.headA=c.headA+Int.ofNat oldPaid:=oldA
    have dB : d.headB=c.headB:=oldB
    have dTapeB : d.tapeB=c.tapeB:=(oldFrames oldPaid (Nat.le_refl _)).1
    have dTapeA : d.tapeA=texActualRootAWritePrefixMaterial put c.tapeA c.headA oldPaid:=(oldFrames oldPaid (Nat.le_refl _)).2
    have nextA (i : Nat) : d.headA+Int.ofNat i=c.headA+Int.ofNat (oldPaid+i) :=by
      rw [dA,show Int.ofNat (oldPaid+i)=Int.ofNat oldPaid+Int.ofNat i from Int.natCast_add _ _,Int.add_assoc]
    obtain ⟨second,endA,endB,endTape,frames⟩:=texActualRootAWriteSweepPairMaterial low high put d N positive rfl
      (fun i hi=>by rw [dTapeB,dB]; exact chart i hi) ownsA ownsB writesA
      (fun i hi=>by rw [nextA]; exact grantA _ (by change oldPaid+i≤paid; rw [paidEq]; omega))
      (fun i hi=>by rw [dB]; exact grantB i hi)
      (fun i hi=>by rw [nextA]; exact writeA _ (by change oldPaid+i<paid; rw [paidEq]; omega))
    have oldCut' : TexEpochMeasuredBankCut old.table (old.enter c) oldPaid old.stop ownsA ownsB :=oldCut
    have second' : TexEpochMeasuredBankCut T (phaseSpliceView (0:Fin 4) prior) (N+N) 3 ownsA ownsB :=second
    obtain ⟨cut,final⟩:=texEpochMeasuredBankAppend old.table T (old.enter c) oldPaid (N+N) old.stop 0 3
      ownsA ownsB oldCut' second' (by omega)
    have finalOut : out=phaseSpliceNewCfg old.count (S (N+N)) :=by
      change R paid=_
      rw [paidEq]
      exact final
    have ownCut : TexEpochMeasuredBankCut F.table (F.enter c) paid F.stop ownsA ownsB :=by
      rw [paidEq]
      exact cut
    have endPoseA : out.headA=c.headA+Int.ofNat paid:=by
      rw [finalOut]
      change (S (N+N)).headA=_
      rw [endA,nextA,paidEq]
    have endPoseB : out.headB=c.headB:=by
      rw [finalOut]
      exact endB.trans dB
    have joined:=runPhaseSpliceAtFirst old.table T old.stop (0:Fin 4) (old.enter c) oldPaid oldCut'.hit oldCut'.first
    refine ⟨ownCut,endPoseA,endPoseB,?_⟩
    intro t ht
    by_cases before : t≤oldPaid
    · have eq : R t=phaseSpliceOldCfg 4 (Q t):=joined.1 t before
      rw [eq]
      exact oldFrames t before
    · let i:=t-oldPaid
      have pos : 0<i:=by dsimp only [i]; omega
      have cap : i≤N+N:=by rw [paidEq] at ht; dsimp only [i]; omega
      have clock : oldPaid+i=t:=by dsimp only [i]; omega
      have eq : R t=phaseSpliceNewCfg old.count (S i):=by
        have f:=joined.2 (i-1)
        rw [show i-1+1=i from by omega,clock] at f
        exact f
      rw [eq]
      have e:=frames i cap
      refine ⟨e.1.trans dTapeB,?_⟩
      change (S i).tapeA=_
      rw [e.2,dTapeA,dA,texActualRootAWritePrefixAppendMaterial,clock]

end TwoTapes.Physical.Preparation

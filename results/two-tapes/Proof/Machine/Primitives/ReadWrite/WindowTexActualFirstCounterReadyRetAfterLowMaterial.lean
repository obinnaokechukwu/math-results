module
public import WindowTexActualFirstCounterReadyRetRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- After the sole low write, scan in the reused mode 2, never
again reading the arithmetic low predicate. Actual retained cue
is uniquely present at H; the original final paid row erases it. -/
theorem texActualFirstCounterReadyRetAfterLowMaterial {a b r k raw : Nat}
    (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (c : Configuration 4 a (TexEpochRecordGuideSize r*b)) (entry : c.state=2)
    (H : Int) (d : Nat) (dp : 0<d) (pose : c.headB=H+Int.ofNat (d-1))
    (cue : ∀ z,H≤z → z≤c.headB →
      texEpochLaneGuideRead D hg (c.tapeB z) lane.castSucc=decide (z=H)) :
    let T:=texActualFirstCounterReadyRetTableMaterial F D hg lane
    (∀ t<d,run T c t=⟨2,c.tapeA,c.tapeB,c.headA,H+Int.ofNat (d-1-t)⟩) ∧
    run T c d=⟨1,c.tapeA,c.tapeB,c.headA,H⟩ ∧
    run T c (d+1)=⟨3,c.tapeA,overwrite c.tapeB H
        (texEpochLaneGuidePut D hg (c.tapeB H) lane.castSucc false),c.headA,H⟩ :=by
  intro T
  have echo {n : Nat} (tape : Int→Fin n) (z : Int) : overwrite tape z (tape z)=tape :=by
    funext v
    by_cases eq:v=z <;> simp [overwrite,eq]
  have before : ∀ t<d,run T c t=⟨2,c.tapeA,c.tapeB,c.headA,H+Int.ofNat (d-1-t)⟩ :=by
    intro t
    induction t with
    | zero =>
      intro _
      change c=_
      rw [Nat.sub_zero,←entry,←pose]
    | succ t ih =>
      intro ht
      have prev:t<d:=by omega
      have pos:0<d-1-t:=by omega
      have ne:H+Int.ofNat (d-1-t)≠H:=by
        have h:Int.ofNat (d-1-t)>0:=Int.ofNat_lt.mpr pos
        omega
      have lowFalse:=cue (H+Int.ofNat (d-1-t))
        (Int.le_add_of_nonneg_right (Int.natCast_nonneg _))
        (by rw [pose]; exact Int.add_le_add_left (Int.ofNat_le.mpr (Nat.sub_le _ _)) _)
      rw [decide_eq_false ne] at lowFalse
      change step T (run T c t)=_
      rw [ih prev]
      have addr : H+Int.ofNat (d-1-t)-1=H+Int.ofNat (d-1-(t+1)):=by
        simp only [Int.ofNat_eq_natCast,Int.natCast_sub (show t≤d-1 by omega),Int.natCast_sub (show t+1≤d-1 by omega)]
        omega
      unfold step
      change (⟨(T 2 (c.tapeA c.headA) (c.tapeB (H+Int.ofNat (d-1-t)))).state,_,_,_,_⟩ : Configuration 4 a _)=_
      have row : T 2 (c.tapeA c.headA) (c.tapeB (H+Int.ofNat (d-1-t)))=
          ⟨2,c.tapeA c.headA,c.tapeB (H+Int.ofNat (d-1-t)),.stay,.left⟩:=by
        simp [T,texActualFirstCounterReadyRetTableMaterial]
        exact lowFalse
      rw [row]
      simp only [echo,Motion.delta,Int.add_zero]
      have move : H+Int.ofNat (d-1-t)+(-1)=H+Int.ofNat (d-1-(t+1)):=addr
      rw [move]
  have near:=before (d-1) (by omega)
  rw [Nat.sub_self] at near
  have near' : run T c (d-1)=⟨2,c.tapeA,c.tapeB,c.headA,H⟩:=by
    simpa only [show Int.ofNat (0:Nat)=0 from rfl,Int.add_zero] using near
  have atH:H≤c.headB:=by rw [pose]; exact Int.le_add_of_nonneg_right (Int.natCast_nonneg _)
  have cueTrue:texEpochLaneGuideRead D hg (c.tapeB H) lane.castSucc=true:=by
    simpa only [decide_true] using cue H le_rfl atH
  have hit : run T c d=⟨1,c.tapeA,c.tapeB,c.headA,H⟩:=by
    have deq:d=(d-1)+1:=by omega
    rw [deq]
    change step T (run T c (d-1))=_
    rw [near']
    unfold step
    change (⟨(T 2 (c.tapeA c.headA) (c.tapeB H)).state,_,_,_,_⟩ : Configuration 4 a _)=_
    have row : T 2 (c.tapeA c.headA) (c.tapeB H)=
        ⟨1,c.tapeA c.headA,c.tapeB H,.stay,.stay⟩:=by
      simp [T,texActualFirstCounterReadyRetTableMaterial,cueTrue]
    rw [row]
    simp only [echo,Motion.delta,Int.add_zero]
  refine ⟨before,hit,?_⟩
  change step T (run T c d)=_
  rw [hit]
  unfold step
  change (⟨(T 1 (c.tapeA c.headA) (c.tapeB H)).state,_,_,_,_⟩ : Configuration 4 a _)=_
  have row : T 1 (c.tapeA c.headA) (c.tapeB H)=
      ⟨3,c.tapeA c.headA,texEpochLaneGuidePut D hg (c.tapeB H) lane.castSucc false,.stay,.stay⟩:=by
    simp [T,texActualFirstCounterReadyRetTableMaterial]
  rw [row]
  simp only [echo,Motion.delta,Int.add_zero]

end TwoTapes.Physical.Preparation

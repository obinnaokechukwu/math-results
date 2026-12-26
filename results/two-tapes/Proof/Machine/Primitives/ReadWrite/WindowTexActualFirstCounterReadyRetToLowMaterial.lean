module
public import WindowTexActualFirstCounterReadyRetRowsMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The first reverse segment uses the true delimited arithmetic
strip, high-to-low. All proper prefixes echo both tapes. Exactly
on the actual low digit's already paid left step write one and
enter post-stamp scan mode 2. -/
theorem texActualFirstCounterReadyRetToLowMaterial {a b r k raw : Nat}
    (F : TexSlotCounterLens (TexEpochRecordGuideSize r*b) raw)
    (D : (Fin (k+1)→Bool)≃Fin r) (hg : 0<r) (lane : Fin k)
    (c : Configuration 4 a (TexEpochRecordGuideSize r*b)) (entry : c.state=0)
    (ALo : Int) (u : Nat) (up : 0<u)
    (high : c.headB=ALo+Int.ofNat (u-1))
    (chart : ∀ i<u,F.lo (c.tapeB (ALo+Int.ofNat i))=decide (i=0)) :
    let T:=texActualFirstCounterReadyRetTableMaterial F D hg lane
    (∀ t<u,run T c t=⟨0,c.tapeA,c.tapeB,c.headA,ALo+Int.ofNat (u-1-t)⟩) ∧
    run T c u=⟨2,c.tapeA,overwrite c.tapeB ALo (F.put (c.tapeB ALo) true),c.headA,ALo-1⟩ :=by
  intro T
  have echo {n : Nat} (tape : Int→Fin n) (z : Int) : overwrite tape z (tape z)=tape :=by
    funext v
    by_cases eq:v=z <;> simp [overwrite,eq]
  have before : ∀ t<u,run T c t=⟨0,c.tapeA,c.tapeB,c.headA,ALo+Int.ofNat (u-1-t)⟩ :=by
    intro t
    induction t with
    | zero =>
      intro _
      change c=_
      rw [Nat.sub_zero,←entry,←high]
    | succ t ih =>
      intro ht
      have prev:t<u:=by omega
      have index:u-1-t<u:=by omega
      have nonlow:u-1-t≠0:=by omega
      have lowFalse:=chart (u-1-t) index
      rw [decide_eq_false nonlow] at lowFalse
      change step T (run T c t)=_
      rw [ih prev]
      have addr : ALo+Int.ofNat (u-1-t)-1=ALo+Int.ofNat (u-1-(t+1)):=by
        simp only [Int.ofNat_eq_natCast,Int.natCast_sub (show t≤u-1 by omega),Int.natCast_sub (show t+1≤u-1 by omega)]
        omega
      unfold step
      change (⟨(T 0 (c.tapeA c.headA) (c.tapeB (ALo+Int.ofNat (u-1-t)))).state,_,_,_,_⟩ : Configuration 4 a _)=_
      have row : T 0 (c.tapeA c.headA) (c.tapeB (ALo+Int.ofNat (u-1-t)))=
          ⟨0,c.tapeA c.headA,c.tapeB (ALo+Int.ofNat (u-1-t)),.stay,.left⟩:=by
        simp [T,texActualFirstCounterReadyRetTableMaterial]
        exact lowFalse
      rw [row]
      simp only [echo,Motion.delta,Int.add_zero]
      have move : ALo+Int.ofNat (u-1-t)+(-1)=ALo+Int.ofNat (u-1-(t+1)):=addr
      rw [move]
  refine ⟨before,?_⟩
  have near :=before (u-1) (by omega)
  rw [Nat.sub_self] at near
  have near' : run T c (u-1)=⟨0,c.tapeA,c.tapeB,c.headA,ALo⟩:=by
    simpa only [show Int.ofNat (0:Nat)=0 from rfl,Int.add_zero] using near
  have lowTrue:F.lo (c.tapeB ALo)=true:=by
    have h:=chart 0 up
    simpa only [show Int.ofNat (0:Nat)=0 from rfl,Int.add_zero,decide_true] using h
  have uEq:u=(u-1)+1:=by omega
  rw [uEq]
  change step T (run T c (u-1))=_
  rw [near']
  unfold step
  change (⟨(T 0 (c.tapeA c.headA) (c.tapeB ALo)).state,_,_,_,_⟩ : Configuration 4 a _)=_
  have row := (texActualFirstCounterReadyRetLowRowMaterial (a:=a) F D hg lane (c.tapeA c.headA) (c.tapeB ALo) lowTrue).1
  change T 0 (c.tapeA c.headA) (c.tapeB ALo)=_ at row
  rw [row]
  simp only [echo,Motion.delta,Int.add_zero]
  rfl

end TwoTapes.Physical.Preparation

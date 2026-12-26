module
public import WindowTexActualMovingPrePrefixFenceConcatMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- The actual measured child entry writes no B cell below its caller.
A separate literal caller row clears the temporary guide tuple. This
small transport works entirely on the observed physical words, so
no whole controller or dependent work state is elaborated here. -/
theorem texActualMovingChildEndpointPhysicalTransportMaterial {A B k g:Nat}{R C:Type}
    (m:Nat) (mp:0<m) (W Bc A2:Int) (head used:Fin k → Nat) (sign:Fin k → Bool)
    (ordinary:Bool) (blank:Fin g)
    (word:Fin B → Fin k → Fin g×Bool) (guides:Fin B → Fin (k+1) → Bool)
    (left:Fin B → Bool) (raw:Fin B → R) (observeA:Fin A → C)
    (datum:Fin A → Fin k → Fin g×Bool) (payload:Fin k → Nat → Fin g×Bool)
    (beforeA stageA childA:Int → Fin A) (beforeB stageB childB:Int → Fin B)
    (room:W+Int.ofNat (8*m)<Bc-1)
    (signRoom:∀ l:Fin k,W+Int.ofNat (8*m+1+l.val)<Bc-1)
    (headRoom:∀ l,2*m≤head l∧head l≤4*m)
    (aEcho:childA=stageA) (bExterior:∀ z,z<Bc-1 → childB z=stageB z)
    (callerClear:∀ j,guides (childB (Bc-1)) j=false)
    (words:∀ l i,i≤6*m → word (stageB (W+Int.ofNat i)) l=payload l i)
    (cues:∀ l:Fin k,∀ z,W≤z → z≤Bc-2 → guides (stageB z) l.castSucc=
      decide (z=W+Int.ofNat (if sign l then head l+2*m else head l-2*m)))
    (signs:∀ l,guides (stageB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l)
    (wall:∀ i≤6*m,guides (stageB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m))
    (beforeW:∀ z,z<W → stageB z=beforeB z)
    (rawHeld:∀ z,raw (stageB z)=raw (beforeB z))
    (aHeld:∀ z,observeA (stageA z)=observeA (beforeA z))
    (saved:ordinary=true→
      (∀ i≤m+1,left (stageB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1)) ∧
      ∀ l i,i<m → word (stageB (W+Int.ofNat (7*m+1)+Int.ofNat i)) l=
        (if i<used l then (datum (beforeA (A2+Int.ofNat i)) l).1 else blank,decide (i<used l)))
    (leftChart:∀ i≤6*m,left (stageB (W+Int.ofNat i))=decide (i=0))
    (reserved:∀ z,W+Int.ofNat (6*m)≤z → z≤W+Int.ofNat (8*m)→
      guides (stageB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m))) :
    (∀ l i,i≤6*m → word (childB (W+Int.ofNat i)) l=payload l i) ∧
    (∀ l:Fin k,∀ z,W≤z → z<Bc → guides (childB z) l.castSucc=
      decide (z=W+Int.ofNat (if sign l then head l+2*m else head l-2*m))) ∧
    (∀ l,guides (childB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=sign l) ∧
    (∀ i≤6*m,guides (childB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)) ∧
    (∀ z,z<W → childB z=beforeB z) ∧
    (∀ z,z<Bc-1 → raw (childB z)=raw (beforeB z)) ∧
    (∀ z,observeA (childA z)=observeA (beforeA z)) ∧
    (ordinary=true→
      (∀ i≤m+1,left (childB (W+Int.ofNat (6*m)+Int.ofNat i))=decide (i=m+1)) ∧
      ∀ l i,i<m → word (childB (W+Int.ofNat (7*m+1)+Int.ofNat i)) l=
        (if i<used l then (datum (beforeA (A2+Int.ofNat i)) l).1 else blank,decide (i<used l))) ∧
    (∀ i≤6*m,left (childB (W+Int.ofNat i))=decide (i=0)) ∧
    (∀ z,W+Int.ofNat (6*m)≤z → z≤W+Int.ofNat (8*m)→
      guides (childB z) (Fin.last k)=decide (z=W+Int.ofNat (6*m))) :=by
  have below (i:Nat)(hi:i≤8*m):W+Int.ofNat i<Bc-1:=
    (Int.add_le_add_left (Int.ofNat_le.mpr hi) W).trans_lt room
  have low:W<Bc-1:=by
    have h:=below 0 (Nat.zero_le _)
    change W+(0:Int)<Bc-1 at h
    rwa [Int.add_zero] at h
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro l i hi
    rw [bExterior _ (below i (by omega))]
    exact words l i hi
  · intro l z lo hi
    by_cases eq:z=Bc-1
    · subst z
      rw [callerClear]
      have bound:(if sign l then head l+2*m else head l-2*m)≤8*m:=by
        have fit:=headRoom l
        cases sign l <;> simp <;> omega
      exact (decide_eq_false (ne_of_gt (below _ bound))).symm
    · rw [bExterior _ (by omega)]
      exact cues l z lo (by omega)
  · intro l
    rw [bExterior _ (signRoom l)]
    exact signs l
  · intro i hi
    rw [bExterior _ (below i (by omega))]
    exact wall i hi
  · intro z hz
    rw [bExterior _ (hz.trans low)]
    exact beforeW z hz
  · intro z hz
    rw [bExterior _ hz]
    exact rawHeld z
  · intro z
    rw [aEcho]
    exact aHeld z
  · intro ord
    refine ⟨?_,?_⟩
    · intro i hi
      have atMost:6*m+i≤8*m:=by omega
      have eq:W+Int.ofNat (6*m)+Int.ofNat i=W+Int.ofNat (6*m+i):=by
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
      have h:W+Int.ofNat (6*m)+Int.ofNat i<Bc-1:=by rw [eq]; exact below _ atMost
      rw [bExterior _ h]
      exact (saved ord).1 i hi
    · intro l i hi
      have atMost:7*m+1+i≤8*m:=by omega
      have eq:W+Int.ofNat (7*m+1)+Int.ofNat i=W+Int.ofNat (7*m+1+i):=by
        simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.add_assoc]
      have h:W+Int.ofNat (7*m+1)+Int.ofNat i<Bc-1:=by rw [eq]; exact below _ atMost
      rw [bExterior _ h]
      exact (saved ord).2 l i hi
  · intro i hi
    rw [bExterior _ (below i (by omega))]
    exact leftChart i hi
  · intro z lo hi
    rw [bExterior _ (hi.trans_lt room)]
    exact reserved z lo hi

/-- The physical reserve protects every saved and sign cell strictly
before the one code-writing caller. Logical k remains independent of
the enlarged physical block count k+10. -/
theorem texActualMovingChildSavedAndSignBelowCallerMaterial (k m:Nat) (W:Int) (mp:0<m):
    let Bc:=W+Int.ofNat ((k+10+2)*m)
    W+Int.ofNat (8*m)<Bc-1 ∧
      ∀ l:Fin k,W+Int.ofNat (8*m+1+l.val)<Bc-1 :=by
  intro Bc
  have prod:k≤k*m:=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k (show 1≤m by omega)
  have layout:(k+10+2)*m=k*m+12*m:=by rw [show k+10+2=k+12 by omega,Nat.add_mul]
  have bound (i:Nat)(h:i+1<(k+10+2)*m):W+Int.ofNat i<Bc-1:=by
    have cast:Int.ofNat (i+1)<Int.ofNat ((k+10+2)*m):=Int.ofNat_lt.mpr h
    dsimp only [Bc]
    simp only [Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_one] at cast ⊢
    omega
  constructor
  · apply bound
    rw [layout]
    omega
  · intro l
    apply bound
    rw [layout]
    have lane:=l.isLt
    omega

end TwoTapes.Physical.Preparation

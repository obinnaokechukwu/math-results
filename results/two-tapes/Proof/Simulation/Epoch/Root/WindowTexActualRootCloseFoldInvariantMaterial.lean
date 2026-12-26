module
public import WindowTexActualRootMeasuredCloseFoldMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Actual closing invariant on the attained two-mode projected
configuration. Columns already copied agree with the returned
record; untouched tracks and cells retain the opening A tape.
The independent guide and remaining A fields, and the whole
B tape, remain available to the next actual lane. -/
structure TexActualRootCloseFoldInvariantMaterial {a b k g : Nat} {o : Type}
    (readA : Fin a → Fin k → Fin g × Bool)
    (readGuide : Fin a → Fin k → Bool) (other : Fin a → o)
    (N : Nat) (center : Fin k → Int) (value : Fin k → Int → Fin g × Bool)
    (seed : Configuration 2 a b) (done : List (Fin k)) (d : Configuration 2 a b) : Prop where
  aLo : 0 ≤ d.headA
  aHi : d.headA ≤ 3*Int.ofNat N
  bHome : d.headB=seed.headB
  bHeld : d.tapeB=seed.tapeB
  guideHeld : ∀ z, readGuide (d.tapeA z)=readGuide (seed.tapeA z)
  otherHeld : ∀ z, other (d.tapeA z)=other (seed.tapeA z)
  copied : ∀ j, j ∈ done → ∀ i ≤ 4*N,
    readA (d.tapeA (center j-2*Int.ofNat N+Int.ofNat i)) j=
      value j (center j-2*Int.ofNat N+Int.ofNat i)
  untouched : ∀ j z, j ∉ done ∨ z<center j-2*Int.ofNat N ∨
    center j-2*Int.ofNat N+Int.ofNat (4*N)<z →
      readA (d.tapeA z) j=readA (seed.tapeA z) j

theorem texActualRootCloseFoldInvariantAdvanceMaterial {a b k g : Nat} {o : Type}
    (readA : Fin a → Fin k → Fin g × Bool)
    (readGuide : Fin a → Fin k → Bool) (other : Fin a → o)
    (N : Nat) (center : Fin k → Int) (value : Fin k → Int → Fin g × Bool)
    (seed d y : Configuration 2 a b) (done : List (Fin k)) (lane : Fin k)
    (lo : 0 ≤ y.headA) (hi : y.headA≤3*Int.ofNat N)
    (home : y.headB=d.headB) (held : y.tapeB=d.tapeB)
    (guides : ∀ z,readGuide (y.tapeA z)=readGuide (d.tapeA z))
    (otherFields : ∀ z,other (y.tapeA z)=other (d.tapeA z))
    (columns : ∀ i≤4*N,readA (y.tapeA (center lane-2*Int.ofNat N+Int.ofNat i)) lane=
      value lane (center lane-2*Int.ofNat N+Int.ofNat i))
    (otherTracks : ∀ z j,j≠lane → readA (y.tapeA z) j=readA (d.tapeA z) j)
    (outside : ∀ z,z<center lane-2*Int.ofNat N ∨ center lane-2*Int.ofNat N+Int.ofNat (4*N)<z → y.tapeA z=d.tapeA z)
    (old : TexActualRootCloseFoldInvariantMaterial readA readGuide other N center value seed done d) :
    TexActualRootCloseFoldInvariantMaterial readA readGuide other N center value seed (lane::done) y :=by
  refine ⟨lo,hi,home.trans old.bHome,held.trans old.bHeld,?_,?_,?_,?_⟩
  · intro z
    exact (guides z).trans (old.guideHeld z)
  · intro z
    exact (otherFields z).trans (old.otherHeld z)
  · intro j hj i hi
    by_cases e : j=lane
    · subst j
      exact columns i hi
    · exact (otherTracks _ j e).trans (old.copied j (by simpa only [List.mem_cons,e,false_or] using hj) i hi)
  · intro j z hz
    by_cases e : j=lane
    · subst j
      have ext : z<center lane-2*Int.ofNat N ∨ center lane-2*Int.ofNat N+Int.ofNat (4*N)<z:=by
        rcases hz with bad|ext
        · exact (bad (by simp)).elim
        · exact ext
      rw [outside z ext]
      exact old.untouched lane z (Or.inr ext)
    · rw [otherTracks z j e]
      apply old.untouched
      rcases hz with fresh|ext
      · exact Or.inl (fun h=>fresh (List.mem_cons_of_mem _ h))
      · exact Or.inr ext

end TwoTapes.Physical.Preparation

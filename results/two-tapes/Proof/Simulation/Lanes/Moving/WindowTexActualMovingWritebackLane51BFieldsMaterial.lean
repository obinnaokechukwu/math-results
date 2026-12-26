module
public import WindowTexOriginalActualEmittedRuntimeMeasured
public import WindowTexWindowTemplateAdvance
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

private theorem texActualLane51CountMono (counts : Nat → Nat) (n j : Nat) (hj : j≤n) :
    texOriginalActualEmittedCount counts j≤texOriginalActualEmittedCount counts n := by
  induction n generalizing j with
  | zero =>
    have eq:j=0:=by omega
    subst j
    exact le_rfl
  | succ n ih =>
    by_cases eq:j=n+1
    · subst j
      exact le_rfl
    · exact (ih j (by omega)).trans (Nat.le_add_right _ _)

/-- Physical coordinate separation for the same emitted prefix
and retained signed tail. No cell of the previously measured
emitted prefix can be overwritten by the subsequent retained run. -/
theorem texActualMovingWritebackLane51BFieldsMaterial {b k g : Nat}
    (reverse : Bool) (trail D0 W : Int) (L m n : Nat) (counts : Nat → Nat)
    (lane : Fin k) (word : Fin b → Fin k → Fin g × Bool)
    (glyphAt : Nat → Nat → Fin g) (old mid out : Int → Fin b)
    (layout : W=D0+Int.ofNat (4*L)+1)
    (inside : ∀ d≤texOriginalActualEmittedCount counts n+6*m,
      D0≤texWindowTemplateBAddress reverse trail d ∧ texWindowTemplateBAddress reverse trail d≤D0+Int.ofNat (4*L))
    (emitted : ∀ i<n,∀ t<counts i,word (mid (texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts i+t))) lane=(glyphAt i t,false))
    (midOther : ∀ j≠lane,∀ z,word (mid z) j=word (old z) j)
    (midOutside : ∀ z,(∀ d<texOriginalActualEmittedCount counts n,z≠texWindowTemplateBAddress reverse trail d) → mid z=old z)
    (retained : ∀ i≤6*m,word (out (texWindowTemplateBAddress reverse
      (texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts n)) i)) lane=word (mid (W+Int.ofNat i)) lane)
    (outOther : ∀ j≠lane,∀ z,word (out z) j=word (mid z) j)
    (outOutside : ∀ z,(∀ i≤6*m,z≠texWindowTemplateBAddress reverse
      (texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts n)) i) → out z=mid z) :
    (∀ i<n,∀ t<counts i,word (out (texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts i+t))) lane=(glyphAt i t,false)) ∧
    (∀ i≤6*m,word (out (texWindowTemplateBAddress reverse
      (texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts n)) i)) lane=word (old (W+Int.ofNat i)) lane) ∧
    (∀ j≠lane,∀ z,word (out z) j=word (old z) j) ∧
    (∀ z,(∀ d≤texOriginalActualEmittedCount counts n+6*m,z≠texWindowTemplateBAddress reverse trail d) → out z=old z) := by
  let C:=texOriginalActualEmittedCount counts n
  let edgeAt:=texWindowTemplateBAddress reverse trail C
  have coord (d i:Nat) : texWindowTemplateBAddress reverse (texWindowTemplateBAddress reverse trail d) i=
      texWindowTemplateBAddress reverse trail (d+i) := by
    have cast:Int.ofNat (d+i)=Int.ofNat d+Int.ofNat i:=Int.natCast_add d i
    cases reverse
    · change trail+Int.ofNat d+Int.ofNat i=trail+Int.ofNat (d+i)
      rw [cast]
      omega
    · change trail-Int.ofNat d-Int.ofNat i=trail-Int.ofNat (d+i)
      rw [cast]
      omega
  have inject (d i:Nat) (eq:texWindowTemplateBAddress reverse trail d=texWindowTemplateBAddress reverse trail i) : d=i := by
    have h:Int.ofNat d=Int.ofNat i:=by
      cases reverse
      · change trail+Int.ofNat d=trail+Int.ofNat i at eq
        omega
      · change trail-Int.ofNat d=trail-Int.ofNat i at eq
        omega
    exact Int.ofNat_inj.mp h
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi t ht
    have before:texOriginalActualEmittedCount counts i+t<C:=by
      have h:=texActualLane51CountMono counts n (i+1) (by omega)
      change texOriginalActualEmittedCount counts i+counts i≤C at h
      omega
    have same:out (texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts i+t))=
        mid (texWindowTemplateBAddress reverse trail (texOriginalActualEmittedCount counts i+t)):=by
      apply outOutside
      intro d _hd eq
      change _=texWindowTemplateBAddress reverse edgeAt d at eq
      rw [show edgeAt=texWindowTemplateBAddress reverse trail C from rfl,coord] at eq
      have h:=inject _ _ eq
      omega
    rw [same]
    exact emitted i hi t ht
  · intro i hi
    rw [retained i hi]
    have same:mid (W+Int.ofNat i)=old (W+Int.ofNat i):=by
      apply midOutside
      intro d hd eq
      have h:=(inside d (hd.le.trans (Nat.le_add_right _ _))).2
      have nn:(0:Int)≤Int.ofNat i:=Int.ofNat_le.mpr (Nat.zero_le _)
      omega
    rw [same]
  · intro j hj z
    exact (outOther j hj z).trans (midOther j hj z)
  · intro z away
    have a:out z=mid z:=by
      apply outOutside
      intro i hi eq
      change z=texWindowTemplateBAddress reverse edgeAt i at eq
      rw [show edgeAt=texWindowTemplateBAddress reverse trail C from rfl,coord] at eq
      exact away _ (by omega) eq
    exact a.trans (midOutside z (fun d hd=>away d (hd.le.trans (Nat.le_add_right _ _))))

end TwoTapes.Physical.Preparation

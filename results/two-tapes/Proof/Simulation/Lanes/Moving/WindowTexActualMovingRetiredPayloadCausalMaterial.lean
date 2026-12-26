module
public import WindowTexActualSuccessfulShiftReachesNextChartMaterial
public import WindowTexActualVirtualRunSavedSuffixLocalityMaterial
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.TrailingInput TwoTapes.StagedDecoder

/-- Physical prediction after n genuine successful moving shifts.
The logical lane displacement is unchanged; n counts actual retired
slots, not a new source execution. -/
def texActualMovingCenterAtMaterial {k:Nat}
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat) (n:Nat):Fin k→Int:=
  texActualSignedShiftedCenterMaterial origin reverse (fun l=>n*used l)

theorem texActualMovingCenterAtZeroMaterial {k:Nat}
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat):
    texActualMovingCenterAtMaterial origin reverse used 0=origin :=by
  funext l
  unfold texActualMovingCenterAtMaterial texActualSignedShiftedCenterMaterial
  cases reverse l <;> simp

theorem texActualMovingCenterAtSuccMaterial {k:Nat}
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat) (n:Nat):
    texActualSignedShiftedCenterMaterial (texActualMovingCenterAtMaterial origin reverse used n) reverse used=
      texActualMovingCenterAtMaterial origin reverse used (n+1) :=by
  funext l
  unfold texActualMovingCenterAtMaterial texActualSignedShiftedCenterMaterial
  cases reverse l <;> simp only [Bool.false_eq_true,ite_false,ite_true,Nat.add_mul,Nat.one_mul,Int.natCast_add] <;> omega

theorem texActualMovingCenterAtColumnMaterial {k:Nat}
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat) (n m i:Nat) (l:Fin k):
    texActualSignedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n) reverse m i l=
      texActualSignedWindowColumnMaterial origin reverse m (n*used l+i) l :=
  texActualSuccessfulShiftCoordinateMaterial origin reverse (fun j=>n*used j) m i l

/-- All already retired physical slots retain the current genuine
logical glyphs at the original signed left emission coordinates.
The validity bits are actual physical slot data; inactive glyphs
are immaterial to the later writeback. -/
def TexActualMovingRetiredPayloadMaterial {A k g:Nat}
    (datum:Fin A→Fin k→Fin g×Bool) (A1:Int) (K m n:Nat)
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat)
    (v:TexActualVirtualRecordMaterial k g) (tape:Int→Fin A):Prop:=
  ∀ i<n,∀ l:Fin k,∀ t<m,
    let w:=datum (tape (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) l
    w.2=decide (t<used l) ∧
      (t<used l→w.1=v.data l (texActualSignedWindowColumnMaterial origin reverse m (i*used l+t) l))

/-- An actual m-round child cannot modify any earlier emitted
cell: its attained entering head lies within radius m of the
current predicted center. Existing emitted physical glyphs
therefore represent the same actual exiting record. -/
theorem texActualMovingEarlierEmissionLocalityMaterial {k g:Nat}
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (m cursor n i t:Nat)
    (entry out:TexActualVirtualRecordMaterial k g) (rows:List (Fin k→Fin g))
    (actual:texActualVirtualRun source m cursor entry=some (out,rows))
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat) (l:Fin k)
    (prior:i<n) (active:t<used l) (_mp:0<m)
    (fit:let center:=texActualMovingCenterAtMaterial origin reverse used n
      center l-Int.ofNat m≤entry.head l ∧ entry.head l≤center l+Int.ofNat m):
    out.data l (texActualSignedWindowColumnMaterial origin reverse m (i*used l+t) l)=
      entry.data l (texActualSignedWindowColumnMaterial origin reverse m (i*used l+t) l) :=by
  apply texActualVirtualRunOutsideHeadEnvelopeData source m cursor entry out rows actual l
  have mul:((i+1)*used l)≤n*used l:=Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul,Nat.one_mul] at mul
  have less:i*used l+t<n*used l:=by omega
  have cast:Int.ofNat (i*used l+t)<Int.ofNat (n*used l):=Int.ofNat_lt.mpr less
  dsimp only [texActualMovingCenterAtMaterial,texActualSignedShiftedCenterMaterial] at fit
  unfold texActualSignedWindowColumnMaterial
  cases turn:reverse l with
  | false =>
    simp only [turn,Bool.false_eq_true,ite_false,Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at fit cast ⊢
    exact Or.inl (by omega)
  | true =>
    simp only [turn,ite_true,Int.ofNat_eq_natCast,Int.natCast_add,Int.natCast_mul] at fit cast ⊢
    exact Or.inr (by omega)

/-- Carry the retired strip after the actual child and actual
measured successful shift. Prior strips are held by genuine
physical exterior; the newly retired strip is measured emission
from the same child, with its actual validity bits. -/
theorem texActualMovingRetiredPayloadAfterMeasuredSuccessMaterial {A k g:Nat}
    (datum:Fin A→Fin k→Fin g×Bool) (A1:Int) (K m n:Nat)
    (origin:Fin k→Int) (reverse:Fin k→Bool) (used:Fin k→Nat)
    (source:CommandSchedule (OriginalPaperParallelAction k (Fin g))) (cursor:Nat)
    (entry out:TexActualVirtualRecordMaterial k g) (rows:List (Fin k→Fin g))
    (actual:texActualVirtualRun source m cursor entry=some (out,rows)) (mp:0<m)
    (before after:Int→Fin A)
    (invariant:TexActualMovingRetiredPayloadMaterial datum A1 K m n origin reverse used entry before)
    (fit:∀ l,let center:=texActualMovingCenterAtMaterial origin reverse used n
      center l-Int.ofNat m≤entry.head l ∧ entry.head l≤center l+Int.ofNat m)
    (held:∀ i<n,∀ l:Fin k,∀ t<m,
      datum (after (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) l=
        datum (before (A1+Int.ofNat ((1+i)*(K*m))+Int.ofNat t)) l)
    (emitted:∀ l t,t<used l→datum (after (A1+Int.ofNat ((1+n)*(K*m))+Int.ofNat t)) l=
      (out.data l (texActualSignedWindowColumnMaterial (texActualMovingCenterAtMaterial origin reverse used n) reverse m t l),true))
    (valid:∀ l t,t<m→(datum (after (A1+Int.ofNat ((1+n)*(K*m))+Int.ofNat t)) l).2=decide (t<used l)):
    TexActualMovingRetiredPayloadMaterial datum A1 K m (n+1) origin reverse used out after :=by
  intro i hi l t ht
  dsimp only
  by_cases prior:i<n
  · rw [held i prior l t ht]
    have prev:=invariant i prior l t ht
    refine ⟨prev.1,?_⟩
    intro active
    exact (prev.2 active).trans (texActualMovingEarlierEmissionLocalityMaterial source m cursor n i t entry out rows actual
      origin reverse used l prior active mp (fit l)).symm
  · have eq:i=n:=by omega
    subst i
    refine ⟨valid l t ht,?_⟩
    intro active
    have w:=congrArg Prod.fst (emitted l t active)
    exact w.trans (congrArg (out.data l) (texActualMovingCenterAtColumnMaterial origin reverse used n m t l))

end TwoTapes.Physical.Preparation

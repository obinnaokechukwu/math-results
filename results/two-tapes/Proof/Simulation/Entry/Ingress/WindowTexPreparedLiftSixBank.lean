module
public import WindowTexPreparedChildRawAStartupCodec
public import WindowTexConsumedPackedRawLocalBankLaw

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

abbrev TexPreparedChildB (p b : Nat) :=
  UnitRulerB (TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))

def texPreparedChildRawB {b p : Nat} (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (w : Fin (TexPreparedChildB p b)) : Fin b :=
  texNestedGuideBody hb hp (texHeaderBody hbody (unitRulerOld hret w))

def texPreparedChildReplaceRawB {b p : Nat} (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (w : Fin (TexPreparedChildB p b)) (v : Fin b) : Fin (TexPreparedChildB p b) :=
  let h := unitRulerOld hret w
  let old := texHeaderBody hbody h
  unitRulerPack hret (texHeaderReplaceBody hbody h (texNestedReplaceRawBody hb hp old v))
    (unitRulerBits w)

theorem texPreparedChildReplaceRawBBankFields {b p : Nat} (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (w : Fin (TexPreparedChildB p b)) (v : Fin b) :
    let h := unitRulerOld hret w
    let old := texHeaderBody hbody h
    let w' := texPreparedChildReplaceRawB hb hp hbody hret w v
    let h' := unitRulerOld hret w'
    let new := texHeaderBody hbody h'
    texPreparedChildRawB hb hp hbody hret w'=v ∧
    stationaryTaggedSlotData hp new=stationaryTaggedSlotData hp old ∧
    stationaryTaggedSlotLast new=stationaryTaggedSlotLast old ∧
    unitRulerBits (stationaryTaggedSlotOld hp new)=unitRulerBits (stationaryTaggedSlotOld hp old) ∧
    texHeaderFlags hbody h'=texHeaderFlags hbody h ∧ unitRulerBits h'=unitRulerBits h ∧
    unitRulerBits w'=unitRulerBits w := by
  intro h old w' h' new
  let raw := texNestedReplaceRawBody hb hp old v
  let changed := texHeaderReplaceBody hbody h raw
  have top : h'=changed := (unitRulerPackFields hret changed (unitRulerBits w)).1
  have keepRet : unitRulerBits w'=unitRulerBits w := (unitRulerPackFields hret changed (unitRulerBits w)).2
  have underlying := texHeaderReplaceBodyFields hbody h raw
  have body : new=raw := (congrArg (texHeaderBody hbody) top).trans underlying.1
  have fields := texNestedReplaceRawBodyFields hb hp old v
  refine ⟨?_,?_,?_,?_,?_,?_,keepRet⟩
  · change texNestedGuideBody hb hp new=v
    rw [body]
    exact fields.1
  · rw [body]; exact fields.2.1
  · rw [body]; exact fields.2.2.1
  · rw [body]; exact fields.2.2.2
  · rw [top]; exact underlying.2.1
  · rw [top]; exact underlying.2.2

/-- Same six states, same motions, same intended writes in the
physical raw projection. Read-back raw words are *literal* full
word echoes so a bank does not refresh unrelated protected data. -/
def texPreparedLiftSixBank {a b r p : Nat}
    (hA : 0<ConsumedPackedA a) (hr : 0<r) (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (raw : Table 6 (ConsumedPackedA a) b) :
    Table 6 (TexPreparedChildA r a) (TexPreparedChildB p b) := fun mode wa wb =>
  let ra := texPreparedChildRawA hA hr wa
  let rb := texPreparedChildRawB hb hp hbody hret wb
  let row := raw mode ra rb
  ⟨row.state,
    if row.writeA=ra then wa else texPreparedChildReplaceRawA hA hr wa row.writeA,
    if row.writeB=rb then wb else texPreparedChildReplaceRawB hb hp hbody hret wb row.writeB,
    row.moveA,row.moveB⟩

def texPreparedProjectSixBank {a b r p : Nat}
    (hA : 0<ConsumedPackedA a) (hr : 0<r) (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (x : Configuration 6 (TexPreparedChildA r a) (TexPreparedChildB p b)) :
    Configuration 6 (ConsumedPackedA a) b :=
  ⟨x.state,fun z => texPreparedChildRawA hA hr (x.tapeA z),
    fun z => texPreparedChildRawB hb hp hbody hret (x.tapeB z),x.headA,x.headB⟩

theorem texPreparedLiftSixBankProjection {a b r p : Nat}
    (hA : 0<ConsumedPackedA a) (hr : 0<r) (hb : 0<b) (hp : 0<p)
    (hbody : 0<2*(p*(UnitRulerB b)))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB b))))
    (raw : Table 6 (ConsumedPackedA a) b)
    (seed : Configuration 6 (TexPreparedChildA r a) (TexPreparedChildB p b)) (t : Nat) :
    let lift := texPreparedLiftSixBank hA hr hb hp hbody hret raw
    let project := texPreparedProjectSixBank hA hr hb hp hbody hret
    project (run lift seed t)=run raw (project seed) t := by
  intro lift project
  have push {n m : Nat} (f : Fin n → Fin m) (tape : Int → Fin n)
      (head : Int) (word : Fin n) :
      (fun z => f (overwrite tape head word z))=overwrite (fun z => f (tape z)) head (f word) := by
    funext z
    by_cases eq : z=head <;> simp [overwrite,eq]
  have stepCommute (x : Configuration 6 (TexPreparedChildA r a) (TexPreparedChildB p b)) :
      project (step lift x)=step raw (project x) := by
    let wa := x.tapeA x.headA
    let wb := x.tapeB x.headB
    let ra := texPreparedChildRawA hA hr wa
    let rb := texPreparedChildRawB hb hp hbody hret wb
    let row := raw x.state ra rb
    let putA := if row.writeA=ra then wa else texPreparedChildReplaceRawA hA hr wa row.writeA
    let putB := if row.writeB=rb then wb else texPreparedChildReplaceRawB hb hp hbody hret wb row.writeB
    have aRead : texPreparedChildRawA hA hr putA=row.writeA := by
      by_cases eq : row.writeA=ra
      · exact (congrArg (texPreparedChildRawA hA hr) (ite_eq_left eq)).trans eq.symm
      · exact (congrArg (texPreparedChildRawA hA hr) (ite_eq_right eq)).trans
          (texPreparedChildReplaceRawAFields hA hr wa row.writeA).1
    have bRead : texPreparedChildRawB hb hp hbody hret putB=row.writeB := by
      by_cases eq : row.writeB=rb
      · exact (congrArg (texPreparedChildRawB hb hp hbody hret) (ite_eq_left eq)).trans eq.symm
      · exact (congrArg (texPreparedChildRawB hb hp hbody hret) (ite_eq_right eq)).trans
          (texPreparedChildReplaceRawBBankFields hb hp hbody hret wb row.writeB).1
    have aTape := push (texPreparedChildRawA hA hr) x.tapeA x.headA putA
    have bTape := push (texPreparedChildRawB hb hp hbody hret) x.tapeB x.headB putB
    rw [aRead] at aTape
    rw [bRead] at bTape
    let headA := x.headA+row.moveA.delta
    let headB := x.headB+row.moveB.delta
    exact congrArg₂ (fun aa bb => (⟨row.state,aa,bb,headA,headB⟩ : Configuration 6 (ConsumedPackedA a) b))
      aTape bTape
  induction t with
  | zero => rfl
  | succ t ih =>
    change project (step lift (run lift seed t))=step raw (run raw (project seed) t)
    rw [stepCommute,ih]

end TwoTapes.Physical.Preparation

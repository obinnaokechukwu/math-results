module
public import WindowTexFixedActualSecondCountCodec
public import WindowTexPreparedLiftedLocalBankLaw

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Static maps for the actual two ruling lanes. They combine two
physical scans at the same coordinates, not a tape-wide representation
change. Every unchanged projected output is a whole-word echo. -/
structure TexFixedSecondBankLanes (a b x y : Nat) where
  readA : Fin a → Fin x
  readB : Fin b → Fin y
  putA : Fin a → Fin x → Fin a
  putB : Fin b → Fin y → Fin b
  readPutA : ∀ u v, readA (putA u v)=v
  readPutB : ∀ u v, readB (putB u v)=v

def texFixedSecondLiftBank {n a b x y : Nat} (P : TexFixedSecondBankLanes a b x y)
    (raw : Table n x y) : Table n a b := fun j u v =>
  let ax := P.readA u
  let rawB := P.readB v
  let r := raw j ax rawB
  ⟨r.state,if r.writeA=ax then u else P.putA u r.writeA,
    if r.writeB=rawB then v else P.putB v r.writeB,r.moveA,r.moveB⟩

def texFixedSecondBankProject {n a b x y : Nat} (P : TexFixedSecondBankLanes a b x y)
    (c : Configuration n a b) : Configuration n x y :=
  ⟨c.state,P.readA∘c.tapeA,P.readB∘c.tapeB,c.headA,c.headB⟩

theorem texFixedSecondBankProjectStep {n a b x y : Nat} (P : TexFixedSecondBankLanes a b x y)
    (raw : Table n x y) (c : Configuration n a b) :
    texFixedSecondBankProject P (step (texFixedSecondLiftBank P raw) c)=
      step raw (texFixedSecondBankProject P c) := by
  let r := raw c.state (P.readA (c.tapeA c.headA)) (P.readB (c.tapeB c.headB))
  have hA : P.readA (if r.writeA=P.readA (c.tapeA c.headA) then c.tapeA c.headA
      else P.putA (c.tapeA c.headA) r.writeA)=r.writeA := by
    split
    · rename_i he
      exact he.symm
    · exact P.readPutA _ _
  have hB : P.readB (if r.writeB=P.readB (c.tapeB c.headB) then c.tapeB c.headB
      else P.putB (c.tapeB c.headB) r.writeB)=r.writeB := by
    split
    · rename_i he
      exact he.symm
    · exact P.readPutB _ _
  have A : (fun z => P.readA (overwrite c.tapeA c.headA
      (if r.writeA=P.readA (c.tapeA c.headA) then c.tapeA c.headA
        else P.putA (c.tapeA c.headA) r.writeA) z))=
      overwrite (P.readA∘c.tapeA) c.headA r.writeA := by
    funext z
    by_cases hit : z=c.headA
    · simp only [overwrite,ite_eq_left hit,hA]
    · simp only [overwrite,ite_eq_right hit,Function.comp_apply]
  have B : (fun z => P.readB (overwrite c.tapeB c.headB
      (if r.writeB=P.readB (c.tapeB c.headB) then c.tapeB c.headB
        else P.putB (c.tapeB c.headB) r.writeB) z))=
      overwrite (P.readB∘c.tapeB) c.headB r.writeB := by
    funext z
    by_cases hit : z=c.headB
    · simp only [overwrite,ite_eq_left hit,hB]
    · simp only [overwrite,ite_eq_right hit,Function.comp_apply]
  change (⟨r.state,_,_,c.headA+r.moveA.delta,c.headB+r.moveB.delta⟩ : Configuration n x y)=
    ⟨r.state,_,_,c.headA+r.moveA.delta,c.headB+r.moveB.delta⟩
  exact congrArg₂ (fun ta tb => (⟨r.state,ta,tb,c.headA+r.moveA.delta,c.headB+r.moveB.delta⟩ :
    Configuration n x y)) A B

theorem texFixedSecondBankProjectRun {n a b x y : Nat} (P : TexFixedSecondBankLanes a b x y)
    (raw : Table n x y) (c : Configuration n a b) (t : Nat) :
    texFixedSecondBankProject P (run (texFixedSecondLiftBank P raw) c t)=
      run raw (texFixedSecondBankProject P c) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change texFixedSecondBankProject P (step (texFixedSecondLiftBank P raw)
      (run (texFixedSecondLiftBank P raw) c t))=step raw (run raw (texFixedSecondBankProject P c) t)
    rw [texFixedSecondBankProjectStep,ih]

/-- Instantiation for the concrete equivalent original second ruler
raw banks, below the preserved first short shelf. -/
def texFixedConcreteSecondBankLanes {a b r p : Nat}
    (ha : 0<ConsumedPackedA a) (hb : 0<ConsumedPackedB b)
    (hA : 0<ConsumedPackedA (ConsumedPackedA a)) (hr : 0<r) (hp : 0<p)
    (hB : 0<ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b))))
    (hbody : 0<2*(p*(UnitRulerB (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))
    (hret : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB
      (ConsumedPackedB (UnitRulerB (UnaryShortShelfB (ConsumedPackedB b)))))))) :
    TexFixedSecondBankLanes (TexFixedSecondFullA r a) (TexFixedSecondFullB p b)
      (ConsumedPackedA a) (ConsumedPackedB b) where
  readA := texFixedSecondARead ha hA hr
  readB := texFixedSecondBRead hb hp hB hbody hret
  putA := texFixedSecondAReplace ha hA hr
  putB := texFixedSecondBReplace hb hp hB hbody hret
  readPutA := texFixedSecondAReplaceRead ha hA hr
  readPutB := texFixedSecondBReplaceRead hb hp hB hbody hret

end TwoTapes.Physical.Preparation

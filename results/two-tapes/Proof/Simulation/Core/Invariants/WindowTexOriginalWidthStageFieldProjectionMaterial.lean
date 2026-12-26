module
public import WindowTexOriginalWidthStageWordRefinement

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Only the actual selected width lane of A is projected. All control,
B words and physical coordinates are retained exactly. This is not
an identification of the full A carrier with the inner width word. -/
def texWidthFieldProjectCfgMaterial {A a b : Nat}
    (read : Fin A → Fin a) (c : Configuration 4 A b) :
    Configuration 4 a b :=
  ⟨c.state,fun z => read (c.tapeA z),c.tapeB,c.headA,c.headB⟩

def texWidthFieldProjectRowMaterial {A a b : Nat}
    (read : Fin A → Fin a) (r : Instruction 4 A b) :
    Instruction 4 a b :=
  ⟨r.state,read r.writeA,r.writeB,r.moveA,r.moveB⟩

/-- A projection commutes with the actual single-cell overwrite,
without any injectivity assumption on the decoder. -/
theorem texWidthFieldProjectOverwriteMaterial {A a : Nat}
    (read : Fin A → Fin a) (tape : Int → Fin A)
    (h : Int) (x : Fin A) :
    (fun z => read (overwrite tape h x z)) =
      overwrite (fun z => read (tape z)) h (read x) := by
  funext z
  by_cases hz : z=h
  · simp [overwrite,hz]
  · simp [overwrite,hz]

/-- Each actual four-mode width-stage row commutes with the decoder:
seek and stop hold A; the two paint modes use exactly the selected
width writer. No statement about the other raw A fields is needed. -/
theorem texWidthFieldProjectRowCommutesMaterial {A a b : Nat}
    (read : Fin A → Fin a) (shortLast headerLast : Fin b → Bool)
    (putFull : Fin A → Bool → Bool → Fin A)
    (putRaw : Fin a → Bool → Bool → Fin a)
    (readPut : ∀ x lo hi, read (putFull x lo hi)=putRaw (read x) lo hi)
    (q : Fin 4) (x : Fin A) (y : Fin b) :
    texWidthFieldProjectRowMaterial read
      (texOriginalWidthStageWordRefinement shortLast headerLast putFull q x y) =
      texOriginalWidthStageWordRefinement shortLast headerLast putRaw q (read x) y := by
  by_cases hz : q=0
  · subst q
    simp only [texOriginalWidthStageWordRefinementSeek,texWidthFieldProjectRowMaterial]
  · by_cases ha : q=1 ∨ q=2
    · simp only [texOriginalWidthStageWordRefinementPaint shortLast headerLast putFull q ha,
        texOriginalWidthStageWordRefinementPaint shortLast headerLast putRaw q ha,
        texWidthFieldProjectRowMaterial,readPut]
    · simp only [texOriginalWidthStageWordRefinement,hz,ha,ite_false,
        texWidthFieldProjectRowMaterial]

/-- Literal one paid physical tick, with its two heads and all B words
unchanged by the projection. The only algebraic premise is the actual
selected width setter readback equation. -/
theorem texWidthFieldProjectStepMaterial {A a b : Nat}
    (read : Fin A → Fin a) (shortLast headerLast : Fin b → Bool)
    (putFull : Fin A → Bool → Bool → Fin A)
    (putRaw : Fin a → Bool → Bool → Fin a)
    (readPut : ∀ x lo hi, read (putFull x lo hi)=putRaw (read x) lo hi)
    (c : Configuration 4 A b) :
    let Tfull := texOriginalWidthStageWordRefinement shortLast headerLast putFull
    let Traw := texOriginalWidthStageWordRefinement shortLast headerLast putRaw
    texWidthFieldProjectCfgMaterial read (step Tfull c) =
      step Traw (texWidthFieldProjectCfgMaterial read c) := by
  intro Tfull Traw
  let r := Tfull c.state (c.tapeA c.headA) (c.tapeB c.headB)
  have hr : Traw c.state (read (c.tapeA c.headA)) (c.tapeB c.headB) =
      texWidthFieldProjectRowMaterial read r :=
    (texWidthFieldProjectRowCommutesMaterial read shortLast headerLast putFull putRaw
      readPut c.state (c.tapeA c.headA) (c.tapeB c.headB)).symm
  have hraw : step Traw (texWidthFieldProjectCfgMaterial read c) =
      (⟨r.state,overwrite (fun z => read (c.tapeA z)) c.headA (read r.writeA),
        overwrite c.tapeB c.headB r.writeB,c.headA+r.moveA.delta,c.headB+r.moveB.delta⟩ :
        Configuration 4 a b) := by
    unfold step
    change (let i := Traw c.state (read (c.tapeA c.headA)) (c.tapeB c.headB)
      (⟨i.state,overwrite (fun z => read (c.tapeA z)) c.headA i.writeA,
        overwrite c.tapeB c.headB i.writeB,c.headA+i.moveA.delta,c.headB+i.moveB.delta⟩ :
        Configuration 4 a b)) = _
    (rw [hr]; rfl)
  calc
    _ = (⟨r.state,fun z => read (overwrite c.tapeA c.headA r.writeA z),
        overwrite c.tapeB c.headB r.writeB,c.headA+r.moveA.delta,c.headB+r.moveB.delta⟩ :
        Configuration 4 a b) := rfl
    _ = (⟨r.state,overwrite (fun z => read (c.tapeA z)) c.headA (read r.writeA),
        overwrite c.tapeB c.headB r.writeB,c.headA+r.moveA.delta,c.headB+r.moveB.delta⟩ :
        Configuration 4 a b) :=
      congrArg (fun t => (⟨r.state,t,overwrite c.tapeB c.headB r.writeB,
        c.headA+r.moveA.delta,c.headB+r.moveB.delta⟩ : Configuration 4 a b))
        (texWidthFieldProjectOverwriteMaterial read c.tapeA c.headA r.writeA)
    _ = _ := hraw.symm

/-- Every actual paid prefix of the same initial physical run projects
to the original raw width-stage run at exactly the same tick. -/
theorem texWidthFieldProjectRunMaterial {A a b : Nat}
    (read : Fin A → Fin a) (shortLast headerLast : Fin b → Bool)
    (putFull : Fin A → Bool → Bool → Fin A)
    (putRaw : Fin a → Bool → Bool → Fin a)
    (readPut : ∀ x lo hi, read (putFull x lo hi)=putRaw (read x) lo hi)
    (c : Configuration 4 A b) (n : Nat) :
    let Tfull := texOriginalWidthStageWordRefinement shortLast headerLast putFull
    let Traw := texOriginalWidthStageWordRefinement shortLast headerLast putRaw
    texWidthFieldProjectCfgMaterial read (run Tfull c n) =
      run Traw (texWidthFieldProjectCfgMaterial read c) n := by
  intro Tfull Traw
  induction n with
  | zero => rfl
  | succ n ih =>
    change texWidthFieldProjectCfgMaterial read (step Tfull (run Tfull c n)) =
      step Traw (run Traw (texWidthFieldProjectCfgMaterial read c) n)
    have hs : texWidthFieldProjectCfgMaterial read (step Tfull (run Tfull c n)) =
        step Traw (texWidthFieldProjectCfgMaterial read (run Tfull c n)) :=
      texWidthFieldProjectStepMaterial read shortLast headerLast putFull putRaw
        readPut (run Tfull c n)
    exact hs.trans (congrArg (step Traw) ih)

end TwoTapes.Physical.Preparation

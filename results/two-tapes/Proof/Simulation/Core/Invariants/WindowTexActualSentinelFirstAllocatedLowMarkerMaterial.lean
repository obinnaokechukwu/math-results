module
public import WindowTexRefinedActualSentinelAHomeRows
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Literal flag author on an actually active sentinel row. -/
theorem texActualSentinelActiveFlagMaterial {a b : Nat}
    (home low : Fin a→Bool) (i : Fin 3) (live:i≠2) (x : Fin (2*a)) (y : Fin b) :
    stationarySlotPayload (by decide : 0<2) ((texRefinedSentinelAHomeTable home low i x y).writeA)=
      (if decide (i=0)&&low (stationarySlotOld (by decide : 0<2) x) then (1:Fin 2) else 0) := by
  simp only [texRefinedSentinelAHomeTable,stationarySlotPayload_word,ite_eq_right live]

/-- The sentinel's seen bit is set by the first selected actual
allocated low, not by the second-short ruler or by a guessed
address. While the raw home seek remains live, seen is sticky. -/
theorem texActualSentinelActiveNextMaterial {a b : Nat}
    (home low : Fin a→Bool) (i : Fin 3) (live:i≠2) (x : Fin (2*a)) (y : Fin b)
    (notHome : home (stationarySlotOld (by decide : 0<2) x)=false) :
    (texRefinedSentinelAHomeTable home low i x y).state=
      (if i=1 ∨ (decide (i=0)&&low (stationarySlotOld (by decide : 0<2) x))=true then (1:Fin 3) else 0) := by
  simp [texRefinedSentinelAHomeTable,texActualParkedASeekMaterial,texRefinedSentinelAHomeMode,
    taggedSeekTable,seekSees,live,notHome]

/-- Exact outer endpoint marker of the actual native sentinel
reverse scan. The physical home chart and first allocated-low
chart are on the real initial raw A word. Native raw seek
projection proves the actual head sequence and complete raw
inner A/B custody. The actual local seen control and each
literal flag write are then measured on that same run; the
completed outer A plane has exactly one marker, on the first
allocated low encountered in reverse order. No extra paint
pass or presumed final flags. -/
theorem texActualSentinelMeasuredFirstLowMarkerMaterial {a b : Nat}
    (home low : Fin a→Bool) (c : Configuration 3 (2*a) b) (entry:c.state=0)
    (len firstLow : Nat) (positive:0<len) (_firstFits:firstLow<len)
    (homeChart : ∀ i<len,home (stationarySlotOld (by decide : 0<2)
      (c.tapeA (c.headA-Int.ofNat i)))=decide (i+1=len))
    (lowBefore : ∀ i<firstLow,low (stationarySlotOld (by decide : 0<2)
      (c.tapeA (c.headA-Int.ofNat i)))=false)
    (lowAt : low (stationarySlotOld (by decide : 0<2)
      (c.tapeA (c.headA-Int.ofNat firstLow)))=true) :
    let R:=run (texRefinedSentinelAHomeTable home low) c
    (∀ n≤len,∀ i<n,
      stationarySlotPayload (by decide : 0<2) ((R n).tapeA (c.headA-Int.ofNat i))=
        if i=firstLow then (1:Fin 2) else 0) ∧
    (∀ n≤len,∀ z,(∀ i<n,z≠c.headA-Int.ofNat i)→(R n).tapeA z=c.tapeA z) := by
  intro R
  let addr := fun i:Nat=>c.headA-Int.ofNat i
  let rawSeed:=texRefinedSentinelAHomeProject c
  let rawRun:=run (texActualParkedASeekMaterial (b:=b) home .reverse) rawSeed
  have marker (i : Nat) (hi:i<len) :
      seekSees .a home (fun _ : Fin b=>false)
        (rawSeed.tapeA (SeekSide.aColumn .a .reverse rawSeed.headA i))
        (rawSeed.tapeB (SeekSide.bColumn .a .reverse rawSeed.headB i))=decide (i+1=len) := homeChart i hi
  have rawEntry : rawSeed.state=0 := by
    change texRefinedSentinelAHomeMode c.state=0
    simp [texRefinedSentinelAHomeMode,entry]
  obtain ⟨fields,early,_⟩ := runTaggedSeek .a .reverse home (fun _ : Fin b=>false) rawSeed len positive rawEntry
    marker (fun _=>True) (fun _=>True) (fun _ _=>True.intro) (fun _ _=>True.intro)
  have proj (t : Nat) : texRefinedSentinelAHomeProject (R t)=rawRun t :=
    texRefinedSentinelAHomeRunProjects home low c t
  have reached (t : Nat) (ht:t<len) :
      (R t).headA=addr t ∧
      (∀ z,stationarySlotOld (by decide : 0<2) ((R t).tapeA z)=stationarySlotOld (by decide : 0<2) (c.tapeA z)) ∧
      (R t).state≠2 := by
    have f:=fields t (Nat.le_of_lt ht)
    have p:=proj t
    have pa:=congrArg Configuration.headA p
    have rawAt : (rawRun t).headA=addr t := by
      have h:=f.2.1
      rw [Nat.min_eq_left (by omega : t≤len-1)] at h
      exact h
    refine ⟨pa.trans rawAt,?_,?_⟩
    · intro z
      exact (congrArg (fun x : Configuration 2 a b=>x.tapeA z) p).trans (congrFun f.2.2.2.1 z)
    · intro bad
      have h:=congrArg Configuration.state p
      change texRefinedSentinelAHomeMode (R t).state=(rawRun t).state at h
      have oldEarly : (rawRun t).state=0 := early t ht
      rw [bad,oldEarly] at h
      exact (by decide : (1:Fin 2)≠0) h
  have lowOf (t : Nat) (ht:t<len) :
      low (stationarySlotOld (by decide : 0<2) ((R t).tapeA (R t).headA))=
      low (stationarySlotOld (by decide : 0<2) (c.tapeA (addr t))) := by
    rw [(reached t ht).1,(reached t ht).2.1]
  have control : ∀ t<len,(R t).state=if t≤firstLow then (0:Fin 3) else 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      change c.state=(if 0≤firstLow then (0:Fin 3) else 1)
      simpa only [Nat.zero_le,ite_true] using entry
    | succ t ih =>
      intro ht
      have earlier:t<len := by omega
      have old:=ih earlier
      have r:=reached t earlier
      have noHome : home (stationarySlotOld (by decide : 0<2) ((R t).tapeA (R t).headA))=false := by
        rw [r.1,r.2.1]
        have h:=homeChart t earlier
        change home (stationarySlotOld (by decide : 0<2) (c.tapeA (addr t)))=decide (t+1=len) at h
        have ne:t+1≠len := by omega
        simpa only [ne,decide_false] using h
      have next:=texActualSentinelActiveNextMaterial home low (R t).state r.2.2
        ((R t).tapeA (R t).headA) ((R t).tapeB (R t).headB) noHome
      change (R (t+1)).state=
        (if (R t).state=1 ∨ (decide ((R t).state=0)&&
          low (stationarySlotOld (by decide : 0<2) ((R t).tapeA (R t).headA)))=true then (1:Fin 3) else 0) at next
      rw [lowOf t earlier,old] at next
      by_cases before:t<firstLow
      · have prior : t≤firstLow := by omega
        have cap : t+1≤firstLow := by omega
        have low0:=lowBefore t before
        change low (stationarySlotOld (by decide : 0<2) (c.tapeA (addr t)))=false at low0
        simpa [prior,cap,low0] using next
      · by_cases same:t=firstLow
        · have prior:t≤firstLow := by omega
          have cap:¬t+1≤firstLow := by omega
          have low1 : low (stationarySlotOld (by decide : 0<2) (c.tapeA (addr t)))=true := by
            rw [same]
            exact lowAt
          simpa [prior,cap,low1] using next
        · have prior:¬t≤firstLow := by omega
          have cap:¬t+1≤firstLow := by omega
          simpa [prior,cap] using next
  have writeAt (t : Nat) (ht:t<len) :
      stationarySlotPayload (by decide : 0<2) ((R (t+1)).tapeA (addr t))=
        if t=firstLow then (1:Fin 2) else 0 := by
    let x:=R t
    let row:=texRefinedSentinelAHomeTable home low x.state (x.tapeA x.headA) (x.tapeB x.headB)
    have r:=reached t ht
    have atHead : addr t=x.headA := r.1.symm
    have flag:=texActualSentinelActiveFlagMaterial home low x.state r.2.2 (x.tapeA x.headA) (x.tapeB x.headB)
    change stationarySlotPayload (by decide : 0<2) (overwrite x.tapeA x.headA row.writeA (addr t))=_
    rw [overwrite,ite_eq_left atHead]
    rw [flag]
    change (if decide ((R t).state=0)&&low (stationarySlotOld (by decide : 0<2) ((R t).tapeA (R t).headA))
      then (1:Fin 2) else 0)=_
    rw [lowOf t ht,control t ht]
    by_cases before:t<firstLow
    · have prior:t≤firstLow:=by omega
      have ne:t≠firstLow:=by omega
      have low0:=lowBefore t before
      change low (stationarySlotOld (by decide : 0<2) (c.tapeA (addr t)))=false at low0
      simp [prior,low0,ne]
    · by_cases same:t=firstLow
      · subst t
        have low1 : low (stationarySlotOld (by decide : 0<2) (c.tapeA (addr firstLow)))=true := lowAt
        rw [low1]
        simp
      · have prior:¬t≤firstLow:=by omega
        simp [prior,same]
  have notTouched (t : Nat) (ht:t<len) (z : Int) (ne:z≠addr t) :
      (R (t+1)).tapeA z=(R t).tapeA z := by
    let x:=R t
    let row:=texRefinedSentinelAHomeTable home low x.state (x.tapeA x.headA) (x.tapeB x.headB)
    have hit : x.headA=addr t := (reached t ht).1
    have apart:z≠x.headA:=fun e=>ne (e.trans hit)
    change overwrite x.tapeA x.headA row.writeA z=x.tapeA z
    exact ite_eq_right apart
  constructor
  · intro n
    induction n with
    | zero => intro _ i hi; exact False.elim (Nat.not_lt_zero _ hi)
    | succ n ih =>
      intro hn i hi
      have earlier:n<len:=by omega
      by_cases same:i=n
      · subst i
        exact writeAt n earlier
      · have inside:i<n:=by omega
        have ne:addr i≠addr n:=by
          intro eq
          dsimp [addr] at eq
          omega
        rw [notTouched n earlier (addr i) ne]
        exact ih (by omega) i inside
  · intro n
    induction n with
    | zero => intro _ z _; rfl
    | succ n ih =>
      intro hn z outside
      have earlier:n<len:=by omega
      have ne:z≠addr n:=outside n (Nat.lt_succ_self _)
      rw [notTouched n earlier z ne]
      exact ih (by omega) z (fun i hi=>outside i (by omega))

end TwoTapes.Physical.Preparation

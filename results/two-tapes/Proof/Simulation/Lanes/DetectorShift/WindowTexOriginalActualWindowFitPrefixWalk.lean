module
public import WindowTexOriginalActualWindowLaneFitMeasured
public import WindowTexActualSavedBandInletMeasured
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- Read the actual recovered saved-strip prefix on the current
short A cells; B moves once iff the physically read validity bit
is true, including the last valid cell. No symbol or marker changes. -/
def texOriginalWindowFitPrefixWalkRows {a b : Nat} (valid high : Fin a→Bool) : Table 2 a b :=
  fun q x y=>if q=0 then
    ⟨if high x then 1 else 0,x,y,if high x then .stay else .right,if valid x then .right else .stay⟩
  else ⟨q,x,y,.stay,.stay⟩

theorem texOriginalActualWindowFitPrefixWalk {a b : Nat} (valid high low : Fin a→Bool)
    (c : Configuration 2 a b) (entry : c.state=0) (m used : Nat) (mp : 0<m) (fit : used≤m)
    (chart : ∀ i<m,let w:=c.tapeA (c.headA+Int.ofNat i)
      valid w=decide (i<used) ∧ high w=decide (i+1=m) ∧ low w=decide (i=0))
    (ownsA ownsB : Int→Prop) (leaseA : ∀ i<m,ownsA (c.headA+Int.ofNat i))
    (leaseB : ∀ i≤used,ownsB (c.headB+Int.ofNat i)) :
    let walk := texOriginalWindowFitPrefixWalkRows (b:=b) valid high
    let rewind := signedRulerDriveTable (b:=b) low .left .stay false
    let T := phaseSpliceTable walk rewind (1:Fin 2) (0:Fin 2)
    ReadOnlyBankRun T (phaseSpliceOldCfg 2 c) (m+m) (phaseSpliceNewMode 2 (1:Fin 2))
      c.headA (c.headB+Int.ofNat used) ownsA ownsB := by
  intro walk rewind T
  have echo {d : Nat} (tape : Int→Fin d) (z : Int) : overwrite tape z (tape z)=tape := by
    funext i
    by_cases eq : i=z <;> simp [overwrite,eq]
  have actual (t : Nat) (ht : t≤m) : run walk c t=
      ⟨if t=m then 1 else 0,c.tapeA,c.tapeB,c.headA+Int.ofNat (min t (m-1)),c.headB+Int.ofNat (min t used)⟩ := by
    induction t with
    | zero =>
      rw [ite_eq_right (Nat.ne_of_lt mp),Nat.zero_min,Nat.zero_min,
        show c.headA+Int.ofNat 0=c.headA from Int.add_zero _,
        show c.headB+Int.ofNat 0=c.headB from Int.add_zero _]
      change c=⟨0,c.tapeA,c.tapeB,c.headA,c.headB⟩
      rw [←entry]
    | succ t ih =>
      have lt : t<m := by omega
      have frame := ih (by omega)
      rw [ite_eq_right (Nat.ne_of_lt lt),Nat.min_eq_left (by omega : t≤m-1)] at frame
      change step walk (run walk c t)=_
      rw [frame]
      have ⟨v,h,_⟩ := chart t lt
      unfold step
      dsimp only [walk,texOriginalWindowFitPrefixWalkRows]
      rw [ite_eq_left rfl,v,h,echo,echo]
      have nextA : c.headA+Int.ofNat t+(if decide (t+1=m) then Motion.stay else .right).delta=
          c.headA+Int.ofNat (min (t+1) (m-1)) := by
        by_cases cap : t+1=m
        · rw [decide_eq_true cap]
          have amin : min (t+1) (m-1)=t := by omega
          rw [amin]
          exact Int.add_zero _
        · rw [decide_eq_false cap,Nat.min_eq_left (by omega : t+1≤m-1)]
          change c.headA+(t:Int)+1=c.headA+((t+1:Nat):Int)
          omega
      have nextB : c.headB+Int.ofNat (min t used)+(if decide (t<used) then Motion.right else .stay).delta=
          c.headB+Int.ofNat (min (t+1) used) := by
        by_cases deposit : t<used
        · rw [decide_eq_true deposit,Nat.min_eq_left (by omega : t≤used),
            Nat.min_eq_left (by omega : t+1≤used)]
          change c.headB+(t:Int)+1=c.headB+((t+1:Nat):Int)
          omega
        · rw [decide_eq_false deposit,Nat.min_eq_right (by omega : used≤t),
            Nat.min_eq_right (by omega : used≤t+1)]
          exact Int.add_zero _
      have stateEq : (if decide (t+1=m) then (1:Fin 2) else 0)=
          (if t+1=m then 1 else 0) := by
        by_cases cap : t+1=m <;> simp [cap]
      change (⟨if decide (t+1=m) then 1 else 0,c.tapeA,c.tapeB,
        c.headA+Int.ofNat t+(if decide (t+1=m) then Motion.stay else .right).delta,
        c.headB+Int.ofNat (min t used)+(if decide (t<used) then Motion.right else .stay).delta⟩ :
        Configuration 2 a b)=_
      rw [stateEq,nextA,nextB]
  have finish : run walk c m=⟨1,c.tapeA,c.tapeB,c.headA+Int.ofNat (m-1),c.headB+Int.ofNat used⟩ := by
    rw [actual m le_rfl,ite_eq_left rfl,Nat.min_eq_right (Nat.sub_le _ _),Nat.min_eq_right fit]
  have first : ReadOnlyBankRun walk c m 1 (c.headA+Int.ofNat (m-1)) (c.headB+Int.ofNat used) ownsA ownsB := by
    refine ⟨?_,finish,?_⟩
    · intro t ht
      rw [actual t ht.le,ite_eq_right (Nat.ne_of_lt ht)]
      change (0:Fin 2)≠1
      decide
    · intro t ht
      rw [actual t ht]
      exact ⟨leaseA _ ((Nat.min_le_right _ _).trans_lt (Nat.sub_lt mp (by decide))),leaseB _ (Nat.min_le_right _ _)⟩
  let x : Configuration 2 a b := ⟨0,c.tapeA,c.tapeB,c.headA+Int.ofNat (m-1),c.headB+Int.ofNat used⟩
  have addr (i : Nat) (hiI : i<m) : signedRulerAddress x.headA .left i=c.headA+Int.ofNat (m-1-i) := by
    change c.headA+((m-1:Nat):Int)+(-1)*(i:Int)=c.headA+((m-1-i:Nat):Int)
    omega
  have sees (i : Nat) (hiI : i<m) : low (x.tapeA (signedRulerAddress x.headA .left i))=decide (i+1=m) := by
    rw [addr i hiI]
    exact ((chart _ (by omega)).2.2).trans (decide_eq_decide.mpr (by omega))
  obtain ⟨early,done,visits⟩ := signedRulerDriveRun low .left .stay false x m mp rfl sees ownsA ownsB
    (fun i hiI=>by rw [addr i hiI]; exact leaseA _ (by omega))
    (fun i _=>by simpa [x,signedRulerAddress,Motion.delta] using leaseB used le_rfl)
  have second : ReadOnlyBankRun rewind x m 1 c.headA (c.headB+Int.ofNat used) ownsA ownsB := by
    refine ⟨?_,?_,visits⟩
    · intro t ht
      rw [early t ht]
      change (0:Fin 2)≠1
      decide
    · rw [done,addr _ (by omega)]
      simp [x,signedRulerAddress,Motion.delta]
  exact readOnlyBankAppend walk rewind c m m (1:Fin 2) (0:Fin 2) (1:Fin 2)
    (c.headA+Int.ofNat (m-1)) (c.headB+Int.ofNat used) c.headA (c.headB+Int.ofNat used)
    ownsA ownsB first second mp

end TwoTapes.Physical.Preparation

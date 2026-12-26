module
public import WindowTexRefinedActualFullBpPut
import Lean.Elab.Tactic.Omega

@[expose] public section
namespace TwoTapes.Physical.Preparation
open TwoTapes.Physical.WindowReturnTransfer.CounterFallback

/-- The real two-ended Bp author deliberately sets both original h
and Bc−1. The original first direct stage seeks the parent home
only on the strictly smaller Bc−2 corridor. This derives both
physical home-chart premises of that stage from the actual Bp
chart and the literal selected frame geometry. -/
theorem texActualSelectedBpHomeChartsMaterial {b p g : Nat}
    (hg : 0<g) (h0 : 0<2*b) (hc : 0<TexFixedArithBase b)
    (hb : 0<ConsumedPackedB (TexFixedArithBase b)) (hp : 0<p) (hB : 0<TexFixedArithRaw b)
    (hd : 0<2*(p*(UnitRulerB (TexFixedArithRaw b))))
    (hr : 0<TexChildHeaderAlphabet (2*(p*(UnitRulerB (TexFixedArithRaw b)))))
    (tape : Int → Fin (TexEpochRecordGuideSize g*TexFixedArithFullB p b))
    (h Bc : Int) (n L m s : Nat) (mp : 0<m)
    (layout : Bc=h+Int.ofNat s+Int.ofNat (4*L+1+(n+2)*m))
    (guideChart : ∀ z,h≤z → z≤Bc-1 →
      texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (tape z)=
        (if z=h ∨ z=Bc-1 then 1 else 0)) :
    let gr:=texEpochRecordGuidePos hg
    let home:=fun w : Fin (TexFixedArithFullB p b)=>
      decide (stationarySlotPayload (by decide : 0<2)
        (consumedPackedKeepB h0 (texFixedArithBRead hc hb hp hB hd hr w))=(1:Fin 2))
    (∀ z,h≤z → z≤Bc-2 → home (stationarySlotOld gr (tape z))=decide (z=h)) ∧
    (∀ i≤s+4*L,home (stationarySlotOld gr (tape (h+Int.ofNat i)))=decide (i=0)) := by
  intro gr home
  have interior : ∀ z,h≤z → z≤Bc-2 → home (stationarySlotOld gr (tape z))=decide (z=h) := by
    intro z low high
    change decide (texRefinedActualFullBpRead hg h0 hc hb hp hB hd hr (tape z)=1)=decide (z=h)
    rw [guideChart z low (by omega)]
    have right : z≠Bc-1 := by omega
    by_cases atHome : z=h
    · simp [atHome]
    · simp [atHome,right]
  refine ⟨interior,?_⟩
  intro i cap
  have blockPos : 1≤(n+2)*m := Nat.succ_le_of_lt (Nat.mul_pos (by omega) mp)
  have castBlock : (1:Int)≤Int.ofNat ((n+2)*m) := Int.ofNat_le.mpr blockPos
  have castCap : Int.ofNat i≤Int.ofNat (s+4*L) := Int.ofNat_le.mpr cap
  have right : h+Int.ofNat i≤Bc-2 := by
    rw [layout]
    change h+(i:Int)≤h+(s:Int)+((4*L+1+(n+2)*m:Nat):Int)-2
    have sum : ((s+4*L:Nat):Int)=(s:Int)+((4*L:Nat):Int) := Int.natCast_add _ _
    have geom : ((4*L+1+(n+2)*m:Nat):Int)=((4*L:Nat):Int)+1+(((n+2)*m:Nat):Int) :=
      (Int.natCast_add _ _).trans (congrArg (fun v : Int=>v+(((n+2)*m:Nat):Int)) (Int.natCast_add_one _))
    have cap' : (i:Int)≤(s:Int)+((4*L:Nat):Int) := by
      change (i:Int)≤((s+4*L:Nat):Int) at castCap
      rw [sum] at castCap
      exact castCap
    have block' : (1:Int)≤(((n+2)*m:Nat):Int) := castBlock
    rw [geom]
    omega
  have lower : h≤h+Int.ofNat i := by
    change h≤h+(i:Int)
    have nn : 0≤(i:Int) := Int.natCast_nonneg i
    omega
  have tag:=interior (h+Int.ofNat i) lower right
  rw [tag]
  by_cases zero : i=0
  · simp [zero]
  · have away : h+Int.ofNat i≠h := by
      change h+(i:Int)≠h
      omega
    rw [decide_eq_false away,decide_eq_false zero]

end TwoTapes.Physical.Preparation

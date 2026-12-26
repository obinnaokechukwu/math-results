module
public import WindowTexOriginalOwnedSlotCounterAdvanceRows
public import WindowTexOriginalOwnedSlotCounterRippleValue
public import WindowPhysicalConservativePhaseSplice

@[expose] public section
namespace TwoTapes.Physical.Preparation

/-- Compact physical certificate at the actual attained ending
flag, expressed with independent typed literal readers rather
than the expanded selected alphabet. All fields are observations
of the same flag image and its earlier live input, not a grant
or a hypothetical endpoint. -/
structure TexActualMovingEarnedFlagChartMaterial {Q A B raw k g:Nat}
    (mode:Fin Q)(Aj Bp W Bc ALo:Int)(m K u j:Nat)
    (low home cap:Fin A → Bool)(left:Fin B → Bool)
    (laneGuide:Fin B → Fin (k+1) → Bool)(guide:Fin B → Bool)
    (F:TexSlotCounterLens B raw)(word:Fin B → Fin k → Fin g×Bool)
    (reverse:Fin k → Bool)(expected:Fin k → Nat → Fin g×Bool)
    (before flag:Configuration Q A B):Prop where
  modeNow:flag.state=mode
  headA:flag.headA=Aj
  headLow:W+Int.ofNat (6*m)≤flag.headB
  headHigh:flag.headB≤Bc-1
  exteriorA:∀ z,z<Aj∨Aj+Int.ofNat (K*m)≤z → flag.tapeA z=before.tapeA z
  beforeW:∀ z,z<W → flag.tapeB z=before.tapeB z
  tile:∀ i<K*m,low (flag.tapeA (Aj+Int.ofNat i))=decide (i=0)∧home (flag.tapeA (Aj+Int.ofNat i))=false
  flagNow:cap (flag.tapeA Aj)=true
  leftNow:∀z,W≤z → z≤Bc-2 → left (flag.tapeB z)=decide (z=W)
  signNow:∀ l:Fin k,laneGuide (flag.tapeB (W+Int.ofNat (8*m+1+l.val))) (Fin.last k)=reverse l
  wallNow:∀ i≤6*m,laneGuide (flag.tapeB (W+Int.ofNat i)) (Fin.last k)=decide (i=6*m)
  rightNow:∀ z,W≤z → z≤Bc-1 → guide (flag.tapeB z)=decide (z=Bc-1)
  homeNow:∀ z,Bp≤z → z≤Bc-2 → guide (flag.tapeB z)=decide (z=Bp)
  rulerNow:∀ i<u,let w:=flag.tapeB (ALo+Int.ofNat i);F.lo w=decide (i=0)∧F.hi w=decide (i+1=u)
  indexNow:texSlotCounterValue u (fun i=>F.digit (flag.tapeB (ALo+Int.ofNat i)))=j
  zeroNow:∀ l:Fin k,∀ z,W+Int.ofNat (6*m)≤z → z≤Bc-2 → laneGuide (flag.tapeB z) l.castSucc=false
  windowNow:∀ l i,i≤6*m → word (flag.tapeB (W+Int.ofNat i)) l=expected l i

end TwoTapes.Physical.Preparation

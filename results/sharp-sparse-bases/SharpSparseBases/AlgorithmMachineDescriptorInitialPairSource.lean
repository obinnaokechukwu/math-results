module
public import SharpSparseBases.AlgorithmMachineDescriptorInitialPair
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorInitialPair
open Turing CountedStackCompiler
open ConditionalTM2 (Ticks)
open DescriptorCanonicalRanks DescriptorDataBound DescriptorInitialTerms
open DescriptorRankConsumer (initialRank rankPrice)
open DescriptorRankStream (hitRoute pairRoute penaltyRoute)
open DescriptorInitialScoreLink (scoreStart magnitudeBank)
open SharpSparseBases.Algorithm
def jPhase:SPhase:=.gen (.penalty (DescriptorFamilies.startRank 5 _))
def kPhase:SPhase:=.gen (.pair (DescriptorFamilies.startRank 3 _))
noncomputable def jMachine (g k:ℕ):DescriptorFamilies.Phase→DescriptorFamilies.Stmt:=
  DescriptorFamilies.machine (decide (0<g*k)) true false true true
noncomputable def jStart {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q):
    DescriptorInitialScoreLink.Cfg:=
  let D:=DescriptorRadixInit.dim R C N B
  let V:=RawScoreLoop.initialWidth R C N B g k
  let count:=(hits R hR).length+(penalties R B N hP).length
  let ts:=jterms g k I marks hR hP
  let ini:=DescriptorFamilies.state I marks y c k (g*k) 0 ([]:List (ColumnToken B N)) V (count-1) [false]
    (initialRank (K:=1) D).stk (initialRank (K:=3) D).stk (initialRank (K:=5) D).stk
  DescriptorInitialScoreLink.cfg (some jPhase) none ini (scoreStart V) (OnesWire.input V ts.length).stk
noncomputable def kStart {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ) (hK:∀q,0<DescriptorRanks.pairedRad R C q):
    DescriptorInitialScoreLink.Cfg:=
  let D:=DescriptorRadixInit.dim R C N B
  let V:=RawScoreLoop.initialWidth R C N B g k
  let ts:=kterms (B:=B) k I marks hK
  let ini:=DescriptorFamilies.state I marks y c k 0 (-1) ([]:List (ColumnToken B N)) V ((pairs R C hK).length-1) [false]
    (initialRank (K:=1) D).stk (initialRank (K:=3) D).stk (initialRank (K:=5) D).stk
  DescriptorInitialScoreLink.cfg (some kPhase) none ini (scoreStart V) (OnesWire.input V ts.length).stk
noncomputable def priceJ {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (g k:ℕ) (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q):ℕ:=
  let D:=DescriptorRadixInit.dim R C N B
  let V:=RawScoreLoop.initialWidth R C N B g k
  let hs:=hits R hR
  let ps:=penalties R B N hP
  let ts:=jterms g k I marks hR hP
  let jobs:=RawScoreLoop.sourceJobs (k+2) (N+4) 0 (9*(N+1)) V ([]:List (ColumnToken B N)) (columnSupports B N) ts
  let ds:=List.replicate ts.length 1
  rankPrice (by decide : 0<5) penaltyRoute D X+ps.length*(PenaltySourceState.cycleClock (P X)+1)+3+
    (rankPrice (by decide : 0<1) hitRoute D X+hs.length*(DescriptorTupleEmit.cycleClock 1 (P X)+1)+3)+1+
    (2*V+2+ts.length*(2*(OnesWire.oneRecord V).length+4)+2)+(RawScoreLoop.price ds jobs+5*V+8)
noncomputable def priceK {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (g k:ℕ) (hK:∀q,0<DescriptorRanks.pairedRad R C q):ℕ:=
  let D:=DescriptorRadixInit.dim R C N B
  let V:=RawScoreLoop.initialWidth R C N B g k
  let ks:=pairs R C hK
  let ts:=kterms (B:=B) k I marks hK
  let jobs:=RawScoreLoop.sourceJobs (k+2) (N+4) 0 (9*(N+1)) V ([]:List (ColumnToken B N)) (columnSupports B N) ts
  let ds:=List.replicate ts.length 1
  rankPrice (by decide : 0<3) pairRoute D X+ks.length*(DescriptorTupleEmit.cycleClock 3 (P X)+1)+4+
    (2*V+2+ts.length*(2*(OnesWire.oneRecord V).length+4)+2)+(RawScoreLoop.price ds jobs+5*V+8)
noncomputable def initial {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q):Cfg:=
  let V:=RawScoreLoop.initialWidth R C N B g k
  cfg (some (.j jPhase)) none
    (owners (jStart I marks y c g k hR hP).stk (kStart (B:=B) I marks y c g k hK).stk
      (WeightedScale.input V 0 (g*k)).stk)
def jOwner:Bank:=scoreSlot false magnitudeBank
def commonOwner:Bank:=scaleSlot .out

theorem encoded_source {R C N B:ℕ} (X:ℕ) (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (i j:Fin B) (a d:Fin N) (g k:ℕ)
    (hy:y.val=0) (hc:c.val=0) (hi:i.val=0) (hj:j.val=0) (ha:a.val=0) (hd:d.val=0)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q)
    (hRX:R≤X) (hCX:C≤X) (hNX:N≤X) (hX:RawArgmax.integerScalar R C N B g k≤X):
    let V:=RawScoreLoop.initialWidth R C N B g k
    let J:=WeightedIntegerScore.Jnum B g k I marks
    let K:=(WeightedIntegerScore.Knum B k I marks).natAbs
    ∃ n≤priceJ X I marks g k hR hP+priceK (B:=B) X I marks g k hK+20*V^2+18*V+13,
      ∃ s:Bank→List Bool,
      Ticks (TM2.step (machine (jMachine g k) DescriptorInitialTerms.kMachine kPhase)) n
      (initial I marks y c g k hR hP hK) (cfg none (some (decide (0≤J))) s) ∧
      s jOwner=(bits V J.natAbs).reverse ∧
      s commonOwner=(bits V (2*(K*(g*k)))).reverse:=by
  intro V J K
  obtain ⟨nj,hnj,hjRun,hjSign,hjWord⟩:=DescriptorInitialScoreLink.encoded_initial_j X I marks y c i j a d g k hi hj ha hd hR hP hRX hCX hNX hX
  obtain ⟨nk,hnk,hkRun,hkSign,hkWord⟩:=DescriptorInitialScoreLink.encoded_initial_k X I marks y c i j a d g k hy hc hi hj ha hd hK hRX hCX hNX hX
  have hN:0<N:=Nat.zero_lt_of_lt a.isLt
  have hRpos:0<R:=Nat.zero_lt_of_lt y.isLt
  obtain ⟨hKfit,hGfit,hPfit,_⟩:=WeightedScale.source_fits (b:=B) hN hRpos g k I marks
  have hkTrue:decide (0≤WeightedIntegerScore.Knum B k I marks)=true:=decide_eq_true (WeightedScale.Knum_nonneg hN k I marks)
  rw [hkTrue] at hkSign
  let jIn:=jStart I marks y c g k hR hP
  let kIn:=kStart (B:=B) I marks y c g k hK
  classical
  have hjEx:∃ jo:SBank→List Bool,Ticks (TM2.step (DescriptorInitialScoreLink.machine (jMachine g k))) nj
      ⟨some jPhase,none,jIn.stk⟩ ⟨none,some (decide (0≤J)),jo⟩ ∧
      jo magnitudeBank=(bits V J.natAbs).reverse:=by
    refine ⟨_,?_,hjWord⟩
    convert hjRun using 1 <;> first | rfl | congr 1
    exact hjSign.symm
  obtain ⟨jo,hjo,hJWord⟩:=hjEx
  have hkEx:∃ ko:SBank→List Bool,Ticks (TM2.step (DescriptorInitialScoreLink.machine DescriptorInitialTerms.kMachine)) nk
      ⟨some kPhase,none,kIn.stk⟩ ⟨none,some true,ko⟩ ∧ ko magnitudeBank=(bits V K).reverse:=by
    refine ⟨_,?_,hkWord⟩
    convert hkRun using 1 <;> first | rfl | congr 1
    exact hkSign.symm
  obtain ⟨ko,hko,hKWord⟩:=hkEx
  obtain ⟨n,hn,h⟩:=encoded_pair (jMachine g k) DescriptorInitialTerms.kMachine (decide (0≤J)) jPhase kPhase
    jIn.stk kIn.stk jo ko V K (g*k) nj nk hjo hko hKWord hKfit hGfit hPfit
  let s:=owners jo (Function.update ko magnitudeBank []) (WeightedScale.output V (g*k) (K*(g*k))).stk
  have e:(owners jIn.stk kIn.stk (WeightedScale.input V K (g*k)).stk)=
      (initial I marks y c g k hR hP hK).stk:=by
    funext b;cases b with
    | inl q=>rcases q with ⟨b,q⟩;cases b <;> rfl
    | inr b=>
      rcases b with ⟨b,hb⟩
      cases b with
      | out=>rfl
      | mul b=>cases b <;> first | rfl | exact False.elim (hb rfl)
  refine ⟨n,?_,s,?_,hJWord,rfl⟩
  · change nj≤priceJ X I marks g k hR hP at hnj
    change nk≤priceK (B:=B) X I marks g k hK at hnk
    omega
  · rw [e] at h
    exact h
end SharpSparseBases.Algorithm.Binary.DescriptorInitialPair

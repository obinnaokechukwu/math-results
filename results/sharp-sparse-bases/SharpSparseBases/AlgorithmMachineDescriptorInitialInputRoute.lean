module
public import SharpSparseBases.AlgorithmMachineDescriptorInitialPairSource
public import SharpSparseBases.AlgorithmMachineDescriptorFamiliesFinite
import Mathlib.Tactic

/-! Exact finite fanout route for initial J/K contexts. It uses each
original grid table and each numeric/template word from a single source
owner. No output from either score computation is an input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorInitialPair
open SharpSparseBases.Algorithm
open DescriptorCanonicalRanks DescriptorInitialTerms
open DescriptorInitialScoreLink (magnitudeBank scoreStart)
inductive Source | empty | sentinel | context (i:Fin 20) | dim (i:Fin 4)
  | tableI | tableM | tableY | pairCap | pairQuery | zeroV
  | count (side:Bool) | index (side:Bool) | gkMSB | gkLSB | oneV
  deriving DecidableEq,Repr,Fintype
def jobRoute:DescriptorJob.Bank→Source
 | .core (.raw .prefix)=>.sentinel
 | .core (.desc .tableI)=>.tableI
 | .core (.desc .tableM)=>.tableM
 | .writer none=>.sentinel
 | _=>.empty
def baseRoute (side:Bool):PenaltyTupleCore.Bank→Source
 | .base (some (.source i))=>if i=19 then .index side else .context i
 | .base (some (.child b))=>jobRoute b
 | .pchild b=>if b=PenaltyContext.tableBank then .tableY else .empty
 | .mag .common=>if side then .zeroV else .gkMSB
 | .mag .zero=>.zeroV
 | .mag .jmag=>if side then .oneV else .zeroV
 | _=>.empty
def genRoute (side:Bool):DescriptorFamilyLayout.Bank→Source
 | .base b=>baseRoute side b
 | .pairCap=>.pairCap
 | .pairQuery=>.pairQuery
 | .dim i=>.dim i
 | .hitRank .out | .pairRank .out | .penaltyRank .out=>.sentinel
 | _=>.empty
def scoreRoute:ScoreMagnitude.Bank→Source
 | .score (.inr (.inl _))=>.zeroV
 | b=>if b=DescriptorInitialScoreLink.den then .sentinel else .empty
def denRoute (side:Bool):OnesWire.Bank→Source
 | .width=>.zeroV | .record=>.sentinel | .count=>.count side | .out=>.sentinel | _=>.empty
def initialRoute (side:Bool):SBank→Source
 | .gen b=>genRoute side b
 | .score b=>scoreRoute b.val
 | .one b=>denRoute side b.val
def inputRoute:Bank→Source
 | .inl (side,b)=>initialRoute side b
 | .inr b=>if b.val=.mul .factor then .gkLSB else .empty
def countJ (R B N:ℕ) (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q):ℕ:=
  (hits R hR).length+(penalties R B N hP).length
def sourceWords {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q):Source→List Bool:=
  let V:=RawScoreLoop.initialWidth R C N B g k
  fun
  | .empty=>[] | .sentinel=>[false]
  | .context i=>PenaltySourceState.blank y c k ([]:List (ColumnToken B N)) V 0 i
  | .dim i=>DescriptorRadixInit.words (DescriptorRadixInit.dim R C N B) i
  | .tableI=>DenseRowRead.dense I | .tableM=>DenseRowRead.markedDense I marks
  | .tableY=>CellMarkPenalty.table marks
  | .pairCap=>DescriptorFamilies.capWord k | .pairQuery=>DescriptorFamilies.queryWord k
  | .zeroV=>List.replicate V false
  | .count false=>List.replicate (countJ R B N hR hP) false
  | .count true=>List.replicate (pairs R C hK).length false
  | .index false=>List.replicate (countJ R B N hR hP-1) false
  | .index true=>List.replicate ((pairs R C hK).length-1) false
  | .gkMSB=>(bits V (g*k)).reverse | .gkLSB=>bits V (g*k)
  | .oneV=>(bits V 1).reverse

theorem jobRoute_exact (pre:List ℕ) (tableI tableM:List Bool) (h:pre=[]):
  ∀ b,DescriptorContext.persistent pre tableI tableM [false] b=
    (match jobRoute b with | .sentinel=>[false] | .tableI=>tableI | .tableM=>tableM | _=>[]):=by
  subst pre
  intro b
  cases b with
  | writer b=>cases b <;> rfl
  | core b=>cases b with
    | raw b=>cases b <;> rfl
    | desc b=>cases b <;> rfl
    | tag b=>rfl
    | factor b=>rfl
theorem baseRoute_exact {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q) (side:Bool) (b:PenaltyTupleCore.Bank):
    let V:=RawScoreLoop.initialWidth R C N B g k
    let idx:=if side then (pairs R C hK).length-1 else countJ R B N hR hP-1
    sourceWords I marks y c g k hR hP hK (baseRoute side b)=
      DescriptorFamilies.baseState I marks y c k (if side then 0 else g*k) (if side then -1 else 0)
      ([]:List (ColumnToken B N)) V idx [false] b:=by
  intro V idx
  cases b with
  | base b=>
    cases b with
    | none=>rfl
    | some b=>
      cases b with
      | work=>rfl
      | child b=>
        change sourceWords I marks y c g k hR hP hK (jobRoute b)=
          DescriptorContext.persistent [] (DenseRowRead.dense I) (DenseRowRead.markedDense I marks) [false] b
        cases b with
        | writer b=>cases b <;> rfl
        | core b=>cases b with
          | raw b=>cases b <;> rfl
          | desc b=>cases b <;> rfl
          | tag b=>rfl
          | factor b=>rfl
      | source b=>
        change sourceWords I marks y c g k hR hP hK (if b=19 then .index side else .context b)=
          PenaltySourceState.blank y c k ([]:List (ColumnToken B N)) V idx b
        by_cases hb:b=19
        · subst b
          rw [ite_eq_left rfl]
          cases side <;> rfl
        · rw [ite_eq_right hb]
          simp [sourceWords,PenaltySourceState.blank,Function.update_of_ne hb,V]
  | pchild b=>
    change sourceWords I marks y c g k hR hP hK (if b=PenaltyContext.tableBank then .tableY else .empty)=
      PenaltyContext.persistent (CellMarkPenalty.table marks) b
    by_cases hb:b=PenaltyContext.tableBank <;> simp [hb,sourceWords,PenaltyContext.persistent]
  | mag b=>
    cases b <;> cases side <;> first | rfl | simp [sourceWords,baseRoute,DescriptorFamilies.baseState,PenaltyTupleLoop.cfg,PenaltyTupleCore.owners,
      DescriptorWeight.mag,OnesWire.bits_zero_word,List.reverse_replicate,V]
  | pwork=>rfl
  | wwork=>rfl
theorem genRoute_exact {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q) (side:Bool) (b:DescriptorFamilyLayout.Bank):
    let V:=RawScoreLoop.initialWidth R C N B g k
    let D:=DescriptorRadixInit.dim R C N B
    let idx:=if side then (pairs R C hK).length-1 else countJ R B N hR hP-1
    sourceWords I marks y c g k hR hP hK (genRoute side b)=
      DescriptorFamilies.state I marks y c k (if side then 0 else g*k) (if side then -1 else 0)
      ([]:List (ColumnToken B N)) V idx [false]
      (DescriptorRankConsumer.initialRank (K:=1) D).stk (DescriptorRankConsumer.initialRank (K:=3) D).stk
      (DescriptorRankConsumer.initialRank (K:=5) D).stk b:=by
  intro V D idx
  cases b with
  | base b=>exact baseRoute_exact I marks y c g k hR hP hK side b
  | hitRank b=>cases b <;> first | rfl | (rename_i b;cases b <;> rfl)
  | pairRank b=>cases b <;> first | rfl | (rename_i b;cases b <;> rfl)
  | penaltyRank b=>cases b <;> first | rfl | (rename_i b;cases b <;> rfl)
  | _=>rfl
theorem scoreRoute_exact {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q) (b:ScoreMagnitude.Bank) (hb:b≠DescriptorInitialScoreLink.stream):
    sourceWords I marks y c g k hR hP hK (scoreRoute b)=scoreStart (RawScoreLoop.initialWidth R C N B g k) b:=by
  cases b with
  | mag b=>rfl
  | score b=>
    cases b with
    | inr b=>
      cases b with
      | inl q=>cases q <;> simp [sourceWords,scoreRoute,scoreStart,ScoreMagnitude.input,ScoreMagnitude.owners,
          RawScoreLoop.input,RawScoreLoop.cfg,RawScoreLoop.owners,OnesWire.bits_zero_word,DescriptorInitialScoreLink.den]
      | inr q=>
        cases q with
        | false=>exact False.elim (hb rfl)
        | true=>rfl
    | inl b=>
      by_cases h:b=RawScoreLoop.denominatorBank
      · subst b;rfl
      · simp [scoreRoute,sourceWords,scoreStart,DescriptorInitialScoreLink.den,ScoreMagnitude.input,ScoreMagnitude.owners,
          RawScoreLoop.input,RawScoreLoop.cfg,RawScoreLoop.owners,h]
theorem initialRoute_exact {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q) (side:Bool) (b:SBank):
    sourceWords I marks y c g k hR hP hK (initialRoute side b)=
      (if side then (kStart (B:=B) I marks y c g k hK).stk else (jStart I marks y c g k hR hP).stk) b:=by
  cases b with
  | gen b=>
    have e:=genRoute_exact I marks y c g k hR hP hK side b
    cases side <;> exact e
  | score b=>
    have e:=scoreRoute_exact I marks y c g k hR hP hK b.val b.property
    cases side <;> exact e
  | one b=>
    rcases b with ⟨b,hb⟩
    cases b <;> cases side <;> first | rfl |
      simp [initialRoute,denRoute,sourceWords,jStart,kStart,DescriptorInitialScoreLink.cfg,DescriptorInitialScoreLink.owners,
        OnesWire.input,OnesWire.cfg,OnesWire.owners,jterms,kterms,countJ]
theorem inputRoute_exact {R C N B:ℕ} (I:Fin R→Finset (Fin N)) (marks:Fin R→Fin N→Finset (Fin C))
    (y:Fin R) (c:Fin C) (g k:ℕ)
    (hR:∀q,0<DescriptorRanks.hitRad R q) (hP:∀q,0<DescriptorRanks.penaltyRad R B N q)
    (hK:∀q,0<DescriptorRanks.pairedRad R C q):
    ∀ b,sourceWords I marks y c g k hR hP hK (inputRoute b)=(initial I marks y c g k hR hP hK).stk b:=by
  intro b
  cases b with
  | inl b=>
    rcases b with ⟨side,b⟩
    have e:=initialRoute_exact I marks y c g k hR hP hK side b
    cases side <;> exact e
  | inr b=>
    rcases b with ⟨b,hb⟩
    cases b with
    | out=>rfl
    | mul b=>cases b <;> first | rfl | exact False.elim (hb rfl) | (rename_i b;cases b <;> rfl)
end SharpSparseBases.Algorithm.Binary.DescriptorInitialPair

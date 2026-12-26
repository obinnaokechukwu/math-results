module
public import SharpSparseBases.AlgorithmMachinePivotRowMarks
public import SharpSparseBases.AlgorithmMachinePivotBaseSource
public import SharpSparseBases.AlgorithmMachinePivotWideFilter
import Mathlib.Tactic
/-! Actual one dense-class pivot attempt. Row-mask, dense-class, incidence,
weight, base numerator and all-column/allowed mask owners are aliased
between the already exact physical children. In particular the base
numerator is produced by a real paid weighted scan, never supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotDenseCandidate
open SharpSparseBases.Algorithm WeightedGreedy
open scoped BigOperators
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank (K:ℕ) | rows (b:PivotRowMarks.Bank K) | occ (b:PivotOccupancyScan.Bank K)
  | base (b:PivotBaseDot.Bank) | filter (b:PivotFilteredCandidate.Bank)
deriving DecidableEq,Repr,Fintype
inductive Phase (K:ℕ) | rows (p:PivotRowMarks.Phase K) | occ (p:PivotOccupancyScan.Phase K)
  | base (p:PivotBaseDot.Phase) | filter (p:PivotFilteredCandidate.Phase) | resetFilter | done
deriving DecidableEq,Repr
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
abbrev Store (K:ℕ):=Bank K→List Bool
def rowsLayout (K:ℕ):Layout (@PivotRowMarks.Alphabet K) (@Alphabet K):=
  ⟨⟨Bank.rows,fun _ _ h=>Bank.rows.inj h⟩,fun _=>Equiv.refl Bool⟩
def rowBank (K:ℕ):Bank K:=.rows (PivotRowMarks.rowBank K)
def midBank (K:ℕ):Bank K:=.rows (PivotRowMarks.midBank K)
def denseBank (K:ℕ):Bank K:=.rows (PivotRowMarks.denseBank K)
def marksBank (K:ℕ):Bank K:=.rows (PivotRowMarks.marksBank K)
def allowedBank (K:ℕ):Bank K:=.filter PivotFilteredCandidate.occupancy
def baseBank (K:ℕ):Bank K:=.filter (.emit (.loop (.core (.cost (.inl .base)))))
def occSlot {K:ℕ}:PivotOccupancyScan.Bank K→Bank K
  | .lookup .data=>denseBank K | .out=>allowedBank K | b=>.occ b
def occInv {K:ℕ}:Bank K→PivotOccupancyScan.Bank K
  | .rows _=>.lookup .data | .filter _=>.out | .occ b=>b | _=>.rev
theorem occ_inj (K:ℕ):Function.Injective (@occSlot K):=by
  apply Function.LeftInverse.injective (g:=occInv)
  intro b;cases b with | lookup j=>cases j <;> rfl | _=>rfl
def occLayout (K:ℕ):Layout (@PivotOccupancyScan.Alphabet K) (@Alphabet K):=
  ⟨⟨occSlot,occ_inj K⟩,fun _=>Equiv.refl Bool⟩
def baseSlot {K:ℕ} (b:PivotBaseDot.Bank):Bank K:=
  if b=.source 0 then rowBank K else if b=.source 1 then midBank K
  else if b=.child (.scan .running) then baseBank K else .base b
def baseInv {K:ℕ}:Bank K→PivotBaseDot.Bank
  | .rows b=>if b=PivotRowMarks.rowBank K then .source 0 else .source 1
  | .filter _=>.child (.scan .running) | .base b=>b | _=>.work
theorem base_inj (K:ℕ):Function.Injective (@baseSlot K):=by
  apply Function.LeftInverse.injective (g:=baseInv)
  intro b
  by_cases h0:b=.source 0
  · subst b;rfl
  · by_cases h1:b=.source 1
    · subst b;rfl
    · by_cases h2:b=.child (.scan .running)
      · subst b;rfl
      · simp [baseSlot,h0,h1,h2,baseInv]
def baseLayout (K:ℕ):Layout PivotBaseDot.Alphabet (@Alphabet K):=
  ⟨⟨baseSlot,base_inj K⟩,fun _=>Equiv.refl Bool⟩
def filterSlot {K:ℕ} (b:PivotFilteredCandidate.Bank):Bank K:=
  if b=.filter .input then marksBank K
  else if b=.emit (.box (.part 0)) then rowBank K
  else if b=.emit (.box (.part 1)) then midBank K
  else .filter b
def filterInv {K:ℕ}:Bank K→PivotFilteredCandidate.Bank
  | .rows b=>if b=PivotRowMarks.marksBank K then .filter .input
      else if b=PivotRowMarks.rowBank K then .emit (.box (.part 0)) else .emit (.box (.part 1))
  | .filter b=>b | _=>.work
theorem filter_inj (K:ℕ):Function.Injective (@filterSlot K):=by
  apply Function.LeftInverse.injective (g:=filterInv)
  intro b
  by_cases h0:b=.filter .input
  · subst b;rfl
  · by_cases h1:b=.emit (.box (.part 0))
    · subst b;rfl
    · by_cases h2:b=.emit (.box (.part 1))
      · subst b;rfl
      · simp [filterSlot,h0,h1,h2,filterInv]
def filterLayout (K:ℕ):Layout PivotFilteredCandidate.Alphabet (@Alphabet K):=
  ⟨⟨filterSlot,filter_inj K⟩,fun _=>Equiv.refl Bool⟩
noncomputable def machine {K:ℕ} (axis last i:Fin K):Phase K→Stmt K
  | .rows p=>relocate (rowsLayout K) Phase.rows (fun _=>.occ .next) (PivotRowMarks.machine axis last i p)
  | .occ p=>relocate (occLayout K) Phase.occ (fun _=>.base (.setup (.run (LocalRouteCopy.firstPhase 4)))) (PivotOccupancyScan.machine last i p)
  | .base p=>relocate (baseLayout K) Phase.base (fun _=>.resetFilter) (PivotBaseDot.machine p)
  | .resetFilter=>.load (fun _=>none) (.goto fun _=>.filter (.copy .take))
  | .filter p=>relocate (filterLayout K) Phase.filter (fun _=>.done) (PivotFilteredCandidate.machine p)
  | .done=>.load (fun _=>none) .halt
def cfg {K:ℕ} (p:Option (Phase K)) (v:Register) (s:Store K):Cfg K:=⟨p,v,s⟩
def owners {K:ℕ} (rows:PivotRowMarks.Store K) (occ:PivotOccupancyScan.Bank K→List Bool)
    (base:PivotBaseDot.Store) (filter:PivotFilteredCandidate.Store):Store K
  | .rows b=>rows b
  | .occ b=>if occSlot b=.occ b then occ b else []
  | .base b=>if @baseSlot K b=.base b then base b else []
  | .filter b=>if @filterSlot K b=.filter b then filter b else []
theorem stack_calls {K:ℕ} (axis last i:Fin K) (p:Phase K):stackCalls (machine axis last i p)≤4:=by
  cases p with
  | rows p=>rw [machine,relocate_calls];exact PivotRowMarks.stack_calls axis last i p
  | occ p=>rw [machine,relocate_calls];exact PivotOccupancyScan.stack_calls last i p
  | base p=>rw [machine,relocate_calls];exact (PivotBaseDot.stack_calls p).trans (by decide)
  | filter p=>rw [machine,relocate_calls];exact PivotFilteredCandidate.stack_calls p
  | _=>simp [machine,stackCalls]
theorem childRun {J P:Type} [DecidableEq J] {n:ℕ} (axis last i:Fin n)
    (e:Layout (fun _:J=>Bool) (@Alphabet n)) (tag:P→Phase n) (finish:Register→Phase n)
    (child:P→TM2.Stmt (fun _:J=>Bool) P Register)
    (code:∀p,machine axis last i (tag p)=relocate e tag finish (child p))
    (sym:∀k,e.symbols k=Equiv.refl Bool)
    {t:ℕ} {p:P} {r v:Register} {a b:J→List Bool} {s:Store n}
    (h:Ticks (TM2.step child) t ⟨some p,r,a⟩ ⟨none,v,b⟩)
    (ha:Related e tag finish ⟨some p,r,a⟩ (cfg (some (tag p)) r s)):
    ∃u:Store n,Ticks (TM2.step (machine axis last i)) t (cfg (some (tag p)) r s) (cfg (some (finish v)) v u) ∧
      (∀k,u (e.slot k)=b k) ∧ (∀j,(∀k,j≠e.slot k)→u j=s j):=by
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next e tag finish child (machine axis last i) code h ha
  refine ⟨u,hu,?_,hf⟩
  intro k;have H:=congrFun hp k
  change List.map (e.symbols k).symm _=_ at H
  rw [sym] at H;simpa using H
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)] [∀i,Fintype (Z i)]
set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unusedSimpArgs false in
theorem encoded_dense_candidate (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i)
    (hlabels:∀q:Recount.Label R N Z,q∈GreedyBox.canonicalOrder order)
    (hnd:(GreedyBox.canonicalOrder (R:=R) (N:=N) order).Nodup)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z) (p:Fin R)
    (S P s D W w:ℕ) (midWeights:Fin d→ℕ) (tail:List Bool)
    (hw:AxisCompactWidth.pivotWidth d S P≤w)
    (hs:0<s) (hquota:s≤R-1) (hD:0<D) (hR:R≤P) (hC:C≤P) (hN:N≤P) (hNpos:0<N)
    (hb:∀j,b j≤P) (hDsize:D≤2^AxisSelectedWeight.sourceWidth d S)
    (hW:W≤2^AxisSelectedWeight.sourceWidth d S) (hmids:∀i,midWeights i≤2^AxisSelectedWeight.sourceWidth d S):
    let rad:=LocalGridLookup.rad d R N b
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F)
      (LocalGridMembership.dims d R N b)
    let base:=PivotIntersectionScan.baseDigits b rz z
    let axis:Fin (d+2):=0
    let last:=Fin.last (d+1)
    let WC:=PivotIntersectionScan.pairClockBound (d+2) P data.length
    let scores:=List.ofFn (pivotIntersection F z p)
    let eligible:=List.ofFn fun x:Fin R=>decide (x≠p)
    let initialBucket:=BucketLoop.owners [false] eligible [] [] [] s N false (List.replicate R false)
    let rows:=topRows (pivotIntersection F z p) p s
    let mid:=GreedyBox.middleMask order (fun i=>{z i})
    let cs:=Recount.sourceRequests (GreedyBox.canonicalOrder order) incidence
    let startTop:=PivotTopRowsPipeline.owners (PivotRowLoop.owners axis last rad base p.val 0 0 data R N 0 0 [false]) initialBucket
    let startMark:=PivotColumnMarkLoop.owners 0 (N-1) [] mid (Recount.recountWire cs) [false] [false]
    let startRows:=PivotRowMarks.owners startTop startMark
    let obase:=PivotOccupancyScan.sourceBase b rz z p
    let startOcc:=PivotOccupancyScan.owners rad (PivotOccupancyScan.digitAt last obase 0) data N [] [] []
    let weights:=(GreedyBox.canonicalOrder (R:=R) (N:=N) order).map (PivotBaseDot.axisWeight D midWeights W)
    let emptyLast:=Bitmap.mask (∅:Finset (Fin N))
    let startBase:=PivotBaseDot.ready w [] mid emptyLast (WeightScan.rawWeights w weights)
    let startFilter:=PivotFilteredCandidate.owners (PivotFilterMarks.owners [] [] [] [false] [false])
      (PivotCandidateEmit.owners (PivotRoundLoop.ready (C:=C) [] ∅ w s 0 W []) [] [] mid tail)
    let costMid:Fin d→ℚ:=fun i=>(midWeights i:ℚ)/D
    let costLast:ℚ:=(W:ℚ)/D
    let expected:=match pivotCandidate E F z p s costMid costLast with
      | none=>tail
      | some t=>true::FieldParse.wire (Recount.sourceRow (GreedyBox.canonicalOrder order) t.box)++tail
    ∃t≤(R*PivotRowLoop.rowClock N WC+2+R*(7*N+11)+2+1+(N+1)*BucketLoop.passClock scores N N+1+1+(R+3)+
      (N*PivotColumnMarkLoop.price N R mid.length cs+N*(7*cs.length+11)+3)+1)+
      (N*(WC+3)+1+N+2)+
      (PivotBaseDot.setupPrice (PivotBaseDot.source (Bitmap.mask rows) mid emptyLast (WeightScan.rawWeights w weights))+
       2*(R+mid.length+N)+13+WeightScan.clock w weights.length+1)+1+
      (2*N+3+(N*(14*C+23)+5)+(P*PivotRoundLoop.roundBound C P w P+2+4*N+6+(2*N+3)+2*(R+mid.length+N)+13+
        (3*(R+mid.length+N)+5)+2)+2)+1,
      ∃out:Cfg (d+2),Ticks (TM2.step (machine axis last 0)) t
        (cfg (some (.rows (.top (.row .next)))) none (owners startRows startOcc startBase startFilter)) out ∧
      out.l=none ∧ out.stk (.filter (.emit .queue))=expected:=by
  intro rad data base axis last WC scores eligible initialBucket rows mid cs startTop startMark startRows obase startOcc weights emptyLast startBase startFilter costMid costLast expected
  let init:=owners startRows startOcc startBase startFilter
  obtain ⟨t,ht,o1,h1,hl1,hv1,hdata,hrow,hmid,hinc',hmarks⟩:=PivotRowMarks.encoded_source_rows_marks b rz order ho E incidence hinc F z p P s hR hN hb hNpos
  rcases o1 with ⟨q1,v1,z1⟩;change q1=none at hl1;change v1=none at hv1;subst q1;subst v1
  have hrel1:Related (rowsLayout (d+2)) Phase.rows (fun _=>.occ .next) (PivotRowMarks.cfg (some (.top (.row .next))) none startRows)
      (cfg (some (.rows (.top (.row .next)))) none init):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨a1,r1,p1,f1⟩:=childRun axis last 0 (rowsLayout _) Phase.rows (fun _=>.occ .next) (PivotRowMarks.machine axis last 0)
    (fun _=>rfl) (fun _=>rfl) h1 hrel1
  obtain ⟨n,hn,h2⟩:=PivotOccupancyScan.encoded_source_occupancy b rz F z p P hR hN hb
  have hrel2:Related (occLayout (d+2)) Phase.occ (fun _=>.base (.setup (.run (LocalRouteCopy.firstPhase 4))))
      (PivotOccupancyScan.cfg (some .next) none rad (PivotOccupancyScan.digitAt last obase 0) data N [] [] [])
      (cfg (some (.occ .next)) none a1):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
    by_cases h1:k=.lookup .data
    · subst k;exact (p1 _).trans hdata
    · by_cases h2:k=.out
      · subst k;exact f1 (allowedBank (d+2)) (by intro j h;cases h)
      · have he:occSlot k=.occ k:=by
          cases k with
          | lookup k=>cases k <;> first | rfl | exact (h1 rfl).elim
          | out=>exact (h2 rfl).elim
          | _=>rfl
        change a1 (occSlot k)=startOcc k
        rw [he]
        exact (f1 (.occ k) (by intro j h;cases h)).trans (by simp [init,owners,he])
  obtain ⟨a2,r2,p2,f2⟩:=childRun axis last 0 (occLayout _) Phase.occ (fun _=>.base (.setup (.run (LocalRouteCopy.firstPhase 4))))
    (PivotOccupancyScan.machine last 0) (fun _=>rfl) (fun _=>rfl) h2 hrel2
  let B:=rows.card*D+∑i,midWeights i
  have hsP:s≤P:=by omega
  have hrows:rows.card=s:=topRows_card _ _ _ hquota
  have hcap:B+(rawPivotColumns F p z).card*W≤(2*P+d+1)*2^AxisSelectedWeight.sourceWidth d S:=by
    unfold B;rw [hrows]
    exact PivotBaseDot.base_capacity_bound d S P s _ D W midWeights hsP (by exact (by simpa using Finset.card_le_univ (rawPivotColumns F p z):_≤N).trans hN) hDsize hW hmids
  have henv:=PivotRoundLoop.envelope_widen (PivotRoundLoop.source_envelope d S P C s W ((2*P+d+1)*2^AxisSelectedWeight.sourceWidth d S)
    P hs hsP hC (le_refl _) hW (le_refl _)) hw
  have hB:B<2^w:=lt_of_le_of_lt (by omega) henv.hcap
  obtain ⟨m,hm,o3,h3,hl3,hB3,hsrc3⟩:=PivotBaseDot.encoded_source_base order hlabels hnd rows z D hD midWeights W w hB
  rcases o3 with ⟨q3,v3,z3⟩;change q3=none at hl3;subst q3
  have hrow2:a2 (rowBank (d+2))=Bitmap.mask rows:=(f2 _ (by intro k;cases k with | lookup k=>cases k <;> simp [occLayout,occSlot,denseBank,rowBank,allowedBank,PivotRowMarks.denseBank,PivotRowMarks.rowBank] | _=>simp [occLayout,occSlot,denseBank,rowBank,allowedBank,PivotRowMarks.denseBank,PivotRowMarks.rowBank])).trans ((p1 _).trans hrow)
  have hmid2:a2 (midBank (d+2))=mid:=(f2 _ (by intro k;cases k with | lookup k=>cases k <;> simp [occLayout,occSlot,denseBank,midBank,allowedBank,PivotRowMarks.denseBank,PivotRowMarks.midBank] | _=>simp [occLayout,occSlot,denseBank,midBank,allowedBank,PivotRowMarks.denseBank,PivotRowMarks.midBank])).trans ((p1 _).trans hmid)
  have hrel3:Related (baseLayout (d+2)) Phase.base (fun _=>.resetFilter)
      (PivotBaseDot.cfg (some (.setup (.run (LocalRouteCopy.firstPhase 4)))) none (PivotBaseDot.ready w (Bitmap.mask rows) mid emptyLast (WeightScan.rawWeights w weights)))
      (cfg (some (.base (.setup (.run (LocalRouteCopy.firstPhase 4))))) none a2):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
    by_cases h0:k=.source 0
    · subst k;exact hrow2
    · by_cases h1:k=.source 1
      · subst k;exact hmid2
      · by_cases h2:k=.child (.scan .running)
        · subst k;exact (f2 _ (by intro j;cases j with | lookup j=>cases j <;> simp [occLayout,occSlot,denseBank,baseBank,allowedBank,baseLayout,baseSlot,PivotFilteredCandidate.occupancy] | _=>simp [occLayout,occSlot,denseBank,baseBank,allowedBank,baseLayout,baseSlot,PivotFilteredCandidate.occupancy])).trans (f1 _ (by intro j; simp [rowsLayout,baseLayout,baseSlot,baseBank,rowBank,midBank]))
        · have heSlot:(baseLayout (d+2)).slot k=.base k:=by simp [baseLayout,baseSlot,h0,h1,h2]
          rw [heSlot]
          change a2 (.base k)=_
          have he:=f2 (.base k) (by intro j;cases j with | lookup j=>cases j <;> simp [occLayout,occSlot,denseBank,allowedBank] | _=>simp [occLayout,occSlot,denseBank,allowedBank])
          rw [he,f1 (.base k) (by intro j h;cases h)]
          simp only [init,owners,baseSlot,h0,h1,h2,ite_true,ite_false,eq_self]
          cases k with
          | source j=>fin_cases j <;> first | rfl | exact (h0 rfl).elim | exact (h1 rfl).elim
          | _=>rfl
  obtain ⟨a3,r3,p3,f3⟩:=childRun axis last 0 (baseLayout _) Phase.base (fun _=>.resetFilter)
    PivotBaseDot.machine (fun _=>rfl) (fun _=>rfl) h3 hrel3
  have hreset:TM2.step (machine axis last 0) (cfg (some .resetFilter) v3 a3)=some (cfg (some (.filter (.copy .take))) none a3):=rfl
  have hbase:(B:ℚ)/D=(rows.card:ℚ)+∑i,costMid i:=by
    unfold B costMid
    push_cast
    rw [←Finset.sum_div]
    field_simp
  obtain ⟨q,hq,o4,h4,hl4,hemit⟩:=PivotFilteredCandidate.encoded_source_filter_candidate_wide order E F z p S P s B W D w costMid costLast tail
    hw hs hquota hD hsP hC hN hW hcap hbase rfl
  let allowed:=rawPivotColumns F p z
  let allMarks:=List.ofFn fun y:Fin N=>Bitmap.mask (pivotColumnMarks E z rows y)
  let targetFilter:=PivotFilteredCandidate.owners (PivotFilterMarks.owners [] (TrialList.queueWire allMarks) [] [false] [false])
    (PivotCandidateEmit.owners (PivotRoundLoop.ready (C:=C) [] ∅ w s B W []) (Bitmap.mask allowed) (Bitmap.mask rows) mid tail)
  have hrel4:Related (filterLayout (d+2)) Phase.filter (fun _=>.done)
      (PivotFilteredCandidate.cfg (some (.copy .take)) none targetFilter)
      (cfg (some (.filter (.copy .take))) none a3):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
    by_cases h0:k=.filter .input
    · subst k
      have ha:=f3 (marksBank (d+2)) (by intro j;by_cases h0:j=.source 0 <;> by_cases h1:j=.source 1 <;> by_cases h2:j=.child (.scan .running) <;> simp [baseLayout,baseSlot,h0,h1,h2,marksBank,rowBank,midBank,baseBank,PivotRowMarks.marksBank,PivotRowMarks.rowBank,PivotRowMarks.midBank])
      have hb:=f2 (marksBank (d+2)) (by intro j;cases j with | lookup j=>cases j <;> simp [occLayout,occSlot,denseBank,marksBank,allowedBank,PivotRowMarks.marksBank,PivotRowMarks.denseBank] | _=>simp [occLayout,occSlot,denseBank,marksBank,allowedBank,PivotRowMarks.marksBank,PivotRowMarks.denseBank])
      exact ha.trans (hb.trans ((p1 _).trans hmarks))
    · by_cases h1:k=.emit (.box (.part 0))
      · subst k;exact (p3 (.source 0)).trans (hsrc3 0)
      · by_cases h2:k=.emit (.box (.part 1))
        · subst k;exact (p3 (.source 1)).trans (hsrc3 1)
        · by_cases h3:k=PivotFilteredCandidate.occupancy
          · subst k
            have ha:=f3 (allowedBank (d+2)) (by intro j;by_cases h0:j=.source 0 <;> by_cases h1:j=.source 1 <;> by_cases h2:j=.child (.scan .running) <;> simp [baseLayout,baseSlot,h0,h1,h2,allowedBank,rowBank,midBank,baseBank,PivotFilteredCandidate.occupancy])
            exact ha.trans (p2 .out)
          · by_cases h4:k=.emit (.loop (.core (.cost (.inl .base))))
            · subst k;exact (p3 (.child (.scan .running))).trans hB3
            · have heSlot:(filterLayout (d+2)).slot k=.filter k:=by simp [filterLayout,filterSlot,h0,h1,h2]
              rw [heSlot]
              change a3 (.filter k)=targetFilter k
              have ha:=f3 (.filter k) (by intro j;by_cases h0:j=.source 0 <;> by_cases h1:j=.source 1 <;> by_cases h2:j=.child (.scan .running) <;> simp [baseLayout,baseSlot,h0,h1,h2,rowBank,midBank,baseBank,h4])
              have hb:=f2 (.filter k) (by intro j;cases j with | lookup j=>cases j <;> simp [occLayout,occSlot,denseBank,allowedBank,h3] | _=>simp [occLayout,occSlot,denseBank,allowedBank,h3])
              rw [ha,hb,f1 (.filter k) (by intro j h;cases h)]
              simp only [init,owners,filterSlot,h0,h1,h2,ite_true,ite_false,eq_self]
              cases k with
              | emit j=>cases j with
                | loop j=>cases j with
                  | core j=>cases j with
                    | cost j=>cases j with
                      | inl j=>cases j <;> first | rfl | exact (h4 rfl).elim
                      | inr j=>rfl
                    | _=>rfl
                  | _=>rfl
                | selected j=>cases j <;> first | rfl | exact (h3 rfl).elim
                | box j=>cases j with
                  | part j=>fin_cases j <;> first | rfl | exact (h1 rfl).elim | exact (h2 rfl).elim
                  | _=>rfl
                | _=>rfl
              | filter j=>cases j with | input=>exact (h0 rfl).elim | queue j=>cases j <;> rfl | _=>rfl
              | _=>rfl
  rcases o4 with ⟨q4,v4,z4⟩;change q4=none at hl4;subst q4
  obtain ⟨a4,r4,p4,f4⟩:=childRun axis last 0 (filterLayout _) Phase.filter (fun _=>.done)
    PivotFilteredCandidate.machine (fun _=>rfl) (fun _=>rfl) h4 hrel4
  have hlast:TM2.step (machine axis last 0) (cfg (some .done) v4 a4)=some (cfg none none a4):=rfl
  refine ⟨_,?_,_,ticks_join (ticks_join (ticks_join (ticks_join (ticks_join r1 r2) r3) (ticks_one hreset)) r4) (ticks_one hlast),rfl,(p4 (.emit .queue)).trans hemit⟩
  change t≤(R*PivotRowLoop.rowClock N WC+2+R*(7*N+11)+2+1+(N+1)*BucketLoop.passClock scores N N+1+1)+(R+3)+
      (N*PivotColumnMarkLoop.price N R mid.length cs+N*(7*cs.length+11)+3)+1 at ht
  change n≤N*(WC+3)+1+N+2 at hn
  change m≤PivotBaseDot.setupPrice (PivotBaseDot.source (Bitmap.mask rows) mid emptyLast (WeightScan.rawWeights w weights))+
       2*((Bitmap.mask rows).length+mid.length+emptyLast.length)+13+WeightScan.clock w weights.length+1 at hm
  have hm' := hm
  have hlen:emptyLast.length=N:=by simp [emptyLast,Bitmap.mask_length]
  rw [Bitmap.mask_length,hlen] at hm'
  change q≤2*N+3+(N*(14*C+23)+5)+(P*PivotRoundLoop.roundBound C P w P+2+4*N+6+(2*N+3)+2*((Bitmap.mask rows).length+mid.length+N)+13+
        (3*((Bitmap.mask rows).length+mid.length+N)+5)+2)+2 at hq
  simp only [Bitmap.mask_length] at hq
  omega
end SharpSparseBases.Algorithm.Binary.PivotDenseCandidate

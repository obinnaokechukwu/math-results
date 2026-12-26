module
public import SharpSparseBases.AlgorithmMachinePivotTopRowsFrame
public import SharpSparseBases.AlgorithmMachinePivotColumnMarkSource
import Mathlib.Tactic
/-! Source dense class to exact row selection and then actual all-column
mark records. The chosen bucket owner is selected by a physical nonempty
probe, not a premise; its mask is physically reversed into the recount
controller's row owner. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotRowMarks
open SharpSparseBases.Algorithm WeightedGreedy
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank (K:ℕ) | top (b:PivotTopRowsPipeline.Bank K) | mark (b:PivotColumnMarkLoop.Bank)
deriving DecidableEq,Repr,Fintype
inductive Phase (K:ℕ) | top (p:PivotTopRowsPipeline.Phase K) | pick | move (side:Bool) (p:ReverseMove.Phase)
  | mark (p:PivotColumnMarkLoop.Phase) | done
deriving DecidableEq,Repr
abbrev Alphabet {K:ℕ} (_:Bank K):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg (K:ℕ):=TM2.Cfg (@Alphabet K) (Phase K) Register
abbrev Stmt (K:ℕ):=TM2.Stmt (@Alphabet K) (Phase K) Register
abbrev Store (K:ℕ):=Bank K→List Bool
def topLayout (K:ℕ):Layout (@PivotTopRowsPipeline.Alphabet K) (@Alphabet K):=
  ⟨⟨Bank.top,fun _ _ h=>Bank.top.inj h⟩,fun _=>Equiv.refl Bool⟩
def markLayout (K:ℕ):Layout PivotColumnMarkLoop.Alphabet (@Alphabet K):=
  ⟨⟨Bank.mark,fun _ _ h=>Bank.mark.inj h⟩,fun _=>Equiv.refl Bool⟩
def rowBank (K:ℕ):Bank K:=.mark (.step .row)
def midBank (K:ℕ):Bank K:=.mark (.step .mid)
def incBank (K:ℕ):Bank K:=.mark (.step (.mark .original))
def denseBank (K:ℕ):Bank K:=.top (.row (.scan (.child (.child .data))))
def marksBank (K:ℕ):Bank K:=.mark (.queue .out)
def moveSlot {K:ℕ} (side:Bool):ReverseMove.Bank→Bank K
  | .word=>.top (.bucket (.mask side)) | .out=>rowBank K
def moveLayout (K:ℕ) (side:Bool):Layout ReverseMove.Alphabet (@Alphabet K):=
  ⟨⟨moveSlot side,by intro a b h;cases a <;> cases b <;> simp_all [moveSlot,rowBank]⟩,fun _=>Equiv.refl Bool⟩
def machine {K:ℕ} (axis last i:Fin K):Phase K→Stmt K
  | .top p=>relocate (topLayout K) Phase.top (fun _=>.pick) (PivotTopRowsPipeline.machine axis last i p)
  | .pick=>.peek (.top (.bucket (.mask false))) (fun _ b=>b)
    (.branch Option.isSome (.load (fun _=>none) (.goto fun _=>.move false .move))
      (.load (fun _=>none) (.goto fun _=>.move true .move)))
  | .move side p=>relocate (moveLayout K side) (Phase.move side) (fun _=>.mark (.step (.hot (.read true)))) (ReverseMove.machine p)
  | .mark p=>relocate (markLayout K) Phase.mark (fun _=>.done) (PivotColumnMarkLoop.machine p)
  | .done=>.load (fun _=>none) .halt
def cfg {K:ℕ} (p:Option (Phase K)) (v:Register) (s:Store K):Cfg K:=⟨p,v,s⟩
def owners {K:ℕ} (top:PivotTopRowsPipeline.Bank K→List Bool) (mark:PivotColumnMarkLoop.Bank→List Bool):Store K
  | .top b=>top b | .mark b=>mark b
theorem stack_calls {K:ℕ} (axis last i:Fin K) (p:Phase K):stackCalls (machine axis last i p)≤4:=by
  cases p with
  | top p=>rw [machine,relocate_calls];exact PivotTopRowsPipeline.stack_calls axis last i p
  | move side p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | mark p=>rw [machine,relocate_calls];exact PivotColumnMarkLoop.stack_calls p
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
variable {d R N C:ℕ} {Z:Fin d→Type} [∀j,DecidableEq (Z j)] [∀j,Fintype (Z j)]
set_option linter.unusedSimpArgs false in
theorem encoded_source_rows_marks (b:Fin d→ℕ) (rz:∀i,Z i≃Fin (b i))
    (order:∀i,List (Z i)) (ho:∀i z,z∈order i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c)
    (F:Finset (GridCell (Fin R) (Fin N) Z)) (z:GridTuple Z) (p:Fin R) (U quota:ℕ)
    (hR:R≤U) (hN:N≤U) (hb:∀j,b j≤U) (hNpos:0<N):
    let rad:=LocalGridLookup.rad d R N b
    let data:=LocalDense.table (LocalGridMembership.predicate (Equiv.refl (Fin R)) rz (Equiv.refl (Fin N)) F)
      (LocalGridMembership.dims d R N b)
    let base:=PivotIntersectionScan.baseDigits b rz z
    let axis:Fin (d+2):=0
    let last:=Fin.last (d+1)
    let W:=PivotIntersectionScan.pairClockBound (d+2) U data.length
    let scores:=List.ofFn (pivotIntersection F z p)
    let eligible:=List.ofFn fun x:Fin R=>decide (x≠p)
    let initialBucket:=BucketLoop.owners [false] eligible [] [] [] quota N false (List.replicate R false)
    let rows:=topRows (pivotIntersection F z p) p quota
    let mid:=GreedyBox.middleMask order (fun i=>{z i})
    let cs:=Recount.sourceRequests (GreedyBox.canonicalOrder order) incidence
    let startTop:=PivotTopRowsPipeline.owners (PivotRowLoop.owners axis last rad base p.val 0 0 data R N 0 0 [false]) initialBucket
    let startMark:=PivotColumnMarkLoop.owners 0 (N-1) [] mid (Recount.recountWire cs) [false] [false]
    ∃t≤(R*PivotRowLoop.rowClock N W+2+R*(7*N+11)+2+1+(N+1)*BucketLoop.passClock scores N N+1+1)+(R+3)+
      (N*PivotColumnMarkLoop.price N R mid.length cs+N*(7*cs.length+11)+3)+1,∃out:Cfg (d+2),
      Ticks (TM2.step (machine axis last 0)) t (cfg (some (.top (.row .next))) none (owners startTop startMark)) out ∧
      out.l=none ∧ out.var=none ∧ out.stk (denseBank (d+2))=data ∧
      out.stk (rowBank (d+2))=Bitmap.mask rows ∧ out.stk (midBank (d+2))=mid ∧
      out.stk (incBank (d+2))=Recount.recountWire cs ∧
      out.stk (marksBank (d+2))=TrialList.queueWire (List.ofFn fun y:Fin N=>Bitmap.mask (pivotColumnMarks E z rows y)):=by
  intro rad data base axis last W scores eligible initialBucket rows mid cs startTop startMark
  obtain ⟨t,ht,o0,h0,hl,hv,hdata,side,hmask,hinactive⟩:=PivotTopRowsPipeline.encoded_source_row_frame b rz F z p U quota hR hN hb
  rcases o0 with ⟨q,v,a⟩;change q=none at hl;change v=none at hv;subst q;subst v
  have hrel:Related (topLayout (d+2)) Phase.top (fun _=>.pick)
      (PivotTopRowsPipeline.cfg (some (.row .next)) none (PivotRowLoop.owners axis last rad base p.val 0 0 data R N 0 0 [false]) initialBucket)
      (cfg (some (.top (.row .next))) none (owners startTop startMark)):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl
  obtain ⟨a1,r1,p1,f1⟩:=childRun axis last 0 (topLayout _) Phase.top (fun _=>.pick)
    (PivotTopRowsPipeline.machine axis last 0) (fun _=>rfl) (fun _=>rfl) h0 hrel
  have hpick:TM2.step (machine axis last 0) (cfg (some .pick) none a1)=some (cfg (some (.move side .move)) none a1):=by
    have hnon:((Bitmap.mask rows).reverse).head?.isSome=true:=by
      cases h:(Bitmap.mask rows).reverse with
      | nil=>have hh:=congrArg List.length h;simp [Bitmap.mask_length] at hh;have:=p.isLt;omega
      | cons a as=>rfl
    cases side
    · have hq:a1 (.top (.bucket (.mask false)))=(Bitmap.mask rows).reverse:=(p1 _).trans hmask
      have hne:Bitmap.mask rows≠[]:=by intro h;have hh:=congrArg List.length h;simp [Bitmap.mask_length] at hh;have:=p.isLt;omega
      simp [TM2.step,TM2.stepAux,machine,cfg,hq,hnon,hne]
    · have hq:a1 (.top (.bucket (.mask false)))=[]:=(p1 _).trans hinactive
      simp [TM2.step,TM2.stepAux,machine,cfg,hq]
  have hm:=ReverseMove.encoded (Bitmap.mask rows).reverse [] none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil,Bitmap.mask_length] at hm
  have hrel2:Related (moveLayout (d+2) side) (Phase.move side) (fun _=>.mark (.step (.hot (.read true))))
      (ReverseMove.cfg (some .move) none (Bitmap.mask rows).reverse [])
      (cfg (some (.move side .move)) none a1):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k with
    | word=>exact (p1 _).trans hmask
    | out=>exact f1 _ (by intro k h;cases h)
  obtain ⟨a2,r2,p2,f2⟩:=childRun axis last 0 (moveLayout (d+2) side) (Phase.move side)
    (fun _=>.mark (.step (.hot (.read true)))) ReverseMove.machine (fun _=>rfl) (fun _=>rfl) hm hrel2
  obtain ⟨n,hn,hmarks⟩:=PivotColumnMarkLoop.encoded_source_columns order ho E incidence hinc rows z hNpos
  have hrel3:Related (markLayout (d+2)) Phase.mark (fun _=>.done)
      (PivotColumnMarkLoop.cfg (some (.step (.hot (.read true)))) none 0 (N-1) (Bitmap.mask rows) mid (Recount.recountWire cs) [false] [false])
      (cfg (some (.mark (.step (.hot (.read true))))) none a2):=by
    refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id]
    by_cases h:k=.step .row
    · subst k;exact p2 .out
    · change a2 (.mark k)=PivotColumnMarkLoop.owners 0 (N-1) (Bitmap.mask rows) mid (Recount.recountWire cs) [false] [false] k
      have hh:=f2 (.mark k) (by intro j;cases j with | word=>intro hp;cases hp | out=>exact fun hp=>h (Bank.mark.inj hp))
      rw [hh,f1 (.mark k) (by intro j hp;cases hp)]
      cases k with
      | step k=>cases k <;> first | rfl | exact (h rfl).elim
      | queue k=>cases k <;> rfl
  obtain ⟨a3,r3,p3,f3⟩:=childRun axis last 0 (markLayout (d+2)) Phase.mark (fun _=>.done)
    PivotColumnMarkLoop.machine (fun _=>rfl) (fun _=>rfl) hmarks hrel3
  have hdone:TM2.step (machine axis last 0) (cfg (some .done) (some false) a3)=some (cfg none none a3):=rfl
  refine ⟨_,?_,_,ticks_join (ticks_join (ticks_join (ticks_join r1 (ticks_one hpick)) r2) r3) (ticks_one hdone),rfl,rfl,?_,p3 (.step .row),p3 (.step .mid),p3 (.step (.mark .original)),p3 (.queue .out)⟩
  · simp only [Bitmap.mask_length] at hn
    change t≤R*PivotRowLoop.rowClock N W+2+R*(7*N+11)+2+1+(N+1)*BucketLoop.passClock scores N N+1+1 at ht
    change n≤N*PivotColumnMarkLoop.price N R mid.length cs+N*(7*cs.length+11)+3 at hn
    omega
  · exact (f3 _ (by intro j h;cases h)).trans ((f2 _ (by intro j;cases j <;> simp [moveLayout,moveSlot,denseBank,rowBank])).trans ((p1 _).trans hdata))
end SharpSparseBases.Algorithm.Binary.PivotRowMarks

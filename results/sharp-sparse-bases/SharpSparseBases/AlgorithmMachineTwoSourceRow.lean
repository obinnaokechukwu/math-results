module
public import SharpSparseBases.AlgorithmMachineTwoColumnSource

/-! The actual row-kind/count descriptor controller. All its columns
are computed from an encoded prefix and one or two original row words.
Static bank aliases pass physical histogram and membership masks to the
descriptor emitter; no supplied kind/count records are used. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoSourceRow
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
open TwoColumnSource
abbrev Bank:=PrefixHistogram.Bank ⊕ ((Bool×TwoRowMasks.Bank)⊕TwoColumnRows.Bank)
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
inductive Phase | hist (p:PrefixHistogram.Phase) | resetX | mask (side:Bool) (p:TwoRowMasks.Phase)
  | resetY | resetColumns | cols (p:TwoColumnRows.Phase) | done deriving DecidableEq,Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def histSlot (j:PrefixHistogram.Bank):Bank:=.inl j
def maskSlot (side:Bool) (j:TwoRowMasks.Bank):Bank:=.inr (.inl (side,j))
def histLayout:Layout PrefixHistogram.Alphabet Alphabet:=⟨⟨histSlot,fun _ _ h=>Sum.inl.inj h⟩,fun _=>Equiv.refl Bool⟩
def maskLayout (side:Bool):Layout TwoRowMasks.Alphabet Alphabet:=⟨⟨maskSlot side,fun _ _ h=>congrArg Prod.snd (Sum.inl.inj (Sum.inr.inj h))⟩,fun _=>Equiv.refl Bool⟩
def colSlot : TwoColumnRows.Bank→Bank
  | .count .table=>histSlot (.set .table)
  | .kind .targetX=>maskSlot false .target
  | .kind .anyX=>maskSlot false (.any (.set .mask))
  | .kind .targetY=>maskSlot true .target
  | .kind .anyY=>maskSlot true (.any (.set .mask))
  | j=>.inr (.inr j)
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
def columnLayout : Layout TwoColumnRows.Alphabet Alphabet :=
  ⟨⟨colSlot,by
    intro a b h
    cases a <;> cases b <;> simp_all [colSlot,histSlot,maskSlot] <;>
      first | rfl | (rename_i a b;cases a <;> cases b <;> simp_all [colSlot,histSlot,maskSlot]) |
        (rename_i a;cases a <;> simp_all [colSlot,histSlot,maskSlot])⟩,fun _=>Equiv.refl Bool⟩
def nextMask (pair side:Bool):Phase:=if pair && !side then .resetY else .resetColumns
def machine (pair:Bool):Phase→Stmt
  | .hist p=>relocate histLayout Phase.hist (fun _=>.resetX) (PrefixHistogram.machine p)
  | .resetX=>.load (fun _=>none) (.goto fun _=>.mask false (.copy .take))
  | .mask s p=>relocate (maskLayout s) (Phase.mask s) (fun _=>nextMask pair s) (TwoRowMasks.machine p)
  | .resetY=>.load (fun _=>none) (.goto fun _=>.mask true (.copy .take))
  | .resetColumns=>.load (fun _=>none) (.goto fun _=>.cols .next)
  | .cols p=>relocate columnLayout Phase.cols (fun _=>.done) (TwoColumnRows.machine pair p)
  | .done=>.halt

def owners (hist:PrefixHistogram.Bank→List Bool) (x y:TwoRowMasks.Bank→List Bool)
    (cols:TwoColumnRows.Bank→List Bool):Bank→List Bool
  | .inl j=>hist j | .inr (.inl (false,j))=>x j | .inr (.inl (true,j))=>y j
  | .inr (.inr j)=>cols j
def ready (pair:Bool) (w:ℕ):TwoColumnRows.Bank→List Bool := (TwoColumnRows.input pair w [] []).stk
def histOut (N:ℕ) (pre:List ℕ):PrefixHistogram.Bank→List Bool :=
  (PrefixHistogram.output (PrefixHistogram.histogram N pre)).stk
def maskOut (row:List ℕ) (j N:ℕ):TwoRowMasks.Bank→List Bool := (TwoRowMasks.output row j N).stk

theorem stack_calls (pair:Bool) (p:Phase):stackCalls (machine pair p)≤5 :=by
  cases p with
  | hist p=>rw [machine,relocate_calls];exact (PrefixHistogram.stack_calls p).trans (by decide)
  | mask s p=>rw [machine,relocate_calls];exact (TwoRowMasks.stack_calls p).trans (by decide)
  | cols p=>rw [machine,relocate_calls];exact TwoColumnRows.stack_calls pair p
  | _=>simp [machine,stackCalls]

theorem hist_run (pair:Bool) (N:ℕ) (pre:List ℕ) (h:∀ j∈pre,j<N)
    (x y:TwoRowMasks.Bank→List Bool) (cols:TwoColumnRows.Bank→List Bool):
    Ticks (TM2.step (machine pair)) (PrefixHistogram.scanPrice (List.replicate N 0) pre)
      ⟨some (.hist .next),none,owners (PrefixHistogram.input pre N).stk x y cols⟩
      ⟨some .resetX,some false,owners (histOut N pre) x y cols⟩ :=by
  have hr:Related histLayout Phase.hist (fun _=>.resetX) (PrefixHistogram.input pre N)
      ⟨some (.hist .next),none,owners (PrefixHistogram.input pre N).stk x y cols⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext j;change ((PrefixHistogram.input pre N).stk j).map id=_;simp
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next histLayout Phase.hist (fun _=>.resetX)
    PrefixHistogram.machine (machine pair) (fun _=>rfl) (PrefixHistogram.encoded_histogram pre N h) hr
  have he:u=owners (histOut N pre) x y cols:=by
    funext j
    cases j with
    | inl j=>have h:=congrFun huv j;change (u (.inl j)).map id=_ at h;rw [List.map_id] at h;exact h
    | inr j=>
      have h:=huf _ (by intro q e;change Sum.inr j=Sum.inl q at e;cases e)
      rw [h];cases j with
      | inl j=>rcases j with ⟨b,j⟩;cases b <;> rfl
      | inr j=>rfl
  subst u;exact hu

theorem mask_run (pair side:Bool) (row:List ℕ) (a N:ℕ) (ha:a<row.length) (hrow:∀ j∈row,j<N)
    (hist:PrefixHistogram.Bank→List Bool) (other:TwoRowMasks.Bank→List Bool) (cols:TwoColumnRows.Bank→List Bool):
    ∃ t≤5*(PrefixRankAppend.wire row).length+((row.map fun j=>4*j+6).sum)+3*row[a]+16,
      Ticks (TM2.step (machine pair)) t
        ⟨some (.mask side (.copy .take)),none,owners hist
          (if side then other else (TwoRowMasks.input row a N).stk)
          (if side then (TwoRowMasks.input row a N).stk else other) cols⟩
        ⟨some (nextMask pair side),none,owners hist
          (if side then other else maskOut row row[a] N)
          (if side then maskOut row row[a] N else other) cols⟩ :=by
  obtain ⟨t,ht,h⟩:=TwoRowMasks.encoded_masks row a N ha hrow
  have hr:Related (maskLayout side) (Phase.mask side) (fun _=>nextMask pair side)
      (TwoRowMasks.input row a N) ⟨some (.mask side (.copy .take)),none,owners hist
          (if side then other else (TwoRowMasks.input row a N).stk)
          (if side then (TwoRowMasks.input row a N).stk else other) cols⟩:=by
    refine ⟨rfl,rfl,?_⟩;funext j;cases side <;> change ((TwoRowMasks.input row a N).stk j).map id=_ <;> simp
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next (maskLayout side) (Phase.mask side) (fun _=>nextMask pair side)
    TwoRowMasks.machine (machine pair) (fun _=>rfl) h hr
  have he:u=owners hist (if side then other else maskOut row row[a] N)
      (if side then maskOut row row[a] N else other) cols:=by
    funext q
    cases q with
    | inl q=>exact huf _ (by intro j e;cases e)
    | inr q=>
      cases q with
      | inr q=>exact huf _ (by intro j e;cases e)
      | inl q=>
        rcases q with ⟨b,j⟩
        by_cases hb:b=side
        · subst b
          have h:=congrFun huv j;change (u (.inr (.inl (side,j)))).map id=_ at h
          rw [List.map_id] at h;cases side <;> exact h
        · have h:=huf (.inr (.inl (b,j))) (by intro q e;exact hb (congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj e))))
          rw [h];cases b <;> cases side <;> first | rfl | contradiction
  subst u;exact ⟨t,ht,hu⟩

def columnState (pair:Bool) (w:ℕ) (_cs:List TwoColumnRows.Column)
    (hist:PrefixHistogram.Bank→List Bool) (x y:TwoRowMasks.Bank→List Bool):Cfg :=
  ⟨some (.cols .next),none,owners hist x y (ready pair w)⟩

def final (pair:Bool) (w:ℕ) (wire:List Bool):Cfg :=
  ⟨none,none,owners (fun _=>[]) (fun _=>[]) (fun _=>[])
    (TwoColumnRows.output pair w wire).stk⟩

theorem col_run (pair:Bool) (w:ℕ) (cs:List TwoColumnRows.Column)
    (hfit:∀ c∈cs,c.n<2^w)
    (hist:PrefixHistogram.Bank→List Bool) (x y:TwoRowMasks.Bank→List Bool)
    (hH:hist=PrefixHistogram.owners [] [] (TwoColumnRows.countWire cs) [])
    (hX:x=TwoRowMasks.owners (fun _=>[]) (PrefixMask.output (cs.map TwoColumnRows.Column.ax)).stk
      (cs.map TwoColumnRows.Column.tx))
    (hY:y=TwoRowMasks.owners (fun _=>[]) (PrefixMask.output
      (if pair then cs.map TwoColumnRows.Column.ay else [])).stk
      (if pair then cs.map TwoColumnRows.Column.ty else [])):
    Ticks (TM2.step (machine pair)) (TwoColumnRows.totalPrice pair w cs []+1)
      (columnState pair w cs hist x y)
      (final pair w (TwoFactorRows.rowsWire w (cs.map (TwoColumnRows.Column.spec pair)))) :=by
  let wire:=TwoFactorRows.rowsWire w (cs.map (TwoColumnRows.Column.spec pair))
  have h:=TwoColumnRows.encoded_rows pair w cs hfit
  have hr:Related columnLayout Phase.cols (fun _=>.done) (TwoColumnRows.input pair w cs [])
      (columnState pair w cs hist x y) :=by
    refine ⟨rfl,rfl,?_⟩;funext j
    change ((columnState pair w cs hist x y).stk (colSlot j)).map id=_
    rw [List.map_id]
    rw [hH,hX,hY]
    cases j with
    | count j=>cases j <;> rfl
    | kind j=>cases j <;> cases pair <;> rfl
    | emit j=>cases j <;> rfl
    | out=>rfl
  obtain ⟨u,hu,huv,huf⟩:=halt_to_next columnLayout Phase.cols (fun _=>.done)
    (TwoColumnRows.machine pair) (machine pair) (fun _=>rfl) h hr
  have ha (j:TwoColumnRows.Bank):u (colSlot j)=(final pair w wire).stk (colSlot j):=by
    have h:=congrFun huv j
    change (u (colSlot j)).map id=(TwoColumnRows.output pair w wire).stk j at h
    rw [List.map_id] at h
    cases j with
    | count j=>cases j <;> exact h
    | kind j=>cases j <;> cases pair <;> exact h
    | emit j=>cases j <;> exact h
    | out=>exact h
  have he:u=(final pair w wire).stk:=by
    funext j
    by_cases hj:∃ q,j=colSlot q
    · obtain ⟨q,rfl⟩:=hj;exact ha q
    · have h:=huf j (by intro q e;exact hj ⟨q,e⟩)
      rw [h,hH,hX,hY]
      have hn (q:TwoColumnRows.Bank):j≠colSlot q:=fun e=>hj ⟨q,e⟩
      cases j with
      | inl j=>
        cases j with
        | prefixWire=>rfl
        | set j=>cases j <;> first | rfl | exact False.elim (hn (.count .table) rfl)
      | inr j=>
        cases j with
        | inl j=>
          rcases j with ⟨b,j⟩
          cases b <;> cases j <;> try rfl
          all_goals first
          | exact False.elim (hn (.kind .targetX) rfl)
          | exact False.elim (hn (.kind .targetY) rfl)
          | (rename_i j;cases j with
            | prefixWire=>rfl
            | set q=>cases q <;> first | rfl | exact False.elim (hn (.kind .anyX) rfl) | exact False.elim (hn (.kind .anyY) rfl))
        | inr j=>
          cases j with
          | count j=>cases j <;> rfl
          | kind j=>cases j <;> rfl
          | emit j=>exact False.elim (hn (.emit j) rfl)
          | out=>exact False.elim (hn .out rfl)
  subst u
  exact ticks_join hu (ticks_one rfl)


variable {N p r:ℕ}
def sourceInput (pair:Bool) (w:ℕ) (pre:Fin p→Fin N) (x y:Fin r→Fin N) (a:Fin r):Cfg :=
  ⟨some (.hist .next),none,owners (PrefixHistogram.input (ranks pre) N).stk
      (TwoRowMasks.input (ranks x) a.val N).stk
      (if pair then (TwoRowMasks.input (ranks y) a.val N).stk else fun _=>[])
      (ready pair w)⟩
def rowOutput (v:Fin r→Fin N) (a:Fin r):TwoRowMasks.Bank→List Bool :=
  maskOut (ranks v) (v a).val N

theorem source_mask_run (pair side:Bool) (v:Fin r→Fin N) (a:Fin r)
    (hist:PrefixHistogram.Bank→List Bool) (other:TwoRowMasks.Bank→List Bool) (cols:TwoColumnRows.Bank→List Bool):
    ∃ t≤5*(PrefixRankAppend.wire (ranks v)).length+(((ranks v).map fun j=>4*j+6).sum)+3*(v a).val+16,
      Ticks (TM2.step (machine pair)) t
        ⟨some (.mask side (.copy .take)),none,owners hist
          (if side then other else (TwoRowMasks.input (ranks v) a.val N).stk)
          (if side then (TwoRowMasks.input (ranks v) a.val N).stk else other) cols⟩
        ⟨some (nextMask pair side),none,owners hist
          (if side then other else rowOutput v a)
          (if side then rowOutput v a else other) cols⟩:=by
  have ha:a.val<(ranks v).length:=by rw [ranks_length];exact a.isLt
  obtain ⟨t,ht,h⟩:=mask_run pair side (ranks v) a.val N ha (ranks_mem v) hist other cols
  rw [ranks_get v a] at ht h
  exact ⟨t,ht,h⟩

theorem source_hist_eq (pre:Fin p→Fin N):
    histOut N (ranks pre)=PrefixHistogram.owners [] [] (HistogramBump.wire (List.ofFn (occurrenceCount pre))) [] :=by
  unfold histOut;rw [histogram_eq];rfl

theorem first_row (w:ℕ) (pre:Fin p→Fin N) (v:Fin r→Fin N) (a:Fin r)
    (hf:∀ j,occurrenceCount pre j<2^w):
    ∃ t,Ticks (TM2.step (machine false)) t (sourceInput false w pre v v a)
      (final false w (TwoFactorRows.rowsWire w (TwoFactorRowsBounds.firstInputs (occurrenceCount pre) (columnKindOfRow v a)))):=by
  let hO:=histOut N (ranks pre)
  let xI:=(TwoRowMasks.input (ranks v) a.val N).stk
  let xO:=rowOutput v a
  let noneY:TwoRowMasks.Bank→List Bool:=fun _=>[]
  let cI:=ready false w
  let cs:=firstColumns (occurrenceCount pre) v a
  have h₁:=hist_run false N (ranks pre) (ranks_mem pre) xI noneY cI
  have h₂:TM2.step (machine false) ⟨some .resetX,some false,owners hO xI noneY cI⟩=
    some ⟨some (.mask false (.copy .take)),none,owners hO xI noneY cI⟩:=rfl
  obtain ⟨t,ht,h₃⟩:=source_mask_run false false v a hO noneY cI
  have h₄:TM2.step (machine false) ⟨some .resetColumns,none,owners hO xO noneY cI⟩=
    some (columnState false w cs hO xO noneY):=rfl
  have hc:∀ c∈cs,c.n<2^w:=by
    intro c hc;unfold cs firstColumns at hc;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hc;exact hf j
  have hH:hO=PrefixHistogram.owners [] [] (TwoColumnRows.countWire cs) []:=by
    rw [show hO=histOut N (ranks pre) from rfl,source_hist_eq,first_counts]
  have hX:xO=TwoRowMasks.owners (fun _=>[]) (PrefixMask.output (cs.map TwoColumnRows.Column.ax)).stk (cs.map TwoColumnRows.Column.tx):=by
    have h:=first_masks (occurrenceCount pre) v a
    have hx:=congrFun h TwoKindRead.Bank.anyX
    have ht:=congrFun h TwoKindRead.Bank.targetX
    change cs.map TwoColumnRows.Column.ax=TwoRowMasks.anyMask (ranks v) N at hx
    change cs.map TwoColumnRows.Column.tx=TwoRowMasks.targetMask (v a).val N at ht
    rw [hx,ht];rfl
  have hY:noneY=TwoRowMasks.owners (fun _=>[]) (PrefixMask.output []).stk []:=by
    funext q;cases q with
    | any q=>cases q with
      | prefixWire=>rfl
      | set q=>cases q <;> rfl
    | _=>rfl
  have h₅:=col_run false w cs hc hO xO noneY hH hX hY
  have hT:=ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) h₃) (ticks_one h₄)) h₅
  rw [show cs.map (TwoColumnRows.Column.spec false)=_ from first_specs (occurrenceCount pre) v a] at hT
  exact ⟨_,hT⟩


theorem pair_row (w:ℕ) (pre:Fin p→Fin N) (x y:Fin r→Fin N) (a:Fin r)
    (hf:∀ j,occurrenceCount pre j<2^w):
    ∃ t,Ticks (TM2.step (machine true)) t (sourceInput true w pre x y a)
      (final true w (TwoFactorRows.rowsWire w (TwoFactorRowsBounds.pairInputs (occurrenceCount pre) (columnKindOfRow x a) (columnKindOfRow y a)))):=by
  let hO:=histOut N (ranks pre)
  let xI:=(TwoRowMasks.input (ranks x) a.val N).stk
  let yI:=(TwoRowMasks.input (ranks y) a.val N).stk
  let xO:=rowOutput x a
  let yO:=rowOutput y a
  let cI:=ready true w
  let cs:=pairColumns (occurrenceCount pre) x y a
  have h₁:=hist_run true N (ranks pre) (ranks_mem pre) xI yI cI
  have h₂:TM2.step (machine true) ⟨some .resetX,some false,owners hO xI yI cI⟩=
    some ⟨some (.mask false (.copy .take)),none,owners hO xI yI cI⟩:=rfl
  obtain ⟨t,ht,h₃⟩:=source_mask_run true false x a hO yI cI
  have h₄:TM2.step (machine true) ⟨some .resetY,none,owners hO xO yI cI⟩=
    some ⟨some (.mask true (.copy .take)),none,owners hO xO yI cI⟩:=rfl
  obtain ⟨t',ht',h₅⟩:=source_mask_run true true y a hO xO cI
  have h₆:TM2.step (machine true) ⟨some .resetColumns,none,owners hO xO yO cI⟩=
    some (columnState true w cs hO xO yO):=rfl
  have hc:∀ c∈cs,c.n<2^w:=by
    intro c hc;unfold cs pairColumns at hc;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hc;exact hf j
  have hH:hO=PrefixHistogram.owners [] [] (TwoColumnRows.countWire cs) []:=by
    rw [show hO=histOut N (ranks pre) from rfl,source_hist_eq,pair_counts]
  have h:=pair_masks (occurrenceCount pre) x y a
  have hX:xO=TwoRowMasks.owners (fun _=>[]) (PrefixMask.output (cs.map TwoColumnRows.Column.ax)).stk (cs.map TwoColumnRows.Column.tx):=by
    have hx:=congrFun h TwoKindRead.Bank.anyX
    have ht:=congrFun h TwoKindRead.Bank.targetX
    change cs.map TwoColumnRows.Column.ax=TwoRowMasks.anyMask (ranks x) N at hx
    change cs.map TwoColumnRows.Column.tx=TwoRowMasks.targetMask (x a).val N at ht
    rw [hx,ht];rfl
  have hY:yO=TwoRowMasks.owners (fun _=>[]) (PrefixMask.output (cs.map TwoColumnRows.Column.ay)).stk (cs.map TwoColumnRows.Column.ty):=by
    have hy:=congrFun h TwoKindRead.Bank.anyY
    have ht:=congrFun h TwoKindRead.Bank.targetY
    change cs.map TwoColumnRows.Column.ay=TwoRowMasks.anyMask (ranks y) N at hy
    change cs.map TwoColumnRows.Column.ty=TwoRowMasks.targetMask (y a).val N at ht
    rw [hy,ht];rfl
  have h₇:=col_run true w cs hc hO xO yO hH hX hY
  have hT:=ticks_join (ticks_join (ticks_join (ticks_join (ticks_join (ticks_join h₁ (ticks_one h₂)) h₃) (ticks_one h₄)) h₅) (ticks_one h₆)) h₇
  rw [show cs.map (TwoColumnRows.Column.spec true)=_ from pair_specs (occurrenceCount pre) x y a] at hT
  exact ⟨_,hT⟩

end SharpSparseBases.Algorithm.Binary.TwoSourceRow

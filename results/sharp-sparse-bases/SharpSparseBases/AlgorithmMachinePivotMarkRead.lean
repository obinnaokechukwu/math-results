module
public import SharpSparseBases.AlgorithmMachineBoxConcat
public import SharpSparseBases.AlgorithmMachineCompactCopy
public import SharpSparseBases.AlgorithmMachineRecountSource
public import SharpSparseBases.AlgorithmPivotCandidate
public import SharpSparseBases.AlgorithmMachineGreedyBoxSource
import Mathlib.Tactic
/-! Actual pivot-column mark computation: paid concatenate selected row,
middle tuple and singleton column masks, copy original incidence, then
read every original target. No mark cardinal or incidence flags supplied. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.PivotMarkRead
open SharpSparseBases.Algorithm WeightedGreedy
open Turing CountedStackCompiler StackLinker
open ConditionalTM2 (Ticks ticks_one ticks_join)
inductive Bank | box (b:BoxConcat.Bank) | read (b:Recount.Bank) | original | scratch
deriving DecidableEq, Repr, Fintype
inductive Phase | concat (p:BoxConcat.Phase) | copy (p:CompactCopy.Phase) | read (p:Recount.Phase) | done
deriving DecidableEq, Repr
instance:Inhabited Phase:=⟨.done⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def boxSlot:BoxConcat.Bank→Bank
  | .out=>.read (.read .data)
  | b=>.box b
def boxLayout:Layout BoxConcat.Alphabet Alphabet:=
  ⟨⟨boxSlot,by intro a b h;cases a <;> cases b <;> simp_all [boxSlot]⟩,fun _=>Equiv.refl Bool⟩
def copySlot:CompactCopy.Bank→Bank | .source=>.original | .work=>.scratch | .out=>.read .stream
def copyLayout:Layout CompactCopy.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def readLayout:Layout Recount.Alphabet Alphabet:=
  ⟨⟨Bank.read,fun _ _ h=>Bank.read.inj h⟩,fun _=>Equiv.refl Bool⟩
def machine:Phase→Stmt
  | .concat p=>relocate boxLayout Phase.concat (fun _=>.copy .take) (BoxConcat.machine p)
  | .copy p=>relocate copyLayout Phase.copy (fun _=>.read .request) (CompactCopy.machine p)
  | .read p=>relocate readLayout Phase.read (fun _=>.done) (Recount.machine p)
  | .done=>.halt
def owners (parts:Fin 3→List Bool) (row inc stream marks:List Bool):Bank→List Bool
  | .box b=>BoxConcat.owners parts [] [] b
  | .read b=>Recount.owners row [] [] [] [] [] stream [] marks b
  | .original=>inc | .scratch=>[]
def cfg (p:Option Phase) (r:Register) (parts:Fin 3→List Bool) (row inc stream marks:List Bool):Cfg:=
  ⟨p,r,owners parts row inc stream marks⟩
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | concat p=>rw [machine,relocate_calls];exact (BoxConcat.stack_calls p).trans (by decide)
  | copy p=>rw [machine,relocate_calls];exact (CompactCopy.stack_calls p).trans (by decide)
  | read p=>rw [machine,relocate_calls];exact Recount.stack_calls p
  | done=>decide
theorem liftExact {K P:Type} [DecidableEq K]
    (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register)
    (code:∀p,machine (tag p)=relocate e tag finish (child p))
    {n} {start:TM2.Cfg (fun _:K=>Bool) P Register} {v:Register} {s:K→List Bool}
    (h:Ticks (TM2.step child) n start ⟨none,v,s⟩)
    {a b:Bank→List Bool} {q:P}
    (ha:Related e tag finish start ⟨some (tag q),start.var,a⟩)
    (hb:project e b=s) (hf:∀j,(∀k,j≠e.slot k)→b j=a j) :
    Ticks (TM2.step machine) n ⟨some (tag q),start.var,a⟩ ⟨some (finish v),v,b⟩ := by
  obtain ⟨t,ht,he,hframe⟩:=halt_to_next e tag finish child machine code h ha
  have H:t=b:=by
    funext j
    by_cases hj:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hj
      have e1:=congrFun he k
      have e2:=congrFun hb k
      have hmap:(t (e.slot k)).map (e.symbols k).symm=(b (e.slot k)).map (e.symbols k).symm:=e1.trans e2.symm
      have H:=congrArg (List.map (e.symbols k)) hmap
      simpa [List.map_map,Function.comp_def] using H
    · have hw:∀k,j≠e.slot k:=fun k hk=>hj ⟨k,hk⟩
      exact (hframe j hw).trans (hf j hw).symm
  rw [H] at ht
  exact ht

theorem concatRun (row mid last inc:List Bool):
    Ticks (TM2.step machine) (2*(row.length+mid.length+last.length)+13)
      (cfg (some (.concat (.take 2 .move))) none ![row,mid,last] [] inc [] [])
      (cfg (some (.copy .take)) none (fun _=>[]) (row++mid++last) inc [] []):=by
  apply liftExact boxLayout Phase.concat (fun _=>.copy .take) BoxConcat.machine (fun _=>rfl) (BoxConcat.encoded row mid last none)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · intro j hj
    cases j with
    | box b=>cases b with
      | out=>rfl
      | part i=>exact (hj (.part i) rfl).elim
      | temp=>rfl
    | read b=>cases b with
      | read b=>cases b <;> first | rfl | exact (hj .out rfl).elim
      | _=>rfl
    | _=>rfl

theorem copyRun (row inc:List Bool):
    Ticks (TM2.step machine) (2*inc.length+3)
      (cfg (some (.copy .take)) none (fun _=>[]) row inc [] [])
      (cfg (some (.read .request)) none (fun _=>[]) row inc inc []):=by
  apply liftExact copyLayout Phase.copy (fun _=>.read .request) CompactCopy.machine (fun _=>rfl)
    (CompactCopy.encoded_copy inc [] none)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];cases b <;> rfl
  · funext b;change List.map id _=_;rw [List.map_id];cases b <;> simp [owners,copyLayout,copySlot,CompactCopy.owners,Recount.owners]
  · intro j hj
    cases j with
    | read b=>cases b <;> first | rfl | exact (hj .out rfl).elim
    | _=>rfl

theorem readReset (row:List Bool) (cs:List Recount.Request)
    (h:∀q∈cs,∀c∈q,∀i∈c,i<row.length):
    Ticks (TM2.step machine) (Recount.clock cs)
      (cfg (some (.read .request)) none (fun _=>[]) row (Recount.recountWire cs) (Recount.recountWire cs) [])
      (cfg (some .done) none (fun _=>[]) row (Recount.recountWire cs) [] (cs.map (Recount.requestHit row))):=by
  apply liftExact readLayout Phase.read (fun _=>.done) Recount.machine (fun _=>rfl) (Recount.encoded_recount row cs h)
  · refine ⟨rfl,rfl,?_⟩;funext b;change List.map id _=_;rw [List.map_id];rfl
  · funext b;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | read b=>exact (hj b rfl).elim
    | _=>rfl

theorem encoded (r m y:List Bool) (cs:List Recount.Request)
    (h:∀q∈cs,∀c∈q,∀i∈c,i<(r++m++y).length):
    Ticks (TM2.step machine) (2*(r.length+m.length+y.length)+13+2*(Recount.recountWire cs).length+3+Recount.clock cs+1)
      (cfg (some (.concat (.take 2 .move))) none ![r,m,y] [] (Recount.recountWire cs) [] [])
      (cfg none none (fun _=>[]) (r++m++y) (Recount.recountWire cs) [] (cs.map (Recount.requestHit (r++m++y)))):=by
  have h1:=concatRun r m y (Recount.recountWire cs)
  have h2:=copyRun (r++m++y) (Recount.recountWire cs)
  have h3:=readReset (r++m++y) cs h
  have h4:TM2.step machine (cfg (some .done) none (fun _=>[]) (r++m++y) (Recount.recountWire cs) [] (cs.map (Recount.requestHit (r++m++y))))=
    some (cfg none none (fun _=>[]) (r++m++y) (Recount.recountWire cs) [] (cs.map (Recount.requestHit (r++m++y)))):=rfl
  simpa [Nat.add_assoc] using ticks_join (ticks_join (ticks_join h1 h2) h3) (ticks_one h4)

variable {d R N C:ℕ} {Z:Fin d→Type} [∀ i,DecidableEq (Z i)] [∀ i,Fintype (Z i)]
def columnBox (rows:Finset (Fin R)) (z:GridTuple Z) (y:Fin N):GridBox R N Z:=⟨rows,fun i=>{z i},{y}⟩
theorem marks_exact (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (rows:Finset (Fin R)) (z:GridTuple Z) (y:Fin N):
    Recount.actualMarks E (columnBox rows z y)=pivotColumnMarks E z rows y:=by
  ext c
  simp only [Recount.actualMarks,pivotColumnMarks,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,z',hz,y',hy,h⟩
    have hZ:z'=z:=funext fun i=>Finset.mem_singleton.mp (hz i)
    have hy':y'=y:=Finset.mem_singleton.mp hy
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,by simpa [hZ,hy'] using h⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨hr,hE⟩:=Finset.mem_filter.mp hx
    exact ⟨x,hr,z,by simp [columnBox],y,by simp [columnBox],hE⟩
theorem encoded_source_column (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c) (rows:Finset (Fin R)) (z:GridTuple Z) (y:Fin N)
    (r m l:List Bool) (hmask:r++m++l=Recount.sourceRow order (columnBox rows z y)):
    let cs:=Recount.sourceRequests order incidence
    Ticks (TM2.step machine) (2*(r.length+m.length+l.length)+13+2*(Recount.recountWire cs).length+3+Recount.clock cs+1)
      (cfg (some (.concat (.take 2 .move))) none ![r,m,l] [] (Recount.recountWire cs) [] [])
      (cfg none none (fun _=>[]) (r++m++l) (Recount.recountWire cs) [] (Bitmap.mask (pivotColumnMarks E z rows y))) :=by
  intro cs
  have hv:=Recount.sourceRequest_valid order ho (columnBox rows z y) incidence
  have H:=encoded r m l cs (hmask.symm ▸ hv)
  have hm:=Recount.sourceMarks order ho (columnBox rows z y) E incidence hinc
  rw [hmask,hm,marks_exact] at H
  rw [hmask]
  exact H

theorem encoded_canonical_column (order:∀ i,List (Z i)) (ho:∀i z,z∈order i)
    (E:Fin C→Finset (GridCell (Fin R) (Fin N) Z)) (incidence:Fin C→List (GridCell (Fin R) (Fin N) Z))
    (hinc:∀c x,x∈incidence c↔x∈E c) (rows:Finset (Fin R)) (z:GridTuple Z) (y:Fin N):
    let r:=Bitmap.mask rows
    let m:=GreedyBox.middleMask order (fun i=>{z i})
    let l:=Bitmap.mask ({y}:Finset (Fin N))
    let cs:=Recount.sourceRequests (GreedyBox.canonicalOrder order) incidence
    Ticks (TM2.step machine) (2*(r.length+m.length+l.length)+13+2*(Recount.recountWire cs).length+3+Recount.clock cs+1)
      (cfg (some (.concat (.take 2 .move))) none ![r,m,l] [] (Recount.recountWire cs) [] [])
      (cfg none none (fun _=>[]) (r++m++l) (Recount.recountWire cs) [] (Bitmap.mask (pivotColumnMarks E z rows y))) :=by
  intro r m l cs
  have hO:∀q:Recount.Label R N Z,q∈GreedyBox.canonicalOrder order:=by
    intro q
    cases q with
    | inl x=>simp [GreedyBox.canonicalOrder,List.mem_ofFn]
    | inr q=>cases q with
      | inr y=>simp [GreedyBox.canonicalOrder,List.mem_ofFn]
      | inl a=>
        rcases a with ⟨i,z⟩
        simp [GreedyBox.canonicalOrder,List.mem_ofFn,List.mem_flatten,List.mem_map,ho]
  have hmask:r++m++l=Recount.sourceRow (GreedyBox.canonicalOrder order) (columnBox rows z y):=
    (GreedyBox.boxMask_order order (columnBox rows z y)).symm
  exact encoded_source_column _ hO E incidence hinc rows z y r m l hmask

end SharpSparseBases.Algorithm.Binary.PivotMarkRead

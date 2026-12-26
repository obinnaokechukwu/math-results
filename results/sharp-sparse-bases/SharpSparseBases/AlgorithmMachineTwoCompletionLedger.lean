module
public import SharpSparseBases.AlgorithmMachineTwoCompletionSource
public import SharpSparseBases.AlgorithmMachineFiniteDrainExcept
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoCompletionLedger
open Turing ConditionalTM2 StackLinker CountedStackCompiler
inductive Bank | now (k:TwoCompletionNow.Bank) | cmp (k:TwoCompletionCompare.Bank) | rev
deriving DecidableEq,Fintype
inductive Phase | now (q:TwoCompletionNow.Phase) | cmp (q:TwoCompletionCompare.Phase)
  | clear (q:FiniteDrain.Phase 2) | move (back:Bool) (q:ReverseMove.Phase) | mark | done
abbrev Alphabet (_:Bank):=Bool
abbrev Reg:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Reg
abbrev Stmt:=TM2.Stmt Alphabet Phase Reg
def best:Bank:=.cmp (.mask false)
def fresh:Bank:=.cmp (.mask true)
def valid:Bank:=.cmp .valid
def nowSlot :TwoCompletionNow.Bank→Bank
 | .union .out=>fresh | k=>.now k
def nowBack :Bank→TwoCompletionNow.Bank
 | .cmp (.mask true)=>.union .out | .now k=>k | _=>.work
theorem nowBack_left:Function.LeftInverse nowBack nowSlot:=by
  intro k;cases k with
  | union j=>cases j <;> rfl
  | _=>rfl
def nowLayout:Layout TwoCompletionNow.Alphabet Alphabet:=⟨⟨nowSlot,nowBack_left.injective⟩,fun _=>Equiv.refl Bool⟩
def cmpLayout:Layout TwoCompletionCompare.Alphabet Alphabet:=⟨⟨Bank.cmp,fun _ _ h=>Bank.cmp.inj h⟩,fun _=>Equiv.refl Bool⟩
def slots (i:Fin 2):Bank:=if i.val=0 then best else fresh
theorem slots_inj:Function.Injective slots:=by decide
def clearLayout:Layout Alphabet Alphabet:=⟨⟨id,fun _ _ h=>h⟩,fun _=>Equiv.refl Bool⟩
def reverseSlot (back:Bool):ReverseMove.Bank→Bank
 | .word=>if back then .rev else .cmp .output
 | .out=>if back then best else .rev
def reverseLayout (back:Bool):Layout ReverseMove.Alphabet Alphabet:=⟨⟨reverseSlot back,by cases back <;> intro i j h <;> cases i <;> cases j <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def afterMove (back:Bool):Phase:=if back then .mark else .move true .move
def machine:Phase→Stmt
 | .now q=>relocate nowLayout .now (fun _=>.cmp (.count false (.read false))) (TwoCompletionNow.machine q)
 | .cmp q=>relocate cmpLayout .cmp (fun _=>.clear (FiniteDrain.start 2)) (TwoCompletionCompare.machine q)
 | .clear q=>relocate clearLayout .clear (fun _=>.move false .move) (FiniteDrain.machine slots q)
 | .move b q=>relocate (reverseLayout b) (.move b) (fun _=>afterMove b) (ReverseMove.machine q)
 | .mark=>.push valid (fun _=>true) (.goto fun _=>.done)
 | .done=>.halt
def owners (current row col old new flag selected rev:List Bool):Bank→List Bool
 | .now k=>TwoCompletionNow.owners current row col [] [] [] k
 | .cmp k=>TwoCompletionCompare.owners old new [] [] flag selected k
 | .rev=>rev
def cfg (p:Option Phase) (current row col old new flag selected rev:List Bool):Cfg:=⟨p,none,owners current row col old new flag selected rev⟩
def input (useFinish active:Bool) (current row col old:List Bool):Cfg:=
  cfg (some (.now (.copy (if useFinish then 0 else 3) .take))) current row col old [] [active] [] []
def candidate (useFinish:Bool) (current row col:List Bool):List Bool:=
  if useFinish then List.zipWith (Bitmap.bitOp .union) current (row++col) else current
def output (useFinish active:Bool) (current row col old:List Bool):Cfg:=
  cfg none current row col (TwoCompletionCompare.choose active old (candidate useFinish current row col)) [] [true] [] []
theorem calls (p:Phase):stackCalls (machine p)≤3:=by
  cases p with
  | now q=>rw [machine,relocate_calls];exact TwoCompletionNow.calls q
  | cmp q=>rw [machine,relocate_calls];exact TwoCompletionCompare.calls q
  | clear q=>rw [machine,relocate_calls];exact (FiniteDrain.stack_calls _ q).trans (by decide)
  | move b q=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls q).trans (by decide)
  | mark | done=>simp [machine,stackCalls]
theorem stage {K Λ:Type} [DecidableEq K]
    (L:Layout (fun _:K=>Bool) Alphabet) (tag:Λ→Phase) (next:Phase)
    (child:Λ→TM2.Stmt (fun _:K=>Bool) Λ Reg)
    (hcode:∀ q,machine (tag q)=relocate L tag (fun _=>next) (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) Λ Reg} {s:K→List Bool}
    {b:Cfg} {o:Bank→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,none,s⟩)
    (hb:Related L tag (fun _=>next) a b)
    (ho:project L o=s)
    (hf:∀ j,(∀ k,j≠L.slot k) → o j=b.stk j):
    Ticks (TM2.step machine) n b ⟨some next,none,o⟩:=by
  obtain ⟨u,hu,hp,huf⟩:=halt_to_next L tag (fun _=>next) child machine hcode h hb
  have he:u=o:=by
    funext j;by_cases hj:∃ k,j=L.slot k
    · obtain ⟨k,rfl⟩:=hj
      have h1:=congrFun hp k
      have h2:=congrFun ho k
      rw [←h2] at h1
      have hh:=congrArg (List.map (L.symbols k)) h1
      simpa [project,List.map_map,Function.comp_def] using hh
    · rw [huf j (fun k e=>hj ⟨k,e⟩),hf j (fun k e=>hj ⟨k,e⟩)]
  subst u;exact hu
set_option linter.unusedSimpArgs false in
theorem now_stage (mode:Fin 4) (cur row col old new:List Bool) (active:Bool) (n:ℕ)
    (h:Ticks (TM2.step TwoCompletionNow.machine) n (TwoCompletionNow.cfg (some (.copy mode .take)) cur row col [] [] [])
      (TwoCompletionNow.cfg none cur row col [] [] new)):
    Ticks (TM2.step machine) n
      (cfg (some (.now (.copy mode .take))) cur row col old [] [active] [] [])
      (cfg (some (.cmp (.count false (.read false)))) cur row col old new [active] [] []):=by
  apply stage nowLayout Phase.now (.cmp (.count false (.read false))) TwoCompletionNow.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k
    cases k with
    | union k=>cases k <;> simp [project,nowLayout,nowSlot,cfg,owners,TwoCompletionNow.cfg,TwoCompletionNow.owners,TwoCompletionCompare.owners,fresh,Bitmap.owners]
    | _=>simp [project,nowLayout,nowSlot,cfg,owners,TwoCompletionNow.cfg,TwoCompletionNow.owners]
  · funext k
    cases k with
    | union k=>cases k <;> simp [project,nowLayout,nowSlot,cfg,owners,TwoCompletionNow.owners,TwoCompletionCompare.owners,fresh,Bitmap.owners]
    | _=>simp [project,nowLayout,nowSlot,cfg,owners,TwoCompletionNow.owners]
  · intro j hj
    cases j with
    | cmp j=>cases j with
      | mask b=>cases b with
        | false=>rfl
        | true=>exact False.elim (hj (.union .out) rfl)
      | count b=>cases b <;> rfl
      | _=>rfl
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem cmp_stage (cur row col old new:List Bool) (active:Bool):
    ∃ n≤5*(old.length+new.length)+13,Ticks (TM2.step machine) n
      (cfg (some (.cmp (.count false (.read false)))) cur row col old new [active] [] [])
      (cfg (some (.clear (FiniteDrain.start 2))) cur row col old new [] (TwoCompletionCompare.choose active old new) []):=by
  obtain ⟨n,hn,h⟩:=TwoCompletionCompare.encoded active old new
  refine ⟨n,hn,?_⟩
  apply stage cmpLayout Phase.cmp (.clear (FiniteDrain.start 2)) TwoCompletionCompare.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k
    change (TwoCompletionCompare.owners old new [] [] [active] [] k).map id=_
    simp [TwoCompletionCompare.cfg]
  · funext k
    change (TwoCompletionCompare.owners old new [] [] [] (TwoCompletionCompare.choose active old new) k).map id=_
    simp
  · intro j hj
    cases j with
    | cmp k=>exact False.elim (hj k rfl)
    | _=>rfl
theorem clear_stage (cur row col old new selected:List Bool):
    ∃ n≤2*(old.length+new.length+1)+1,Ticks (TM2.step machine) n
      (cfg (some (.clear (FiniteDrain.start 2))) cur row col old new [] selected [])
      (cfg (some (.move false .move)) cur row col [] [] [] selected []):=by
  let s:=owners cur row col old new [] selected []
  have hL:∀j,(s (slots j)).length≤old.length+new.length:=by
    intro j
    fin_cases j <;> simp [s,slots,best,fresh,owners,TwoCompletionCompare.owners]
  obtain ⟨n,hn,z,h,hl,hv,hclear,hframe⟩:=FiniteDrain.encoded_frame_except slots slots_inj s none (old.length+new.length) hL
  have hz:z.stk=owners cur row col [] [] [] selected []:=by
    funext j
    by_cases he:∃ k,j=slots k
    · obtain ⟨k,rfl⟩:=he
      rw [hclear k]
      fin_cases k <;> rfl
    · rw [hframe j (by intro k hk;exact he ⟨k,hk⟩)]
      cases j with
      | cmp j=>cases j with
        | mask b=>cases b with
          | false=>exact False.elim (he ⟨0,rfl⟩)
          | true=>exact False.elim (he ⟨1,rfl⟩)
        | count b=>cases b <;> rfl
        | _=>rfl
      | _=>rfl
  have he:z=⟨none,none,owners cur row col [] [] [] selected []⟩:=by cases z;simp_all
  rw [he] at h
  refine ⟨n,hn,?_⟩
  apply stage clearLayout Phase.clear (.move false .move) (FiniteDrain.machine slots) (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;change (s k).map id=_;simp [FiniteDrain.cfg]
  · funext k;change (owners cur row col [] [] [] selected [] k).map id=_;simp
  · intro j hj;exact False.elim (hj j rfl)
set_option linter.unusedSimpArgs false in
theorem move_first (cur row col selected:List Bool):
    Ticks (TM2.step machine) (selected.length+2)
      (cfg (some (.move false .move)) cur row col [] [] [] selected [])
      (cfg (some (.move true .move)) cur row col [] [] [] [] selected.reverse):=by
  apply stage (reverseLayout false) (Phase.move false) (.move true .move) ReverseMove.machine (fun _=>rfl) (ReverseMove.encoded selected [] none)
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,reverseLayout,reverseSlot,cfg,owners,ReverseMove.cfg,ReverseMove.owners,TwoCompletionCompare.owners]
  · funext k;cases k <;> simp [project,reverseLayout,reverseSlot,cfg,owners,ReverseMove.owners,TwoCompletionCompare.owners]
  · intro j hj
    cases j with
    | cmp j=>cases j with
      | output=>exact False.elim (hj .word rfl)
      | mask b | count b=>cases b <;> rfl
      | _=>rfl
    | rev=>exact False.elim (hj .out rfl)
    | _=>rfl
set_option linter.unusedSimpArgs false in
theorem move_second (cur row col selected:List Bool):
    Ticks (TM2.step machine) (selected.length+2)
      (cfg (some (.move true .move)) cur row col [] [] [] [] selected.reverse)
      (cfg (some .mark) cur row col selected [] [] [] []):=by
  have h:=ReverseMove.encoded selected.reverse [] none
  simp only [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  apply stage (reverseLayout true) (Phase.move true) .mark ReverseMove.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩;funext k;cases k <;> simp [project,reverseLayout,reverseSlot,cfg,owners,ReverseMove.cfg,ReverseMove.owners,best,TwoCompletionCompare.owners]
  · funext k;cases k <;> simp [project,reverseLayout,reverseSlot,cfg,owners,ReverseMove.owners,best,TwoCompletionCompare.owners]
  · intro j hj
    cases j with
    | cmp j=>cases j with
      | mask b=>cases b with
        | false=>exact False.elim (hj .out rfl)
        | true=>rfl
      | count b=>cases b <;> rfl
      | _=>rfl
    | rev=>exact False.elim (hj .word rfl)
    | _=>rfl
theorem mark_run (cur row col selected:List Bool):
    Ticks (TM2.step machine) 2
      (cfg (some .mark) cur row col selected [] [] [] [])
      (cfg none cur row col selected [] [true] [] []):=by
  have h:TM2.step machine (cfg (some .mark) cur row col selected [] [] [] [])=
    some (cfg (some .done) cur row col selected [] [true] [] []):=by
    simp [TM2.step,TM2.stepAux,machine,cfg,owners,valid,TwoCompletionCompare.owners]
    funext k;cases k with
    | cmp k=>cases k <;> first | rfl | (rename_i b;cases b <;> rfl)
    | _=>rfl
  exact ticks_join (ticks_one h) (ticks_one rfl)
def price (c r l old:ℕ):ℕ:=2*l+3+(2*r+3)+(2*c+3)+(5*c+4)+5*(old+c)+13+2*(old+c+1)+1+2*(old+c)+4+2
theorem encoded (useFinish active:Bool) (cur row col old:List Bool) (h:cur.length=(row++col).length):
    ∃ n≤price cur.length row.length col.length old.length,Ticks (TM2.step machine) n (input useFinish active cur row col old) (output useFinish active cur row col old):=by
  let new:=candidate useFinish cur row col
  have hn:new.length=cur.length:=by
    unfold new candidate
    cases useFinish <;> simp [h]
  let selected:=TwoCompletionCompare.choose active old new
  have hs:selected.length≤old.length+cur.length:=by
    unfold selected TwoCompletionCompare.choose
    split <;> omega
  have hnow:∃ t≤2*col.length+3+(2*row.length+3)+(2*cur.length+3)+(5*cur.length+4),
      Ticks (TM2.step machine) t (input useFinish active cur row col old)
        (cfg (some (.cmp (.count false (.read false)))) cur row col old new [active] [] []):=by
    cases useFinish
    · exact ⟨_,by omega,now_stage 3 cur row col old cur active _ (TwoCompletionNow.terminal cur row col)⟩
    · exact ⟨_,by omega,now_stage 0 cur row col old _ active _ (TwoCompletionNow.finish cur row col h)⟩
  obtain ⟨n,hn',h1⟩:=hnow
  obtain ⟨m,hm,h2⟩:=cmp_stage cur row col old new active
  obtain ⟨k,hk,h3⟩:=clear_stage cur row col old new selected
  have h4:=move_first cur row col selected
  have h5:=move_second cur row col selected
  have h6:=mark_run cur row col selected
  refine ⟨_,?_,ticks_join h1 (ticks_join h2 (ticks_join h3 (ticks_join h4 (ticks_join h5 h6))))⟩
  unfold price;omega
end SharpSparseBases.Algorithm.Binary.TwoCompletionLedger

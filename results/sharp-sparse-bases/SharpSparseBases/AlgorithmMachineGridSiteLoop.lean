module
public import SharpSparseBases.AlgorithmMachineGridSiteClean
public import SharpSparseBases.AlgorithmMachineLocalEnumeration
public import SharpSparseBases.AlgorithmMachineLocalUnaryInvariant

/-! Flag-driven actual grid-site traversal. Source coordinate order
is slowest first; physical odometer rank 0 is fastest, so lower owners
are aliased via Fin.rev. At each genuine odometer state the actual
site and original raw E/class F lookups execute, physically archive
both outputs and clear all owned scratch. No expanded site list is
an input. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridSiteLoop
open Turing ConditionalTM2 CountedStackCompiler StackLinker LocalOdometer
inductive Bank (H:ℕ) | core (k:GridSiteClean.Bank H) | hi (j:Fin H) | raw | marks
deriving DecidableEq, Repr, Fintype
inductive Phase (H:ℕ) | site (p:GridSiteClean.Phase H) | advance (p:LocalOdometer.Phase H) | after (wrap:Bool) | reverseHit | reverseMarks | done
deriving DecidableEq, Repr
abbrev Alphabet {H:ℕ} (_:Bank H):=Bool
abbrev Reg:=Option Bool
abbrev Stmt (H:ℕ):=TM2.Stmt (Alphabet (H:=H)) (Phase H) Reg
abbrev Cfg (H:ℕ):=TM2.Cfg (Alphabet (H:=H)) (Phase H) Reg
def siteLayout (H:ℕ):Layout (GridSiteClean.Alphabet (H:=H)) (Alphabet (H:=H)):=⟨⟨Bank.core,fun _ _ h=>Bank.core.inj h⟩,fun _=>Equiv.refl Bool⟩
def odSlot {H:ℕ}:LocalOdometer.Bank H→Bank H
 | .lo j=>.core (.site (.select (.index j.rev))) | .hi j=>.hi j
def odLayout (H:ℕ):Layout (LocalOdometer.Alphabet (K:=H)) (Alphabet (H:=H)):=
  ⟨⟨odSlot,by intro k l h;cases k <;> cases l <;> simp_all [odSlot]⟩,fun _=>Equiv.refl Bool⟩
def start {H:ℕ} (hH:0<H):Phase H:=.site (.site (.select (.read ⟨0,hH⟩ .skip)))
def pop {H:ℕ} (k:Bank H) (q:Stmt H):Stmt H:=.pop k (fun _ x=>x) q
def put {H:ℕ} (k:Bank H) (q:Stmt H):Stmt H:=.push k (fun r=>r.getD false) q
def go {H:ℕ} (p:Phase H):Stmt H:=.goto fun _=>p
def machine {H:ℕ} (hH:0<H):Phase H→Stmt H
 | .site p=>relocate (siteLayout H) Phase.site (fun _=>.advance (firstPhase H)) (GridSiteClean.machine hH p)
 | .advance p=>relocate (odLayout H) Phase.advance (fun r=>.after (r.getD true)) (LocalOdometer.machine p)
 | .after true=>.load (fun _=>none) (go .reverseHit)
 | .after false=>.load (fun _=>none) (go (start hH))
 | .reverseHit=>pop (.core .revHit) (.branch Option.isSome (put .raw (go .reverseHit)) (go .reverseMarks))
 | .reverseMarks=>pop (.core .revMarks) (.branch Option.isSome (put .marks (go .reverseMarks)) (go .done))
 | .done=>.halt

def index {H:ℕ} (s:State H):Fin H→ℕ:=fun i=>(s.1 i.rev).length
def radices {H:ℕ} (axes:Fin H→List ℕ):Fin H→ℕ:=fun i=>(axes i.rev).length

def owners {H:ℕ} (hH:0<H) (s:State H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (E:List Recount.Request) (P:List ℕ→Bool)
    (revM revF raw marks:List Bool):Bank H→List Bool
 | .core k=>(GridSiteClean.input hH (index s) sizes axes E P revM revF).stk k
 | .hi j=>s.2 j | .raw=>raw | .marks=>marks
def cfg {H:ℕ} (hH:0<H) (p:Phase H) (v:Reg) (s:State H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ)
    (E:List Recount.Request) (P:List ℕ→Bool) (revM revF raw marks:List Bool):Cfg H:=
  ⟨some p,v,owners hH s sizes axes E P revM revF raw marks⟩
theorem valid_index {H:ℕ} (axes:Fin H→List ℕ) (ha:∀ i,0<(axes i).length) (n:ℕ):
    ∀ i,index (iterate (initialState (radices axes)) n) i<(axes i).length:=by
  intro i
  have he:=iterate_radix (initialState (radices axes)) n i.rev
  rw [initial_radix (radices axes) (fun j=>ha j.rev)] at he
  simp only [radices,Fin.rev_rev,radix] at he
  unfold index;omega

theorem stack_calls {H:ℕ} (hH:0<H) (p:Phase H):stackCalls (machine hH p)≤4:=by
  cases p with
  | site p=>rw [machine,relocate_calls];exact GridSiteClean.stack_calls hH p
  | advance p=>rw [machine,relocate_calls];exact (LocalOdometer.stack_calls p).trans (by decide)
  | after b=>cases b <;> simp [machine,go,stackCalls]
  | reverseHit | reverseMarks | done=>simp [machine,pop,put,go,stackCalls]

-- Source actual cell ranks come from physical axis record lookup. All
-- rank bounds are from literal chosen list entries, not output advice.
def selectedAt {H:ℕ} (axes:Fin H→List ℕ) (ha:∀ i,0<(axes i).length) (n:ℕ):Fin H→ℕ:=
  GridRankSelection.selected (index (iterate (initialState (radices axes)) n)) axes (valid_index axes ha n)

theorem selected_bound {H:ℕ} (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (ha:∀ i,0<(axes i).length) (hb:∀ i,∀ z∈axes i,z<sizes i) (n:ℕ):
    ∀ i,selectedAt axes ha n i<sizes i:=by
  intro i;exact hb i _ (List.getElem_mem (valid_index axes ha n i))

def marksAt {H:ℕ} (hH:0<H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (ha:∀ i,0<(axes i).length) (E:List Recount.Request) (n:ℕ):List Bool:=
  GridSiteClean.siteMarks hH (index (iterate (initialState (radices axes)) n)) sizes axes (valid_index axes ha n) E

def hitAt {H:ℕ} (axes:Fin H→List ℕ) (ha:∀ i,0<(axes i).length) (P:List ℕ→Bool) (n:ℕ):Bool:=P (List.ofFn (selectedAt axes ha n))

def stepPrice {H:ℕ} (hH:0<H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (ha:∀ i,0<(axes i).length) (E:List Recount.Request) (P:List ℕ→Bool) (U n:ℕ):ℕ:=
  GridSiteClean.price hH (index (iterate (initialState (radices axes)) n)) sizes axes (valid_index axes ha n) E P+H*(U+2)+2

set_option linter.unusedSimpArgs false in
theorem encoded_stage {H:ℕ} (hH:0<H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (ha:∀ i,0<(axes i).length)
    (hb:∀ i,∀ z∈axes i,z<sizes i) (E:List Recount.Request) (P:List ℕ→Bool) (U n:ℕ)
    (hU:∀ i,radices axes i≤U) (hE:∀ q∈E,∀ a∈q,∀ i∈a,i<CellAddressRecount.width hH sizes) (revM revF:List Bool):
    let s:=iterate (initialState (radices axes)) n
    let z:=iterate (initialState (radices axes)) (n+1)
    ∃ t≤stepPrice hH sizes axes ha E P U n,
      Ticks (TM2.step (machine hH)) t (cfg hH (start hH) none s sizes axes E P revM revF [] [])
      (cfg hH (if overflow s then .reverseHit else start hH) none z sizes axes E P
        ((marksAt hH sizes axes ha E n).reverse++revM) (hitAt axes ha P n::revF) [] []) := by
  intro s z
  let idx:=index s
  let selected:=selectedAt axes ha n
  let m:=marksAt hH sizes axes ha E n
  let v:=hitAt axes ha P n
  let M:=m.reverse++revM
  let F:=v::revF
  have hidx:=valid_index axes ha n
  have hsv:=selected_bound sizes axes ha hb n
  have hc:∀ i∈CellAddressRecount.cell hH sizes selected,i<CellAddressRecount.width hH sizes:=
    CellAddressWriter.addresses_fit ⟨0,hH⟩ sizes selected 0 hsv
  have hp:LocalDense.Valid (List.ofFn sizes) (List.ofFn selected):=
    LocalGridMembership.valid_ofFn sizes (fun i=>⟨selected i,hsv i⟩)
  have h0:=GridSiteClean.encoded hH idx sizes axes hidx E P revM revF hc hE hp
  have hr0:Related (siteLayout H) Phase.site (fun _=>.advance (firstPhase H))
      (GridSiteClean.input hH idx sizes axes E P revM revF)
      (cfg hH (start hH) none s sizes axes E P revM revF [] []) := by
    refine ⟨rfl,rfl,?_⟩;funext k;change ((GridSiteClean.input hH idx sizes axes E P revM revF).stk k).map id=_;rw [List.map_id]
  obtain ⟨a,hsite,haV,haF⟩:=halt_to_next (siteLayout H) Phase.site (fun _=>.advance (firstPhase H))
    (GridSiteClean.machine hH) (machine hH) (fun _=>rfl) h0 hr0
  have he:a=owners hH s sizes axes E P M F [] []:=by
    funext k
    cases k with
    | core k=>have hh:=congrFun haV k;change (a (.core k)).map id=_ at hh;rw [List.map_id] at hh;exact hh
    | hi j | raw | marks=>apply haF;intro k;cases k <;> simp [siteLayout]
  subst a
  have hcan:=iterate_canonical (radices axes) n
  have hcan':=iterate_canonical (radices axes) (n+1)
  obtain ⟨u,hu,ho⟩:=actual_iterate_step (radices axes) (fun i=>ha i.rev) U n hU none
  have hr:Related (odLayout H) Phase.advance (fun r=>.after (r.getD true))
      (LocalOdometer.cfg (firstPhase H) none s.1 s.2)
      (cfg hH (.advance (firstPhase H)) none s sizes axes E P M F [] []) := by
    refine ⟨rfl,rfl,?_⟩;funext k
    cases k with
    | lo j=>
      simp [project,odLayout,odSlot,cfg,owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners,GridSiteEval.input,GridSiteEval.owners,GridRankSelection.owners,index,Fin.rev_rev,LocalOdometer.cfg,LocalOdometer.owners,RowLookup.tokens]
      exact (hcan j).1.symm
    | hi j=>simp [project,odLayout,odSlot,cfg,owners,LocalOdometer.cfg,LocalOdometer.owners]
  obtain ⟨b,hb',hbV,hbF⟩:=halt_to_next (odLayout H) Phase.advance (fun r=>.after (r.getD true))
    LocalOdometer.machine (machine hH) (fun _=>rfl) ho hr
  have hbget (k:LocalOdometer.Bank H):b (odSlot k)=LocalOdometer.owners z.1 z.2 k:=by
    have hh:=congrFun hbV k;change (b (odSlot k)).map id=_ at hh;rw [List.map_id] at hh;exact hh
  have frameCore (k:GridSiteClean.Bank H) (hk:∀ j,k≠.site (.select (.index j))):
      b (.core k)=(cfg hH (.advance (firstPhase H)) none s sizes axes E P M F [] []).stk (.core k):=by
    apply hbF
    intro z
    cases z with
    | lo j=>simp [odLayout,odSlot,hk]
    | hi j=>simp [odLayout,odSlot]
  have hbEq:b=owners hH z sizes axes E P M F [] []:=by
    funext k
    cases k with
    | hi j=>exact hbget (.hi j)
    | raw | marks=>apply hbF;intro k;cases k <;> simp [odLayout,odSlot]
    | core k=>cases k with
      | site k=>cases k with
        | select k=>cases k with
          | index j=>
            have hh:=hbget (.lo j.rev)
            change b (.core (.site (.select (.index j.rev.rev))))=z.1 j.rev at hh
            rw [Fin.rev_rev] at hh
            rw [(hcan' j.rev).1] at hh
            exact hh
          | rank j=>exact frameCore (.site (.select (.rank j))) (by intro k;simp)
          | axis j=>exact frameCore (.site (.select (.axis j))) (by intro k;simp)
          | used=>exact frameCore (.site (.select .used)) (by intro k;simp)
          | saved=>exact frameCore (.site (.select .saved)) (by intro k;simp)
        | marks k=>
          have hh:=frameCore (.site (.marks k)) (by intro j;simp)
          cases k with
          | addr k=>cases k <;> exact hh
          | read k=>exact hh
        | hit k=>
          have hh:=frameCore (.site (.hit k)) (by intro j;simp)
          cases k with
          | addr k=>cases k <;> exact hh
          | _=>exact hh
      | revMarks=>exact frameCore .revMarks (by intro j;simp)
      | revHit=>exact frameCore .revHit (by intro j;simp)
      | clearWork=>exact frameCore .clearWork (by intro j;simp)
  subst b
  have hafter:TM2.step (machine hH) (cfg hH (.after (overflow s)) (some (overflow s)) z sizes axes E P M F [] [])=
      some (cfg hH (if overflow s then .reverseHit else start hH) none z sizes axes E P M F [] []):=by cases h:overflow s <;> rfl
  refine ⟨GridSiteClean.price hH idx sizes axes hidx E P+u+1,by change _≤GridSiteClean.price hH idx sizes axes hidx E P+H*(U+2)+2;omega,?_⟩
  exact ticks_join (ticks_join hsite hb') (ticks_one hafter)

def orderedMarks {H:ℕ} (hH:0<H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (ha:∀ i,0<(axes i).length) (E:List Recount.Request) (n:ℕ):ℕ→List Bool
 | 0=>[]
 | k+1=>marksAt hH sizes axes ha E n++orderedMarks hH sizes axes ha E (n+1) k

def orderedHits {H:ℕ} (axes:Fin H→List ℕ) (ha:∀ i,0<(axes i).length) (P:List ℕ→Bool) (n:ℕ):ℕ→List Bool
 | 0=>[]
 | k+1=>hitAt axes ha P n::orderedHits axes ha P (n+1) k

def runPrice {H:ℕ} (hH:0<H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (ha:∀ i,0<(axes i).length) (E:List Recount.Request) (P:List ℕ→Bool) (U n:ℕ):ℕ→ℕ
 | 0=>0
 | k+1=>stepPrice hH sizes axes ha E P U n+runPrice hH sizes axes ha E P U (n+1) k

theorem encoded_until_end {H:ℕ} (hH:0<H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (ha:∀ i,0<(axes i).length)
    (hb:∀ i,∀ z∈axes i,z<sizes i) (E:List Recount.Request) (P:List ℕ→Bool) (U n:ℕ)
    (hU:∀ i,radices axes i≤U) (hE:∀ q∈E,∀ a∈q,∀ i∈a,i<CellAddressRecount.width hH sizes) (revM revF:List Bool)
    (hn:n<capacity (initialState (radices axes))):
    let cap:=capacity (initialState (radices axes))
    ∃ t≤runPrice hH sizes axes ha E P U n (cap-n),Ticks (TM2.step (machine hH)) t
      (cfg hH (start hH) none (iterate (initialState (radices axes)) n) sizes axes E P revM revF [] [])
      (cfg hH .reverseHit none (iterate (initialState (radices axes)) cap) sizes axes E P
        ((orderedMarks hH sizes axes ha E n (cap-n)).reverse++revM) ((orderedHits axes ha P n (cap-n)).reverse++revF) [] []) := by
  intro cap
  obtain ⟨t,ht,h⟩:=encoded_stage hH sizes axes ha hb E P U n hU hE revM revF
  have hov:=iterate_overflow (radices axes) n hn
  change overflow (iterate (initialState (radices axes)) n)=decide (n+1=cap) at hov
  rw [hov] at h
  by_cases hlast:n+1=cap
  · have hcount:cap-n=1:=by omega
    rw [hcount]
    simp [hlast,orderedMarks,orderedHits,runPrice] at h ⊢
    exact ⟨t,ht,h⟩
  · have hnext:n+1<cap:=by omega
    have hc:cap-n=(cap-(n+1))+1:=by omega
    rw [hc]
    simp [hlast] at h
    obtain ⟨u,hu,hrec⟩:=encoded_until_end hH sizes axes ha hb E P U (n+1) hU hE
      ((marksAt hH sizes axes ha E n).reverse++revM) (hitAt axes ha P n::revF) hnext
    refine ⟨t+u,?_,?_⟩
    · change u≤runPrice hH sizes axes ha E P U (n+1) (cap-(n+1)) at hu
      simp [runPrice];omega
    · simpa [orderedMarks,orderedHits,List.reverse_append,List.reverse_cons,List.append_assoc] using ticks_join h hrec
termination_by capacity (initialState (radices axes))-n
decreasing_by omega
set_option linter.unusedSimpArgs false in
theorem reverse_hits {H:ℕ} (hH:0<H) (s:State H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (E:List Recount.Request) (P:List ℕ→Bool)
    (revM revF raw marks:List Bool) (v:Reg):
    Ticks (TM2.step (machine hH)) (revF.length+1)
      (cfg hH .reverseHit v s sizes axes E P revM revF raw marks)
      (cfg hH .reverseMarks none s sizes axes E P revM [] (revF.reverse++raw) marks) := by
  induction revF generalizing raw v with
  | nil=>apply ticks_one;simp [TM2.step,TM2.stepAux,machine,pop,put,go,cfg,owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners]
  | cons x xs ih=>
    have h:TM2.step (machine hH) (cfg hH .reverseHit v s sizes axes E P revM (x::xs) raw marks)=
      some (cfg hH .reverseHit (some x) s sizes axes E P revM xs (x::raw) marks):=by
      simp [TM2.step,TM2.stepAux,machine,pop,put,go,cfg,owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners,Function.update]
      funext k;cases k with | core k=>cases k <;> rfl | _=>rfl
    simpa [List.reverse_cons,List.append_assoc,Nat.add_comm,Nat.add_assoc] using Ticks.cons h (ih (x::raw) (some x))

set_option linter.unusedSimpArgs false in
theorem reverse_marks {H:ℕ} (hH:0<H) (s:State H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (E:List Recount.Request) (P:List ℕ→Bool)
    (revM raw marks:List Bool) (v:Reg):
    Ticks (TM2.step (machine hH)) (revM.length+2)
      (cfg hH .reverseMarks v s sizes axes E P revM [] raw marks)
      ⟨none,none,owners hH s sizes axes E P [] [] raw (revM.reverse++marks)⟩ := by
  induction revM generalizing marks v with
  | nil=>
    have h:TM2.step (machine hH) (cfg hH .reverseMarks v s sizes axes E P [] [] raw marks)=
      some (cfg hH .done none s sizes axes E P [] [] raw marks):=by simp [TM2.step,TM2.stepAux,machine,pop,put,go,cfg,owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners]
    exact .cons h (.cons rfl (.nil _))
  | cons x xs ih=>
    have h:TM2.step (machine hH) (cfg hH .reverseMarks v s sizes axes E P (x::xs) [] raw marks)=
      some (cfg hH .reverseMarks (some x) s sizes axes E P xs [] raw (x::marks)):=by
      simp [TM2.step,TM2.stepAux,machine,pop,put,go,cfg,owners,GridSiteClean.input,GridSiteClean.cfg,GridSiteClean.owners,Function.update]
      funext k;cases k with | core k=>cases k <;> rfl | _=>rfl
    simpa [List.reverse_cons,List.append_assoc] using Ticks.cons h (ih (x::marks) (some x))

theorem encoded {H:ℕ} (hH:0<H) (sizes:Fin H→ℕ) (axes:Fin H→List ℕ) (ha:∀ i,0<(axes i).length)
    (hb:∀ i,∀ z∈axes i,z<sizes i) (E:List Recount.Request) (P:List ℕ→Bool) (U:ℕ)
    (hU:∀ i,radices axes i≤U) (hE:∀ q∈E,∀ a∈q,∀ i∈a,i<CellAddressRecount.width hH sizes):
    let cap:=capacity (initialState (radices axes))
    let raw:=orderedHits axes ha P 0 cap
    let marks:=orderedMarks hH sizes axes ha E 0 cap
    ∃ t≤runPrice hH sizes axes ha E P U 0 cap+raw.length+marks.length+3,
    Ticks (TM2.step (machine hH)) t
      (cfg hH (start hH) none (initialState (radices axes)) sizes axes E P [] [] [] [])
      ⟨none,none,owners hH (iterate (initialState (radices axes)) cap) sizes axes E P [] [] raw marks⟩ := by
  intro cap raw marks
  have hc:0<cap:=by
    have h:=rank_lt_capacity (initialState (radices axes));rw [initial_rank] at h;exact h
  obtain ⟨t,ht,h⟩:=encoded_until_end hH sizes axes ha hb E P U 0 hU hE [] [] hc
  simp only [Nat.sub_zero,List.append_nil,iterate] at h ht
  have h2:=reverse_hits hH (iterate (initialState (radices axes)) cap) sizes axes E P marks.reverse raw.reverse [] [] none
  have h3:=reverse_marks hH (iterate (initialState (radices axes)) cap) sizes axes E P marks.reverse raw [] none
  simp only [List.reverse_reverse,List.length_reverse,List.append_nil] at h2 h3
  change t≤runPrice hH sizes axes ha E P U 0 cap at ht
  refine ⟨t+(raw.length+1)+(marks.length+2),by omega,?_⟩
  exact ticks_join (ticks_join h h2) h3
end SharpSparseBases.Algorithm.Binary.GridSiteLoop

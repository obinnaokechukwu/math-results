module
public import SharpSparseBases.AlgorithmMachineRowCoverSite

/-! Actual complete row-cover bitmap from dense source row/mark tables,
selected sample bitmap, and a physical target counter. Every actual
target is queried with the existing Site machine. Mark-row index
increments physically after each query, original I index stays. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RowCoverRow
open Turing StackLinker CountedStackCompiler
open ConditionalTM2 (Ticks ticks_join ticks_one)
inductive Bank | site (b:RowCoverSite.Bank) | remaining | reversed | out
deriving DecidableEq, Repr, Fintype
abbrev Alphabet (_:Bank):=Bool
abbrev Register:=Option Bool
inductive Phase | next | reset | site (p:RowCoverSite.Phase) | emit | reverse (p:ReverseMove.Phase) | done
deriving DecidableEq, Repr
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register
def siteLayout:Layout RowCoverSite.Alphabet Alphabet:=
  ⟨⟨Bank.site,fun _ _ h=>Bank.site.inj h⟩,fun _=>Equiv.refl Bool⟩
def revSlot:ReverseMove.Bank→Bank
  | .word=>.reversed | .out=>.out
def revLayout:Layout ReverseMove.Alphabet Alphabet:=
  ⟨⟨revSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def markIndex:Bank:=.site (.read true .row)
def go (p:Phase):Stmt:=.goto fun _=>p
def machine:Phase→Stmt
  | .next=>.pop .remaining (fun _ x=>x) (.branch Option.isSome (go .reset) (go (.reverse .move)))
  | .reset=>.load (fun _=>none) (go (.site (.read false RowCoverSite.initRead)))
  | .site p=>relocate siteLayout Phase.site (fun _=>.emit) (RowCoverSite.machine p)
  | .emit=>.push .reversed (fun x=>x.getD false) (.push markIndex (fun _=>false) (go .next))
  | .reverse p=>relocate revLayout Phase.reverse (fun _=>.done) (ReverseMove.machine p)
  | .done=>.halt
def owners (site:RowCoverSite.Bank→List Bool) (remaining rev out:List Bool):∀ k:Bank,List (Alphabet k)
  | .site b=>site b | .remaining=>remaining | .reversed=>rev | .out=>out
def cfg (p:Option Phase) (r:Register) (s:RowCoverSite.Bank→List Bool) (remaining rev out:List Bool):Cfg:=
  ⟨p,r,owners s remaining rev out⟩
def ready (x q N:ℕ) (I marks selected:List Bool) (C:ℕ) (rev:List Bool) (r:Register):Cfg:=
  cfg (some .next) r (RowCoverSite.input x q N I marks selected).stk (List.replicate C false) rev []
def output (x q N:ℕ) (I marks selected:List Bool) (row:List Bool):Cfg:=
  cfg none none (RowCoverSite.input x q N I marks selected).stk [] [] row
def priceHead (x q N:ℕ):ℕ:=RowCoverSite.readPrice x N+RowCoverSite.readPrice q N+4*N+8
theorem stack_calls (p:Phase):stackCalls (machine p)≤4:=by
  cases p with
  | site p=>rw [machine,relocate_calls];exact RowCoverSite.stack_calls p
  | reverse p=>rw [machine,relocate_calls];exact (ReverseMove.stack_calls p).trans (by decide)
  | _=>decide
set_option linter.unusedSimpArgs false in
theorem head (x q N:ℕ) (a row b c mark d selected rev:List Bool) (C:ℕ) (r:Register)
    (ha:a.length=x*N) (hc:c.length=q*N) (hr:row.length=N) (hm:mark.length=N) (hs:selected.length=N):
    Ticks (TM2.step machine) (priceHead x q N)
      (ready x q N (a++row++b) (c++mark++d) selected (C+1) rev r)
      (ready x (q+1) N (a++row++b) (c++mark++d) selected C
        (RowCoverIntersect.hit selected row mark::rev) (some (RowCoverIntersect.hit selected row mark))) := by
  let I:=a++row++b
  let M:=c++mark++d
  let s:=(RowCoverSite.input x q N I M selected).stk
  let rem:=List.replicate C false
  let hit:=RowCoverIntersect.hit selected row mark
  have h₁:TM2.step machine (ready x q N I M selected (C+1) rev r)=
    some (cfg (some .reset) (some false) s rem rev []):=by
      simp [ready,cfg,owners,machine,TM2.step,TM2.stepAux,Function.update,go,s,rem,List.replicate_succ]
      funext k;cases k <;> rfl
  have h₂:TM2.step machine (cfg (some .reset) (some false) s rem rev [])=
    some (cfg (some (.site (.read false RowCoverSite.initRead))) none s rem rev []):=rfl
  have hr':Related siteLayout Phase.site (fun _=>.emit)
      (RowCoverSite.input x q N I M selected) (cfg (some (.site (.read false RowCoverSite.initRead))) none s rem rev []):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change (s k).map id=_
    simp [s]
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next siteLayout Phase.site (fun _=>.emit)
    RowCoverSite.machine machine (fun _=>rfl) (RowCoverSite.encoded x q N a row b c mark d selected ha hc hr hm hs) hr'
  have he:u=owners s rem rev []:=by
    funext k
    cases k with
    | site b=>
      have h:=congrFun hp b
      change (u (.site b)).map id=s b at h
      simpa only [List.map_id_fun,id_eq,owners] using h
    | _=>exact hf _ (by intro b e;cases e)
  rw [he] at hu
  have h₃:TM2.step machine (cfg (some .emit) (some hit) s rem rev [])=
    some (ready x (q+1) N I M selected C (hit::rev) (some hit)):=by
      simp [ready,cfg,owners,machine,TM2.step,TM2.stepAux,Function.update,go,s,rem,markIndex]
      funext k
      cases k with
      | site k=>cases k with
        | read side b=>cases side <;> cases b <;> rfl
        | _=>rfl
      | _=>rfl
  have hh:=ticks_join (ticks_join (ticks_join (ticks_one h₁) (ticks_one h₂)) hu) (ticks_one h₃)
  have hp:priceHead x q N=1+1+(RowCoverSite.readPrice x N+RowCoverSite.readPrice q N+4*N+5)+1:=by unfold priceHead;omega
  rw [hp]
  exact hh
def scanPrice (x q N:ℕ):ℕ→ℕ
  | 0=>0
  | C+1=>priceHead x q N+scanPrice x (q+1) N C
theorem scan (x q N:ℕ) (a row b c d selected rev:List Bool) (marks:List (List Bool)) (r:Register)
    (ha:a.length=x*N) (hc:c.length=q*N) (hr:row.length=N) (hm:∀ m∈marks,m.length=N) (hs:selected.length=N):
    ∃ v,Ticks (TM2.step machine) (scanPrice x q N marks.length)
      (ready x q N (a++row++b) (c++marks.flatten++d) selected marks.length rev r)
      (ready x (q+marks.length) N (a++row++b) (c++marks.flatten++d) selected 0
        ((marks.map (RowCoverIntersect.hit selected row)).reverse++rev) v) := by
  induction marks generalizing q c rev r with
  | nil=>exact ⟨r,by simp [scanPrice];exact .nil _⟩
  | cons m ms ih=>
    have hM:=hm m (by simp)
    have h₁:=head x q N a row b c m (ms.flatten++d) selected rev ms.length r ha hc hr hM hs
    have hlen:(c++m).length=(q+1)*N:=by simp [hc,hM,Nat.add_mul]
    obtain ⟨v,ht⟩:=ih (q+1) (c++m) ((RowCoverIntersect.hit selected row m)::rev)
      (some (RowCoverIntersect.hit selected row m)) hlen (fun k hk=>hm k (by simp [hk]))
    simp only [List.append_assoc] at h₁ ht
    refine ⟨v,?_⟩
    simpa [scanPrice,List.reverse_cons,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join h₁ ht
set_option linter.unusedSimpArgs false in
theorem finish (x q N:ℕ) (I marks selected rev:List Bool) (r:Register):
    Ticks (TM2.step machine) (rev.length+4)
      (ready x q N I marks selected 0 rev r) (output x q N I marks selected rev.reverse) := by
  let s:=(RowCoverSite.input x q N I marks selected).stk
  have h₁:TM2.step machine (ready x q N I marks selected 0 rev r)=
    some (cfg (some (.reverse .move)) none s [] rev []):=by
      simp [machine,ready,cfg,owners,go,TM2.step,TM2.stepAux,s]
  have hrel:Related revLayout Phase.reverse (fun _=>.done)
      (ReverseMove.cfg (some .move) none rev []) (cfg (some (.reverse .move)) none s [] rev []):=by
    refine ⟨rfl,rfl,?_⟩;funext k
    change List.map id _=ReverseMove.owners rev [] k
    simp only [List.map_id_fun,id_eq]
    cases k <;> rfl
  obtain ⟨u,hu,hp,hf⟩:=halt_to_next revLayout Phase.reverse (fun _=>.done)
    ReverseMove.machine machine (fun _=>rfl) (ReverseMove.encoded rev [] none) hrel
  have he:u=owners s [] [] rev.reverse:=by
    funext k
    cases k with
    | reversed=>
      have h:=congrFun hp ReverseMove.Bank.word
      change (u .reversed).map id=[] at h
      simpa only [List.map_id_fun,id_eq,owners] using h
    | out=>
      have h:=congrFun hp ReverseMove.Bank.out
      change (u .out).map id=rev.reverse++[] at h
      simpa only [List.map_id_fun,id_eq,List.append_nil,owners] using h
    | _=>exact hf _ (by intro k e;cases k <;> cases e)
  rw [he] at hu
  have h₂:TM2.step machine (cfg (some .done) none s [] [] rev.reverse)=
    some (output x q N I marks selected rev.reverse):=rfl
  exact (by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ticks_join (ticks_join (ticks_one h₁) hu) (ticks_one h₂))
theorem encoded (x q N:ℕ) (a row b c d selected:List Bool) (marks:List (List Bool)) (r:Register)
    (ha:a.length=x*N) (hc:c.length=q*N) (hr:row.length=N) (hm:∀ m∈marks,m.length=N) (hs:selected.length=N):
    Ticks (TM2.step machine) (scanPrice x q N marks.length+marks.length+4)
      (ready x q N (a++row++b) (c++marks.flatten++d) selected marks.length [] r)
      (output x (q+marks.length) N (a++row++b) (c++marks.flatten++d) selected
        (marks.map (RowCoverIntersect.hit selected row))) := by
  obtain ⟨v,ht⟩:=scan x q N a row b c d selected [] marks r ha hc hr hm hs
  simp only [List.append_nil] at ht
  have hf:=finish x (q+marks.length) N (a++row++b) (c++marks.flatten++d) selected
    ((marks.map (RowCoverIntersect.hit selected row)).reverse) v
  simp only [List.reverse_reverse,List.length_reverse,List.length_map] at hf
  exact (by simpa [Nat.add_assoc] using ticks_join ht hf)

end SharpSparseBases.Algorithm.Binary.RowCoverRow

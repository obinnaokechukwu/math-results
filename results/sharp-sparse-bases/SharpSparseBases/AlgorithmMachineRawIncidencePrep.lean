module
public import SharpSparseBases.AlgorithmMachineSparseExpandBounds
public import SharpSparseBases.AlgorithmMachineThinVerified
public import SharpSparseBases.AlgorithmMachineCopyWord
import Mathlib.Tactic

/-! Actual binary sparse incidence expansion, paid preserving duplicate and
ordered thinning. The original occurrence wire and the retained wire are
distinct physical owners. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.RawIncidencePrep
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_join ticks_one)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | expand (k:SparseExpand.Bank) | thin (k:ThinScan.Bank) | save | rev
deriving DecidableEq,Repr,Fintype
inductive Phase | expand (q:SparseExpand.Phase) | copy (q:CopyWord.Phase) | thin (q:ThinScan.Phase) | done
deriving DecidableEq,Repr
deriving instance Fintype for Phase
instance : Inhabited Phase:=⟨.expand .request⟩
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def expandLayout:Layout SparseExpand.Alphabet Alphabet:=⟨⟨Bank.expand,fun _ _ h=>Bank.expand.inj h⟩,fun _=>Equiv.refl Bool⟩
def thinLayout:Layout ThinScan.Alphabet Alphabet:=⟨⟨Bank.thin,fun _ _ h=>Bank.thin.inj h⟩,fun _=>Equiv.refl Bool⟩
def copySlot:CopyWord.Bank→Bank
  | .source=>.expand .output | .forwardCopy=>.thin .stream | .saved=>.save | .reverseCopy=>.rev
def copyLayout:Layout CopyWord.Alphabet Alphabet:=
  ⟨⟨copySlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩

def machine : Phase→Stmt
  | .expand q=>relocate expandLayout Phase.expand (fun _=>.copy (.read false)) (SparseExpand.machine q)
  | .copy q=>relocate copyLayout Phase.copy (fun _=>.thin .request) (CopyWord.machine q)
  | .thin q=>relocate thinLayout Phase.thin (fun _=>.done) (ThinScan.machine q)
  | .done=>.halt

def owners (e:SparseExpand.Bank→List Bool) (t:ThinScan.Bank→List Bool) : Bank→List Bool
  | .expand k=>e k | .thin k=>t k | .save | .rev=>[]
def cfg (p:Option Phase) (r:Register) (e:SparseExpand.Bank→List Bool) (t:ThinScan.Bank→List Bool):Cfg:=
  ⟨p,r,owners e t⟩
def emptyThin:ThinScan.Bank→List Bool:=ThinScan.owners [] [] [] [] [] [] [] []
def input (rs:List SparseExpand.Request):Cfg:=cfg (some (.expand .request)) none (SparseExpand.input rs).stk emptyThin
def middle (rs:List SparseExpand.Request):Cfg:=cfg (some (.copy (.read false))) none (SparseExpand.output rs).stk emptyThin
def afterCopy (rs:List SparseExpand.Request):Cfg:=cfg (some (.thin .request)) none (SparseExpand.output rs).stk
    (ThinScan.input (SparseExpand.decodeRequests rs)).stk
def output (rs:List SparseExpand.Request) (retained:List Bool):Cfg:=cfg none none (SparseExpand.output rs).stk
    (ThinScan.owners [] [] [] [] [] [] retained [])

theorem liftExact {K P:Type} [DecidableEq K] (e:Layout (fun _:K=>Bool) Alphabet) (tag:P→Phase) (finish:Register→Phase)
    (child:P→TM2.Stmt (fun _:K=>Bool) P Register) (hcode:∀q,machine (tag q)=relocate e tag finish (child q))
    {n:ℕ} {a:TM2.Cfg (fun _:K=>Bool) P Register} {r:Register} {u:K→List Bool}
    (h:Ticks (TM2.step child) n a ⟨none,r,u⟩)
    {s t:Bank→List Bool} {q:P} (hs:Related e tag finish a ⟨some (tag q),a.var,s⟩)
    (hp:project e t=u) (hf:∀ j,(∀ k,j≠e.slot k)→t j=s j):
    Ticks (TM2.step machine) n ⟨some (tag q),a.var,s⟩ ⟨some (finish r),r,t⟩ := by
  obtain ⟨v,hv,hproj,hframe⟩:=halt_to_next e tag finish child machine hcode h hs
  have he:v=t:=by
    funext j
    by_cases hslot:∃k,j=e.slot k
    · obtain ⟨k,rfl⟩:=hslot
      have hh:List.map (e.symbols k).symm (v (e.slot k))=List.map (e.symbols k).symm (t (e.slot k)):=
        (congrFun hproj k).trans (congrFun hp k).symm
      have hm:=congrArg (List.map (e.symbols k)) hh
      simpa [List.map_map,Function.comp_def] using hm
    · have hn:∀k,j≠e.slot k:=fun k hk=>hslot ⟨k,hk⟩
      exact (hframe j hn).trans (hf j hn).symm
  rw [he] at hv
  exact hv

theorem expansion (rs:List SparseExpand.Request):∃ n≤SparseExpand.clock rs,Ticks (TM2.step machine) n (input rs) (middle rs):=by
  obtain ⟨n,hn,hr⟩:=SparseExpand.encoded_expand rs
  refine ⟨n,hn,?_⟩
  apply liftExact expandLayout Phase.expand (fun _=>.copy (.read false)) SparseExpand.machine (fun _=>rfl) hr
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl
  · funext k;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | expand k=>exact False.elim (hj k rfl)
    | _=>rfl

theorem duplicate (rs:List SparseExpand.Request):
    Ticks (TM2.step machine) (3*(Recount.recountWire (SparseExpand.decodeRequests rs)).length+4) (middle rs) (afterCopy rs):=by
  have hr:=CopyWord.encoded_forward_copy (Recount.recountWire (SparseExpand.decodeRequests rs)) none
  apply liftExact copyLayout Phase.copy (fun _=>.thin .request) CopyWord.machine (fun _=>rfl) hr
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj
    cases j with
    | expand k=>rfl
    | thin k=>cases k with
      | stream=>exact False.elim (hj .forwardCopy rfl)
      | _=>rfl
    | _=>rfl

theorem thinning (rs:List SparseExpand.Request) (h:ℕ)
    (hw:∀ a∈SparseExpand.decodeRequests rs,∀ b∈a,b.length=h):
    ∃ n≤ThinScan.polynomial (Recount.recountWire (SparseExpand.decodeRequests rs)).length,
      Ticks (TM2.step machine) n (afterCopy rs) (cfg (some .done) none (SparseExpand.output rs).stk
        (ThinScan.owners [] [] [] [] [] [] (ThinScan.outputWire (SparseExpand.decodeRequests rs)) [])):=by
  obtain ⟨n,hn,hr⟩:=ThinScan.encoded_thin h (SparseExpand.decodeRequests rs) hw
  refine ⟨n,hn.trans (ThinScan.clock_polynomial _),?_⟩
  apply liftExact thinLayout Phase.thin (fun _=>.done) ThinScan.machine (fun _=>rfl) hr
  · refine ⟨rfl,rfl,?_⟩;funext k;change List.map id _=_;rw [List.map_id];rfl
  · funext k;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj;cases j with
    | thin k=>exact False.elim (hj k rfl)
    | _=>rfl

def clock (rs:List SparseExpand.Request):ℕ:=
  let L:=(Recount.recountWire (SparseExpand.decodeRequests rs)).length
  SparseExpand.clock rs+(3*L+4)+ThinScan.polynomial L+1
theorem encoded_prepare (rs:List SparseExpand.Request) (h:ℕ)
    (hw:∀ a∈SparseExpand.decodeRequests rs,∀ b∈a,b.length=h):
    ∃ n≤clock rs,Ticks (TM2.step machine) n (input rs) (output rs (ThinScan.outputWire (SparseExpand.decodeRequests rs))):=by
  obtain ⟨n,hn,h1⟩:=expansion rs
  obtain ⟨t,ht,h3⟩:=thinning rs h hw
  have h2:=duplicate rs
  have h4:Ticks (TM2.step machine) 1 (cfg (some .done) none (SparseExpand.output rs).stk (ThinScan.owners [] [] [] [] [] [] (ThinScan.outputWire (SparseExpand.decodeRequests rs)) [])) (output rs (ThinScan.outputWire (SparseExpand.decodeRequests rs))):=ticks_one rfl
  refine ⟨n+(3*(Recount.recountWire (SparseExpand.decodeRequests rs)).length+4)+t+1,?_,?_⟩
  · dsimp [clock];omega
  · exact ticks_join (ticks_join (ticks_join h1 h2) h3) h4

theorem stack_calls (q:Phase):stackCalls (machine q)≤3:=by
  cases q with
  | expand q=>rw [machine,relocate_calls];exact SparseExpand.stack_calls q
  | copy q=>rw [machine,relocate_calls];exact CopyWord.stack_calls q
  | thin q=>rw [machine,relocate_calls];exact ThinScan.stack_calls q
  | done=>decide


theorem polynomial_mono {x y:ℕ} (h:x≤y):ThinScan.polynomial x≤ThinScan.polynomial y:=by
  unfold ThinScan.polynomial ThinScan.candidateLimit
  gcongr

def polynomial (S K:ℕ):ℕ:=
  let L:=S*(K+2)
  SparseExpand.polynomial S K+(3*L+4)+ThinScan.polynomial L+1

theorem clock_bound (rs:List SparseExpand.Request) (K:ℕ)
    (h:∀ r∈rs,∀ c∈r,∀ w∈c,value w≤K):
    clock rs≤polynomial (SparseRepresentatives.inputWire rs).length K:=by
  have h1:=SparseExpand.clock_bound rs K h
  have h2:=SparseExpand.outputSize_bound rs K h
  have h3:=polynomial_mono h2
  dsimp [clock,polynomial]
  omega

theorem input_bound (rs:List SparseExpand.Request):Bounded (input rs).stk (SparseRepresentatives.inputWire rs).length:=by
  intro k
  cases k with
  | expand k=>exact SparseExpand.input_bound rs k
  | thin k=>cases k with
    | pair k=>cases k <;> simp [input,cfg,owners,emptyThin,ThinScan.owners,ThinPair.owners]
    | _=>simp [input,cfg,owners,emptyThin,ThinScan.owners]
  | _=>simp [input,cfg,owners]
private theorem stmt_support (q:Stmt):TM2.SupportsStmt Finset.univ q:=by
  induction q with
  | push _ _ _ ih | peek _ _ _ ih | pop _ _ _ ih | load _ _ ih=>exact ih
  | branch _ _ _ ih ih'=>exact ⟨ih,ih'⟩
  | goto _=>exact fun _=>Finset.mem_univ _
  | halt=>trivial
theorem finite_support:∃ S,TM1.Supports (tr machine) S:=by
  have h:TM2.Supports machine Finset.univ:=⟨Finset.mem_univ _,fun _ _=>stmt_support _⟩
  exact ⟨_,tr_supports machine h⟩

def ordinaryClock (S K:ℕ):ℕ:=let n:=polynomial S K;n*(1+3*(2*(S+3*n)+3))
theorem encoded_prepare_one_tape (rs:List SparseExpand.Request) (h K:ℕ)
    (hw:∀ a∈SparseExpand.decodeRequests rs,∀ b∈a,b.length=h)
    (hf:∀ r∈rs,∀ c∈r,∀ w∈c,value w≤K):
    ∃ z:TapeCfg Alphabet Phase Register,∃ t≤ordinaryClock (SparseRepresentatives.inputWire rs).length K,
      TrCfg (output rs (ThinScan.outputWire (SparseExpand.decodeRequests rs))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (SparseRepresentatives.inputWire rs).length (input rs)) z:=by
  obtain ⟨n,hn,hT⟩:=encoded_prepare rs h hw
  have hb:=input_bound rs
  obtain ⟨z,t,ht,hr,hs⟩:=translate_run machine hT (packedTape_related _ _ hb) _ 3 hb stack_calls
  have hN:=hn.trans (clock_bound rs K hf)
  exact ⟨z,t,ht.trans (by unfold ordinaryClock;exact Nat.mul_le_mul hN (by omega)),hr,hs⟩


section Source
variable {d R N C:ℕ} {Z:Fin d→Type} [∀i,DecidableEq (Z i)]
theorem encoded_source (w:ℕ) (order:List (Recount.Label R N Z)) (ho:∀q,q∈order)
    (inc:Fin C→List (ThinScan.GCell (R:=R) (N:=N) (Z:=Z)))
    (hfit:∀ r∈Recount.sourceRequests order inc,∀ c∈r,∀ i∈c,i<2^w)
    (hsmall:N≤C^(2*(d+2)))
    (hrank:∀ r∈Recount.sourceRequests order inc,∀ c∈r,∀ i∈c,i≤(d+2)*N):
    let raw:=SparseExpand.encodeBinary w (Recount.sourceRequests order inc)
    ∃ z:TapeCfg Alphabet Phase Register,
      ∃ t≤ordinaryClock (SparseRepresentatives.inputWire raw).length ((d+2)*C^(2*(d+2))),
      TrCfg (output raw (Recount.recountWire (Recount.sourceRequests order (ThinScan.sourceRetained inc)))) z ∧
      Ticks (TM1.step (tr machine)) t (packedTape (SparseRepresentatives.inputWire raw).length (input raw)) z:=by
  intro raw
  have he:SparseExpand.decodeRequests raw=Recount.sourceRequests order inc:=SparseExpand.decodeBinary w _ hfit
  have hw:∀ a∈SparseExpand.decodeRequests raw,∀ b∈a,b.length=d+2:=by
    rw [he];exact ThinScan.sourceRequests_width order inc
  have hf:∀ r∈raw,∀ c∈r,∀ b∈c,value b≤(d+2)*C^(2*(d+2)):=by
    intro r hr c hc b hb
    obtain ⟨r',hr',rfl⟩:=List.mem_map.mp hr
    obtain ⟨c',hc',rfl⟩:=List.mem_map.mp hc
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hb
    rw [value_bits (hfit r' hr' c' hc' i hi)]
    exact (hrank r' hr' c' hc' i hi).trans (Nat.mul_le_mul_left (d+2) hsmall)
  obtain ⟨z,t,ht,hrel,hT⟩:=encoded_prepare_one_tape raw (d+2) _ hw hf
  rw [he,ThinScan.outputWire_source order ho inc] at hrel
  exact ⟨z,t,ht,hrel,hT⟩
end Source
end SharpSparseBases.Algorithm.Binary.RawIncidencePrep

module
public import SharpSparseBases.AlgorithmMachineSparseRepresentatives
public import SharpSparseBases.AlgorithmMachineFixedPower
public import SharpSparseBases.AlgorithmMachineWordCompare
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! Size-only branch from actual raw padded binary sizes and a binary sparse
occurrence list. The large N path physically computes m^(2h), branches on
N>m^(2h), and emits sparse representatives without expanding an alphabet.
The other path leaves the original sparse list for explicit expansion. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.SparseFallback
open Turing StackLinker Turing.TM2to1
open ConditionalTM2 (Ticks ticks_one ticks_join)
open CountedStackCompiler
open CountedTapeShuttle (TapeCfg)

inductive Bank | power (k:FixedPower.Bank) | N | save (side:Bool) | reps (k:SparseRepresentatives.Bank)
deriving DecidableEq,Repr,Fintype
inductive Phase | power (q:FixedPower.Phase) | compare (q:WordCompare.Phase) |
  branch | reps (q:SparseRepresentatives.Phase) | done (large:Bool)
deriving DecidableEq,Repr
abbrev Alphabet (_:Bank):Type:=Bool
abbrev Register:=Option Bool
abbrev Cfg:=TM2.Cfg Alphabet Phase Register
abbrev Stmt:=TM2.Stmt Alphabet Phase Register

def powerLayout:Layout FixedPower.Alphabet Alphabet:=⟨⟨Bank.power,fun _ _ h=>Bank.power.inj h⟩,fun _=>Equiv.refl Bool⟩
def cmpSlot:WordCompare.Bank→Bank
  | .left=>.power FixedPower.result | .right=>.N
  | .saveLeft=>.save false | .saveRight=>.save true
def cmpLayout:Layout WordCompare.Alphabet Alphabet:=
  ⟨⟨cmpSlot,by intro a b h;cases a <;> cases b <;> first | rfl | cases h⟩,fun _=>Equiv.refl Bool⟩
def repsLayout:Layout SparseRepresentatives.Alphabet Alphabet:=⟨⟨Bank.reps,fun _ _ h=>Bank.reps.inj h⟩,fun _=>Equiv.refl Bool⟩
def go (p:Phase):Stmt:=.goto fun _=>p
def machine : Phase→Stmt
  | .power q=>relocate powerLayout Phase.power (fun _=>.compare (.left false)) (FixedPower.machine q)
  | .compare q=>relocate cmpLayout Phase.compare (fun _=>.branch) (WordCompare.machine q)
  | .branch=>.branch (·=some true) (go (.done false)) (.load (fun _=>none) (go (.reps .request)))
  | .reps q=>relocate repsLayout Phase.reps (fun _=>.done true) (SparseRepresentatives.machine q)
  | .done large=>.load (fun _=>some large) .halt

def owners (p:FixedPower.Bank→List Bool) (N:List Bool) (r:SparseRepresentatives.Bank→List Bool):Bank→List Bool
  | .power k=>p k | .N=>N | .save _=>[] | .reps k=>r k

def cfg (q:Option Phase) (reg:Register) (p:FixedPower.Bank→List Bool) (N:List Bool)
    (r:SparseRepresentatives.Bank→List Bool):Cfg :=⟨q,reg,owners p N r⟩

theorem stack_calls (q:Phase):stackCalls (machine q)≤2:=by
  cases q with
  | power q=>rw [machine,relocate_calls];exact FixedPower.stack_calls q
  | compare q=>rw [machine,relocate_calls];exact WordCompare.stack_calls q
  | reps q=>rw [machine,relocate_calls];exact SparseRepresentatives.stack_calls q
  | branch=>decide
  | done b=>cases b <;> decide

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

def input (w h N m:ℕ) (rs:List SparseRepresentatives.Request):Cfg:=
  cfg (some (.power .initial)) none (FixedPower.input w 1 m (2*h)).stk (bits w N) (SparseRepresentatives.input rs).stk

theorem powerRun (w h N m:ℕ) (hw:0<w) (hm:0<m) (hmb:m<2^w) (hfit:m^(2*h)<2^w)
    (rs:List SparseRepresentatives.Request):
    ∃ t≤FixedPower.clock w (2*h),Ticks (TM2.step machine) t (input w h N m rs)
      (cfg (some (.compare (.left false))) none (FixedPower.output w (m^(2*h)) m).stk (bits w N) (SparseRepresentatives.input rs).stk):=by
  have h1:1<2^w:=by exact one_lt_pow₀ (by decide : 1<(2:ℕ)) (by omega)
  obtain ⟨t,ht,h⟩:=FixedPower.encoded_power w 1 m (2*h) h1 hmb hm (by simpa using hfit)
  simp only [one_mul] at h
  refine ⟨t,ht,?_⟩
  apply liftExact powerLayout Phase.power (fun _=>.compare (.left false)) FixedPower.machine (fun _=>rfl) h
  · exact ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];rfl⟩
  · funext k;change List.map id _=_;rw [List.map_id];rfl
  · intro j hj
    cases j with
    | power k=>exact (hj k rfl).elim
    | _=>rfl

theorem compareRun (w h N m:ℕ) (hN:N<2^w) (hp:m^(2*h)<2^w) (rs:List SparseRepresentatives.Request):
    Ticks (TM2.step machine) (4*w+4)
      (cfg (some (.compare (.left false))) none (FixedPower.output w (m^(2*h)) m).stk (bits w N) (SparseRepresentatives.input rs).stk)
      (cfg (some .branch) (some (decide (N≤m^(2*h)))) (FixedPower.output w (m^(2*h)) m).stk (bits w N) (SparseRepresentatives.input rs).stk):=by
  have h:=WordCompare.encoded_compare w (m^(2*h)) N hp hN
  apply liftExact cmpLayout Phase.compare (fun _=>.branch) WordCompare.machine (fun _=>rfl) h
  · refine ⟨rfl,rfl,?_⟩
    funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · funext k;change List.map id _=_;rw [List.map_id];cases k <;> rfl
  · intro j hj;rfl

def final (large:Bool) (w h N m:ℕ) (rs:List SparseRepresentatives.Request):Cfg:=
  cfg none (some large) (FixedPower.output w (m^(2*h)) m).stk (bits w N)
    (if large then (SparseRepresentatives.output rs).stk else (SparseRepresentatives.input rs).stk)

theorem bigRun (w h N m:ℕ) (H:m^(2*h)<N) (rs:List SparseRepresentatives.Request):
    ∃ n≤2*(SparseRepresentatives.inputWire rs).length+4,Ticks (TM2.step machine) n
      (cfg (some .branch) (some (decide (N≤m^(2*h)))) (FixedPower.output w (m^(2*h)) m).stk (bits w N) (SparseRepresentatives.input rs).stk)
      (final true w h N m rs):=by
  let p:=(FixedPower.output w (m^(2*h)) m).stk
  let r:=(SparseRepresentatives.input rs).stk
  let z:=(SparseRepresentatives.output rs).stk
  have hd:decide (N≤m^(2*h))=false:=decide_eq_false_iff_not.mpr (not_le_of_gt H)
  have h1:TM2.step machine (cfg (some .branch) (some (decide (N≤m^(2*h)))) p (bits w N) r)=
    some (cfg (some (.reps .request)) none p (bits w N) r):=by rw [hd];rfl
  obtain ⟨t,ht,hT⟩:=SparseRepresentatives.encoded_reps rs
  have h2:Ticks (TM2.step machine) t (cfg (some (.reps .request)) none p (bits w N) r)
      (cfg (some (.done true)) none p (bits w N) z):=by
    apply liftExact repsLayout Phase.reps (fun _=>.done true) SparseRepresentatives.machine (fun _=>rfl) hT
    · exact ⟨rfl,rfl,by funext k;change List.map id _=_;rw [List.map_id];rfl⟩
    · funext k;change List.map id _=_;rw [List.map_id];rfl
    · intro j hj;cases j with | reps k=>exact (hj k rfl).elim | _=>rfl
  have h3:TM2.step machine (cfg (some (.done true)) none p (bits w N) z)=some (final true w h N m rs):=rfl
  exact ⟨1+t+1,by omega,ticks_join (ticks_join (ticks_one h1) h2) (ticks_one h3)⟩

theorem smallRun (w h N m:ℕ) (H:N≤m^(2*h)) (rs:List SparseRepresentatives.Request):
    Ticks (TM2.step machine) 2
      (cfg (some .branch) (some (decide (N≤m^(2*h)))) (FixedPower.output w (m^(2*h)) m).stk (bits w N) (SparseRepresentatives.input rs).stk)
      (final false w h N m rs):=by
  rw [decide_eq_true H]
  exact Ticks.cons rfl (ticks_one rfl)

def clock (w h:ℕ) (rs:List SparseRepresentatives.Request):ℕ:=
  FixedPower.clock w (2*h)+(4*w+4)+2*(SparseRepresentatives.inputWire rs).length+4

theorem encoded_branch (w h N m:ℕ) (hw:0<w) (hN:N<2^w) (hm:0<m) (hmb:m<2^w) (hfit:m^(2*h)<2^w)
    (rs:List SparseRepresentatives.Request):
    ∃ t≤clock w h rs,Ticks (TM2.step machine) t (input w h N m rs)
      (final (decide (m^(2*h)<N)) w h N m rs):=by
  obtain ⟨a,ha,h1⟩:=powerRun w h N m hw hm hmb hfit rs
  have h2:=compareRun w h N m hN hfit rs
  by_cases H:m^(2*h)<N
  · obtain ⟨b,hb,h3⟩:=bigRun w h N m H rs
    exact ⟨a+(4*w+4)+b,by unfold clock;omega,by simpa [H] using ticks_join (ticks_join h1 h2) h3⟩
  · exact ⟨a+(4*w+4)+2,by unfold clock;omega,by simpa [H] using ticks_join (ticks_join h1 h2) (smallRun w h N m (le_of_not_gt H) rs)⟩

def width (h N m:ℕ):ℕ:=max (Nat.log 2 N+1) (2*h*(Nat.log 2 m+1)+1)

theorem width_fit (h N m:ℕ) (hh:0<h):
    0<width h N m ∧ N<2^(width h N m) ∧ m<2^(width h N m) ∧ m^(2*h)<2^(width h N m):=by
  have hN:=Nat.lt_pow_succ_log_self (b:=2) (by decide) N
  have hm:=Nat.lt_pow_succ_log_self (b:=2) (by decide) m
  have he:Nat.log 2 m+1≤2*h*(Nat.log 2 m+1)+1:=by
    have hh':1≤2*h:=by omega
    have hp:=Nat.mul_le_mul_right (Nat.log 2 m+1) hh'
    omega
  refine ⟨by unfold width;omega,hN.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _)),
    hm.trans_le (Nat.pow_le_pow_right (by decide) (he.trans (le_max_right _ _))),?_⟩
  have hpow:=Nat.pow_le_pow_left hm.le (2*h)
  rw [←pow_mul] at hpow
  change m^(2*h)≤2^((Nat.log 2 m+1)*(2*h)) at hpow
  rw [Nat.mul_comm (Nat.log 2 m+1) (2*h)] at hpow
  have hnext:(2:ℕ)^(2*h*(Nat.log 2 m+1))<2^(2*h*(Nat.log 2 m+1)+1):=by
    rw [pow_succ]
    have hp:0<(2:ℕ)^(2*h*(Nat.log 2 m+1)):=by positivity
    omega
  exact (hpow.trans_lt hnext).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

theorem encoded_size_only (h N:ℕ) (hh:0<h) (rs:List SparseRepresentatives.Request) (hm:0<rs.length):
    ∃ t≤clock (width h N rs.length) h rs,Ticks (TM2.step machine) t
      (input (width h N rs.length) h N rs.length rs)
      (final (decide (rs.length^(2*h)<N)) (width h N rs.length) h N rs.length rs):=by
  obtain ⟨hw,hN,hmb,hfit⟩:=width_fit h N rs.length hh
  exact encoded_branch _ h N rs.length hw hN hm hmb hfit rs

end SharpSparseBases.Algorithm.Binary.SparseFallback

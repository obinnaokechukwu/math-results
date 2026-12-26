module
public import SharpSparseBases.AlgorithmMachineGridScoreOnlineRaw
public import SharpSparseBases.AlgorithmMachineGridRawWidth
import Mathlib.Tactic

@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.GridOnline
open GridJobs

def State.Budget (s:State) (M k:ℕ):Prop:=s.den≤M^k ∧ s.pos≤k*M^k ∧ s.neg≤k*M^k

theorem zero_budget (M:ℕ):zero.Budget M 0:=by simp [State.Budget,zero]

theorem step_budget (s:State) (q:Atom) (M k:ℕ) (hs:s.Budget M k) (hn:q.num≤M) (hd:q.den≤M):
    (step s q).Budget M (k+1):=by
  have hden:=Nat.mul_le_mul hs.1 hd
  have hpos:=Nat.mul_le_mul hs.2.1 hd
  have hneg:=Nat.mul_le_mul hs.2.2 hd
  have hnum:=Nat.mul_le_mul hs.1 hn
  constructor
  · simpa [step,pow_succ] using hden
  · constructor <;> cases hq:q.positive <;> simp [step,hq,pow_succ,Nat.add_mul,Nat.mul_assoc] at *
    all_goals omega

theorem fold_budget (s:State) (ts:List Atom) (M k:ℕ) (hs:s.Budget M k)
    (ht:∀q∈ts,q.num≤M ∧ q.den≤M):
    (ts.foldl step s).Budget M (k+ts.length):=by
  induction ts generalizing s k with
  | nil=>simpa using hs
  | cons q qs ih=>
    have hq:=ht q (by simp)
    have H:=ih (step s q) (k+1) (step_budget s q M k hs hq.1 hq.2)
      (fun x hx=>ht x (by simp [hx]))
    simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using H

theorem state_budget_fit (s:State) (J L k:ℕ) (hk:k≤J) (hs:s.Budget (2^L) k):
    let w:=scoreWidth J L
    s.den<2^w ∧ s.pos<2^w ∧ s.neg<2^w:=by
  dsimp only
  have hpow:(2^L)^k≤2^(L*J):=by rw [←pow_mul];exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L hk)
  have hbase:2^(L*J)<2^(scoreWidth J L):=Nat.pow_lt_pow_right (by decide) (by
    unfold scoreWidth;rw [Nat.add_mul,Nat.mul_comm L J];omega)
  have hkexp:k≤2^J:=hk.trans (Nat.le_of_lt Nat.lt_two_pow_self)
  have hmass:k*(2^L)^k<2^(scoreWidth J L):=by
    calc
      _≤2^J*2^(L*J):=Nat.mul_le_mul hkexp hpow
      _=2^(J+L*J):=by rw [pow_add]
      _<_:=Nat.pow_lt_pow_right (by decide) (by unfold scoreWidth;rw [Nat.add_mul,Nat.mul_comm L J];omega)
  exact ⟨(hs.1.trans hpow).trans_lt hbase,hs.2.1.trans_lt hmass,hs.2.2.trans_lt hmass⟩

theorem step_words_fit (s:State) (q:Atom) (J L k:ℕ) (hk:k+1≤J)
    (hs:s.Budget (2^L) k) (hn:q.num≤2^L) (hd:q.den≤2^L):
    let w:=scoreWidth J L
    s.den<2^w ∧ s.pos<2^w ∧ s.neg<2^w ∧ q.num<2^w ∧ q.den<2^w ∧
    s.den*q.num<2^w ∧ (step s q).den<2^w ∧ (step s q).pos<2^w ∧ (step s q).neg<2^w:=by
  dsimp only
  obtain ⟨hsD,hsP,hsN⟩:=state_budget_fit s J L k (by omega) hs
  obtain ⟨htD,htP,htN⟩:=state_budget_fit (step s q) J L (k+1) hk (step_budget s q (2^L) k hs hn hd)
  have hp:2^L<2^(scoreWidth J L):=Nat.pow_lt_pow_right (by decide) (by
    unfold scoreWidth
    have h:=Nat.le_mul_of_pos_left L (by omega:0<J+1)
    omega)
  have hterm:s.den*q.num<2^(scoreWidth J L):=by
    calc
      _≤(2^L)^k*2^L:=Nat.mul_le_mul hs.1 hn
      _=(2^L)^(k+1):=by rw [pow_succ]
      _=2^(L*(k+1)):=by rw [pow_mul]
      _≤2^(L*J):=Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left L hk)
      _<_:=Nat.pow_lt_pow_right (by decide) (by unfold scoreWidth;rw [Nat.add_mul,Nat.mul_comm L J];omega)
  exact ⟨hsD,hsP,hsN,hn.trans_lt hp,hd.trans_lt hp,hterm,htD,htP,htN⟩

universe u
variable {d a:ℕ} {b:Fin d→ℕ} {Z:Fin d→Type u} {X Y:Type u}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)]

omit [Fintype X] [Fintype Y] [DecidableEq Y] [∀i,Fintype (Z i)] [∀i,DecidableEq (Z i)] [∀i,Nonempty (Z i)] in
theorem rawCoefficient_bound (B RT c:ℕ) (hB:B≤2^c) (hRT:RT≤2^c) (q:Job X Y b a):
    (rawCoefficient B RT q).num≤2^c ∧ (rawCoefficient B RT q).den≤2^c:=by
  have hp:1≤2^c:=Nat.one_le_pow _ _ (by decide)
  cases q with
  | inl q=>simpa [rawCoefficient] using hp
  | inr q=>
    cases q with
    | inl q=>simpa [rawCoefficient] using hp
    | inr q=>
      change (if q.1=q.2.1 ∨ B=0 then (⟨true,0,1⟩:Atom) else ⟨false,RT,B⟩).num≤2^c ∧
        (if q.1=q.2.1 ∨ B=0 then (⟨true,0,1⟩:Atom) else ⟨false,RT,B⟩).den≤2^c
      split <;> simp_all

omit [Fintype X] [Fintype Y] [∀i,Fintype (Z i)] [∀i,Nonempty (Z i)] in
theorem rawAtom_bound (F:Finset (GridCell X Y Z)) (S:GridSupports Z b) (base:SupportAssignment S)
    (B RT p c:ℕ) (hB:B≤2^c) (hRT:RT≤2^c) (hs:∀s,(S s).card≤2^p) (q:Job X Y b a):
    (rawAtom F S base B RT q).num≤2^(p*(2*(a+1)*d)+c) ∧
      (rawAtom F S base B RT q).den≤2^(p*(2*(a+1)*d)+c):=by
  obtain ⟨hc₁,hc₂⟩:=rawCoefficient_bound B RT c hB hRT q
  have hD:=den_bound S q (2^p) (by positivity) hs
  rw [←pow_mul] at hD
  unfold rawAtom
  rw [pow_add]
  exact ⟨Nat.mul_le_mul ((num_le_den F S base q).trans hD) hc₁,Nat.mul_le_mul hD hc₂⟩

end SharpSparseBases.Algorithm.Binary.GridOnline

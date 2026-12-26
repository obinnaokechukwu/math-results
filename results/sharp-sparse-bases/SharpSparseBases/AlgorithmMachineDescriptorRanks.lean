module
public import SharpSparseBases.AlgorithmMachineUnaryTupleLoop
import Mathlib.Tactic

/-! Canonical descriptor rank: J row hit, J penalty x,i,j,a,d
and K mark,row,row. The physically enumerated coordinates use the
same least-significant-first order as the nested literal source loops. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.DescriptorRanks
open LocalOdometer

def penaltyRad (R B N:ℕ):Fin 5→ℕ:=![N,N,B,B,R]
def pairedRad (R C:ℕ):Fin 3→ℕ:=![R,R,C]
def hitRad (R:ℕ):Fin 1→ℕ:=![R]
def penaltyDigits {R B N:ℕ} (x:Fin R) (i j:Fin B) (a d:Fin N):∀ q:Fin 5,Fin (penaltyRad R B N q):=
  Fin.cases d (Fin.cases a (Fin.cases j (Fin.cases i (Fin.cases x (fun z=>False.elim (Nat.not_lt_zero _ z.isLt))))))
def pairedDigits {R C:ℕ} (c:Fin C) (x y:Fin R):∀ q:Fin 3,Fin (pairedRad R C q):=
  Fin.cases y (Fin.cases x (Fin.cases c (fun z=>False.elim (Nat.not_lt_zero _ z.isLt))))
def hitDigits {R:ℕ} (x:Fin R):∀ q:Fin 1,Fin (hitRad R q):=
  Fin.cases x (fun z=>False.elim (Nat.not_lt_zero _ z.isLt))
def penaltyIndex {R B N:ℕ} (x:Fin R) (i j:Fin B) (a d:Fin N):ℕ:=
  d.val+N*(a.val+N*(j.val+B*(i.val+B*x.val)))
def pairedIndex {R C:ℕ} (c:Fin C) (x y:Fin R):ℕ:=
  y.val+R*(x.val+R*c.val)

theorem hit_rank {R:ℕ} (x:Fin R):
    rank (digitState (hitRad R) (hitDigits x))=x.val:=by
  unfold rank
  simp only [show 0<1 by decide,dite_true]
  rw [rankFrom]
  simp [digitState,hitDigits,hitRad]
  rfl
theorem paired_rank {R C:ℕ} (c:Fin C) (x y:Fin R):
    rank (digitState (pairedRad R C) (pairedDigits c x y))=pairedIndex c x y:=by
  unfold rank
  simp only [show 0<3 by decide,dite_true]
  rw [rankFrom]
  simp only [show (0:ℕ)+1<3 by decide,dite_true]
  rw [rankFrom]
  simp only [show (1:ℕ)+1<3 by decide,dite_true]
  rw [rankFrom]
  simp only [digitState,pairedRad,pairedIndex,radix,List.length_replicate]
  change y.val+(y.val+(R-y.val-1)+1)*(x.val+(x.val+(R-x.val-1)+1)*c.val)=_
  have hx:=x.isLt
  have hy:=y.isLt
  have h₁:y.val+(R-y.val-1)+1=R:=by omega
  have h₂:x.val+(R-x.val-1)+1=R:=by omega
  rw [h₁,h₂]
theorem penalty_rank {R B N:ℕ} (x:Fin R) (i j:Fin B) (a d:Fin N):
    rank (digitState (penaltyRad R B N) (penaltyDigits x i j a d))=penaltyIndex x i j a d:=by
  unfold rank
  simp only [show 0<5 by decide,dite_true]
  rw [rankFrom]
  simp only [show (0:ℕ)+1<5 by decide,dite_true]
  rw [rankFrom]
  simp only [show (1:ℕ)+1<5 by decide,dite_true]
  rw [rankFrom]
  simp only [show (2:ℕ)+1<5 by decide,dite_true]
  rw [rankFrom]
  simp only [show (3:ℕ)+1<5 by decide,dite_true]
  rw [rankFrom]
  simp only [digitState,penaltyRad,penaltyIndex,radix,List.length_replicate]
  change d.val+(d.val+(N-d.val-1)+1)*(a.val+(a.val+(N-a.val-1)+1)*(j.val+(j.val+(B-j.val-1)+1)*(i.val+(i.val+(B-i.val-1)+1)*x.val)))=_
  have ha:=a.isLt
  have hd:=d.isLt
  have hi:=i.isLt
  have hj:=j.isLt
  have h₁:d.val+(N-d.val-1)+1=N:=by omega
  have h₂:a.val+(N-a.val-1)+1=N:=by omega
  have h₃:j.val+(B-j.val-1)+1=B:=by omega
  have h₄:i.val+(B-i.val-1)+1=B:=by omega
  rw [h₁,h₂,h₃,h₄]

theorem digit_at_rank {K:ℕ} (r:Fin K→ℕ) (hr:∀j,0<r j) (x:∀j,Fin (r j)):
    let n:=rank (digitState r x)
    n<capacity (initialState r) ∧
      ∀j,(iterate (initialState r) n).1 j=List.replicate (x j).val false:=by
  intro n
  let t:=digitState r x
  have hcap:capacity t=capacity (initialState r):=capacity_congr _ _ (fun j=>by
    rw [digitState_radix,initial_radix r hr])
  have h:n<capacity (initialState r):=by rw [←hcap];exact rank_lt_capacity t
  refine ⟨h,?_⟩
  intro j
  have he:=rank_digits (iterate (initialState r) n) t (fun k=>by
    rw [iterate_radix,initial_radix r hr,digitState_radix]) (iterate_rank r n h) j
  have hc:Canonical (iterate (initialState r) n):=LocalOdometer.iterate_canonical r n
  rw [(hc j).1,he]
  simp [t,digitState]

theorem penalty_digits_at {R B N:ℕ} (x:Fin R) (i j:Fin B) (a d:Fin N):
    let n:=penaltyIndex x i j a d
    let r:=penaltyRad R B N
    n<capacity (initialState r) ∧
      ∀ q,(iterate (initialState r) n).1 q=List.replicate (penaltyDigits x i j a d q).val false :=by
  intro n r
  have hr:∀q,0<r q:=by
    intro q
    have hR:=x.isLt;have hB:=i.isLt;have hN:=a.isLt
    fin_cases q <;> simp [r,penaltyRad] <;> omega
  have h:=digit_at_rank r hr (penaltyDigits x i j a d)
  dsimp only at h
  rw [penalty_rank] at h
  exact h

theorem paired_digits_at {R C:ℕ} (c:Fin C) (x y:Fin R):
    let n:=pairedIndex c x y
    let r:=pairedRad R C
    n<capacity (initialState r) ∧
      ∀ q,(iterate (initialState r) n).1 q=List.replicate (pairedDigits c x y q).val false :=by
  intro n r
  have hr:∀q,0<r q:=by
    intro q
    have hR:=x.isLt;have hC:=c.isLt
    fin_cases q <;> simp [r,pairedRad] <;> omega
  have h:=digit_at_rank r hr (pairedDigits c x y)
  dsimp only at h
  rw [paired_rank] at h
  exact h


theorem penalty_capacity (R B N:ℕ) (hR:0<R) (hB:0<B) (hN:0<N):
    capacity (initialState (penaltyRad R B N))=R*B*B*N*N:=by
  rw [initial_capacity _ (by intro q;fin_cases q <;> simp [penaltyRad,hR,hB,hN])]
  simp [List.ofFn_succ,penaltyRad]
  ring
theorem paired_capacity (R C:ℕ) (hR:0<R) (hC:0<C):
    capacity (initialState (pairedRad R C))=C*R*R:=by
  rw [initial_capacity _ (by intro q;fin_cases q <;> simp [pairedRad,hR,hC])]
  simp [List.ofFn_succ,pairedRad]
  ring
theorem hit_capacity (R:ℕ) (hR:0<R):
    capacity (initialState (hitRad R))=R:=by
  rw [initial_capacity _ (by intro q;fin_cases q;simp [hitRad,hR])]
  simp [List.ofFn_succ,hitRad]

theorem hit_digits_at {R:ℕ} (x:Fin R):
    let r:=hitRad R
    x.val<capacity (initialState r) ∧
      ∀ q,(iterate (initialState r) x.val).1 q=List.replicate (hitDigits x q).val false :=by
  intro r
  have hr:∀q,0<r q:=by intro q;have hx:=x.isLt;fin_cases q; simp [r,hitRad]; omega
  have h:=digit_at_rank r hr (hitDigits x)
  dsimp only at h
  rw [hit_rank] at h
  exact h

theorem penalty_payload {R B N:ℕ} (x:Fin R) (i j:Fin B) (a d:Fin N):
    UnaryTupleEmit.payload (iterate (initialState (penaltyRad R B N)) (penaltyIndex x i j a d)).1=
      [x.val,i.val,j.val,a.val,d.val].flatMap (fun n=>UnaryTupleEmit.field (List.replicate n false)):=by
  have h:=(penalty_digits_at x i j a d).2
  unfold UnaryTupleEmit.payload
  have he:(iterate (initialState (penaltyRad R B N)) (penaltyIndex x i j a d)).1=
    fun q=>List.replicate (penaltyDigits x i j a d q).val false:=funext h
  rw [he]
  rw [show (List.ofFn fun q=>UnaryTupleEmit.field (List.replicate (penaltyDigits x i j a d q).val false))=
    [UnaryTupleEmit.field (List.replicate d.val false),UnaryTupleEmit.field (List.replicate a.val false),
     UnaryTupleEmit.field (List.replicate j.val false),UnaryTupleEmit.field (List.replicate i.val false),
     UnaryTupleEmit.field (List.replicate x.val false)] by rfl]
  simp

theorem paired_payload {R C:ℕ} (c:Fin C) (x y:Fin R):
    UnaryTupleEmit.payload (iterate (initialState (pairedRad R C)) (pairedIndex c x y)).1=
      [c.val,x.val,y.val].flatMap (fun n=>UnaryTupleEmit.field (List.replicate n false)):=by
  have h:=(paired_digits_at c x y).2
  unfold UnaryTupleEmit.payload
  have he:(iterate (initialState (pairedRad R C)) (pairedIndex c x y)).1=
    fun q=>List.replicate (pairedDigits c x y q).val false:=funext h
  rw [he]
  rw [show (List.ofFn fun q=>UnaryTupleEmit.field (List.replicate (pairedDigits c x y q).val false))=
    [UnaryTupleEmit.field (List.replicate y.val false),UnaryTupleEmit.field (List.replicate x.val false),
     UnaryTupleEmit.field (List.replicate c.val false)] by rfl]
  simp
end SharpSparseBases.Algorithm.Binary.DescriptorRanks

module
public import SharpSparseBases.AlgorithmMachineTwoTableLoop
public import SharpSparseBases.AlgorithmMachineTwoCountJobs

/-! Source interpretation of the actual h2 table loop. The three unary
odometer coordinates are row x, row y (dummy for first moments), and
target c. All static metadata is a single retained template per branch,
not a per-row or per-pair input stream. -/
@[expose] public section
namespace SharpSparseBases.Algorithm.Binary.TwoTableLoopSource
open Turing
open ConditionalTM2 (Ticks)
open LocalOdometer (State iterate initialState capacity)
open TwoTableJob TwoFrameRearm TwoCountJobs
variable {N R r p:ℕ} {Z:Fin 0→Type}
def rad (pair:Bool) (R r:ℕ):Fin 3→ℕ := ![R,if pair then R else 1,r]
theorem rad_pos (pair:Bool) (hR:0<R) (hr:0<r):∀ i,0<rad pair R r i:=by
  intro i;fin_cases i <;> cases pair <;> simp [rad,hR,hr]
def state (pair:Bool) (R r n:ℕ):State 3:=iterate (initialState (rad pair R r)) n
theorem rank_fit (pair:Bool) (hR:0<R) (hr:0<r) (n:ℕ) (i:Fin 3):
    ((state pair R r n).1 i).length<rad pair R r i:=by
  have h:=LocalOdometer.iterate_radix (initialState (rad pair R r)) n i
  rw [LocalOdometer.initial_radix _ (rad_pos pair hR hr)] at h
  change ((state pair R r n).1 i).length+((state pair R r n).2 i).length+1=rad pair R r i at h
  omega
def xRank (pair:Bool) (hR:0<R) (hr:0<r) (n:ℕ):Fin R:=
  ⟨((state pair R r n).1 (if pair then 1 else 0)).length,by
    cases pair
    · simpa [rad] using rank_fit false hR hr n 0
    · simpa [rad] using rank_fit true hR hr n 1⟩
def yRank (pair:Bool) (hR:0<R) (hr:0<r) (n:ℕ):Fin R:=
  ⟨((state pair R r n).1 (if pair then 0 else 1)).length,by
    cases pair
    · have h:=rank_fit false hR hr n 1
      have hh : ((state false R r n).1 1).length<1:=h
      change ((state false R r n).1 1).length<R;omega
    · simpa [rad] using rank_fit true hR hr n 0⟩
def targetRank (pair:Bool) (hR:0<R) (hr:0<r) (n:ℕ):Fin r:=
  ⟨((state pair R r n).1 2).length,by simpa [rad] using rank_fit pair hR hr n 2⟩
theorem rank_word (pair:Bool) (R r n:ℕ) (i:Fin 3):
    (state pair R r n).1 i=rawIndex ((state pair R r n).1 i).length :=by
  exact (LocalOdometer.iterate_canonical (rad pair R r) n i).1

def kindAt (pair:Bool) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (hR:0<R) (hr:0<r) (n:ℕ):Kind N :=
  let x:=columnKindOfRow (row T (xRank pair hR hr n)) (targetRank pair hR hr n)
  let y:=columnKindOfRow (row T (yRank pair hR hr n)) (targetRank pair hR hr n)
  if pair then .pair x y else .first x
def dummyKind (pair:Bool):Kind N:=if pair then .pair (fun _=>.unused) (fun _=>.unused) else .first (fun _=>.unused)
def staticFields (pair:Bool) (B V l k weight:ℕ):Fin 12→List Bool:=rawFields B V l k weight (dummyKind (N:=N) pair)
theorem static_fields_eq (pair:Bool) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (hR:0<R) (hr:0<r) (n B V l k weight:ℕ):
    staticFields (N:=N) pair B V l k weight=rawFields B V l k weight (kindAt pair T hR hr n):=by
  cases pair <;> rfl

def template (pair:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r):Scratch→List Bool :=
  fun j=>(source pair (width N B) l T pre ⟨0,hR⟩ ⟨0,hR⟩ ⟨0,hr⟩
      (staticFields (N:=N) pair B V l k weight) []).stk j.val
def initialJob (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N) (out:List Bool):JobBank→List Bool:=
  fun j=>if j=.table then TwoTableRead.tableWire (TwoTableRead.sourceRows T)
    else if j=.prefix then prefixWire pre else if j=outBank then out else []

def jobAt (pair a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (n:ℕ):RawScoreLoop.Job :=
  job B V l k weight a (occurrenceCount pre) (kindAt pair T hR hr n)
def accumulate (wire:ℕ→List Bool) : ℕ→List Bool→List Bool
  | 0,out=>out
  | n+1,out=>wire n++accumulate wire n out
def actualJobs (pair a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (out:List Bool):ℕ→JobBank→List Bool
  | 0=>initialJob T pre out
  | n+1=>
    (target pair a (width N B) l T pre (raw l (occurrenceCount pre) (kindAt pair T hR hr n))
      (staticFields (N:=N) pair B V l k weight)
      (accumulate (fun m=>(jobAt pair a B V l k weight T pre hR hr m).wire) n out)).stk

theorem target_stream (pair a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (n:ℕ) (out:List Bool):
    (target pair a (width N B) l T pre (raw l (occurrenceCount pre) (kindAt pair T hR hr n))
      (staticFields (N:=N) pair B V l k weight) out).stk outBank=
    (jobAt pair a B V l k weight T pre hR hr n).wire++out :=by
  rw [static_fields_eq pair T hR hr n B V l k weight]
  simp [target,outBank,TwoTableJob.owners,TwoSourceJob.output,TwoSourceJob.owners,TwoJobPack.output,TwoJobPack.owners,
    FieldPacketWriter.output,FieldPacket.owners,jobAt,RawScoreLoop.Job.wire]
  rw [fields_exact B V l k weight a (occurrenceCount pre) (kindAt pair T hR hr n)]
  exact ⟨rfl,rfl⟩

theorem jobs_table (pair a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (out:List Bool) (n:ℕ):
    actualJobs pair a B V l k weight T pre hR hr out n .table=TwoTableRead.tableWire (TwoTableRead.sourceRows T):=by
  cases n <;> rfl
theorem jobs_prefix (pair a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (out:List Bool) (n:ℕ):
    actualJobs pair a B V l k weight T pre hR hr out n .prefix=prefixWire pre:=by
  cases n <;> rfl
theorem jobs_stream (pair a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (out:List Bool) (n:ℕ):
    actualJobs pair a B V l k weight T pre hR hr out n outBank=
      accumulate (fun m=>(jobAt pair a B V l k weight T pre hR hr m).wire) n out:=by
  cases n with
  | zero=>rfl
  | succ n=>exact target_stream pair a B V l k weight T pre hR hr n _

/-- Every non-dynamic source owner is independent of the actual row
and target indices, so a single template serves all iterations. -/
theorem source_static (pair:Bool) (w l:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (x y x' y':Fin R) (c c':Fin r) (fields:Fin 12→List Bool) (out out':List Bool)
    (j:JobBank) (ho:j≠outBank)
    (hx:j≠.index false) (hy:pair=true→j≠.index true)
    (hc:j≠targetIndex false) (hc':pair=true→j≠targetIndex true):
    (source pair w l T pre x y c fields out).stk j=
      (source pair w l T pre x' y' c' fields out').stk j :=by
  cases j with
  | table | «prefix» | saved | other | work=>rfl
  | index b=>cases b <;> first | exact (hx rfl).elim | (cases pair <;> first | rfl | exact (hy rfl rfl).elim)
  | job j=>
    cases j with
    | inr j=>cases j with
      | core j=>rfl
      | writer j=>cases j with
        | none=>exact (ho rfl).elim
        | some j=>rfl
    | inl j=>cases j with
      | inl j=>cases j <;> rfl
      | inr j=>cases j with
        | inr j=>rfl
        | inl j=>
          rcases j with ⟨b,j⟩
          cases pair <;> cases b <;> cases j <;> try rfl
          all_goals
            rename_i j
            cases j <;> first | rfl | exact (hc rfl).elim | exact (hc' rfl rfl).elim

theorem refill_source (pair a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (out:List Bool) (n:ℕ):
    refill pair (actualJobs pair a B V l k weight T pre hR hr out n) (template pair B V l k weight T pre hR hr)
      (state pair R r n).1=
    (source pair (width N B) l T pre (xRank pair hR hr n) (yRank pair hR hr n) (targetRank pair hR hr n)
      (staticFields (N:=N) pair B V l k weight)
      (accumulate (fun m=>(jobAt pair a B V l k weight T pre hR hr m).wire) n out)).stk :=by
  funext j
  by_cases hj:kept j=false
  · rw [refill,dite_eq_left hj]
    have ho:j≠outBank:=by intro e;subst j;contradiction
    unfold route
    split
    · rename_i h;change j=.index false at h;subst j
      cases pair
      · exact rank_word false R r n 0
      · exact rank_word true R r n 1
    · rename_i hx
      split
      · rename_i h
        have he:pair=true ∧ j=.index true:=by simpa using h
        rcases he with ⟨hp,hj'⟩;subst j;subst pair
        exact rank_word true R r n 0
      · rename_i hy
        split
        · rename_i h;change j=targetIndex false at h;subst j
          exact rank_word pair R r n 2
        · rename_i hc
          split
          · rename_i h
            have he:pair=true ∧ j=targetIndex true:=by simpa using h
            rcases he with ⟨hp,hj'⟩;subst j;subst pair
            exact rank_word true R r n 2
          · rename_i hc'
            have hy':pair=true→j≠.index true:=by intro h e;apply hy;simp [h,e]
            have hc'':pair=true→j≠targetIndex true:=by intro h e;apply hc';simp [h,e]
            exact (source_static pair (width N B) l T pre _ _ ⟨0,hR⟩ ⟨0,hR⟩ _ ⟨0,hr⟩ _ _ [] j ho hx hy' hc hc'').symm
  · have hp:kept j=true:=by cases h:kept j <;> simp_all
    rw [refill,dite_eq_right hj]
    have h:j=.table ∨ j=.prefix ∨ j=outBank:=by simpa [kept] using hp
    rcases h with rfl|rfl|rfl
    · exact jobs_table pair a B V l k weight T pre hR hr out n
    · exact jobs_prefix pair a B V l k weight T pre hR hr out n
    · exact jobs_stream pair a B V l k weight T pre hR hr out n

theorem actual_step (pair a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (out:List Bool) (hN:0<N) (hf:∀ j,occurrenceCount pre j+l≤B) (n:ℕ):
    ∃ t,Ticks (TM2.step (TwoTableJob.machine pair a)) t
      ⟨some (.copy .take),none,refill pair (actualJobs pair a B V l k weight T pre hR hr out n)
        (template pair B V l k weight T pre hR hr) (state pair R r n).1⟩
      ⟨none,none,actualJobs pair a B V l k weight T pre hR hr out (n+1)⟩:=by
  rw [refill_source]
  cases pair
  · exact TwoTableJob.first_job a (width N B) l B T pre (xRank false hR hr n) (targetRank false hR hr n)
      (staticFields (N:=N) false B V l k weight) _ (width_fit N B hN) hf
  · exact TwoTableJob.pair_job a (width N B) l B T pre (xRank true hR hr n) (yRank true hR hr n)
      (targetRank true hR hr n) (staticFields (N:=N) true B V l k weight) _ (width_fit N B hN) hf

theorem actual_loop (pair a:Bool) (B V l k weight:ℕ) (T:SolvedTable (Fin R) (Fin r) Z (Fin N)) (pre:Fin p→Fin N)
    (hR:0<R) (hr:0<r) (out:List Bool) (hN:0<N) (hf:∀ j,occurrenceCount pre j+l≤B):
    let rd:=rad pair R r
    let jobs:=actualJobs pair a B V l k weight T pre hR hr out
    let tmp:=template pair B V l k weight T pre hR hr
    ∃ t,Ticks (TM2.step (TwoTableLoop.machine pair a)) t
      (TwoTableLoop.cfg TwoTableLoop.start none (initialJob T pre out) tmp (initialState rd))
      ⟨none,none,TwoTableLoop.owners (jobs (capacity (initialState rd))) tmp
        (iterate (initialState rd) (capacity (initialState rd)))⟩ :=by
  intro rd jobs tmp
  have hU:∀ i,rd i≤max R r+1:=by intro i;fin_cases i <;> cases pair <;> simp [rd,rad] <;> omega
  exact TwoTableLoop.encoded pair a rd (rad_pos pair hR hr) (max R r+1) hU jobs tmp
    (fun n _=>actual_step pair a B V l k weight T pre hR hr out hN hf n)

end SharpSparseBases.Algorithm.Binary.TwoTableLoopSource
